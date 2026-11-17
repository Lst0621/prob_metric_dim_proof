import ProbMetricDimProof.Complexity.Integrality
import ProbMetricDimProof.Complexity.VertexCover

/-!
# Recovering vertex-cover counts from probabilistic metric dimension

The mathematical content of the #P-hardness reduction:

* `gadget_pdimClosedForm`: pdim of the connected gadget graph is an explicit
  affine function of the profile of the cover constraint;
* `vertexCoverCount_eq_of_gadget_pdim_eq`: pdim values of polynomially many
  gadget graphs, for `r = 1, ..., |E| + 1` edge copies and `|V(H)| + r|E|`
  consecutive landmark counts, determine the number of vertex covers of `H`;
* `LandmarkCode.nonempty_of_card_le_choose`: valid codes exist once
  `m.choose 2` exceeds the number of coded objects;
* `factorial_mul_pdimClosedForm` (in `Complexity.Integrality`): `(n-1)! pdim` is
  a natural number with an explicit counting formula.

These identities underlie a polynomial-time Turing reduction from counting
vertex covers to `(n-1)! * pdim`. This module proves determination of the count;
it does not prove a machine-based hardness statement. `Complexity.ProfileRecovery`
adds an algebraic decoder, and `Complexity.ReductionBounds` gives polynomial
query and vertex-count bounds. Machine implementations of construction and
recovery are supplied by `Complexity.CoverReduction`, with machine-based time
certificates and correctness for the actual graph oracle. Source-problem
hardness is proved in `Complexity.PermanentCoverReduction`, and
`Complexity.OracleReduction` supplies strict bit-oracle composition.
`Complexity.Completeness` combines them into the #P-completeness theorem.
`Complexity.GraphMembership` uses CSLib Frontier to prove #P membership for
the scaled graph problem under adjacency-table input.
-/

namespace ProbMetricDimProof.Hardness

open scoped BigOperators
open ProbMetricDimProof.Graph

variable {α ε : Type*} [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε]

/-! ### Codes exist -/

omit [DecidableEq α] [DecidableEq ε] in
theorem LandmarkCode.nonempty_of_card_le_choose {m : Nat}
    (h : Fintype.card ((α × Bool) ⊕ ε) ≤ m.choose 2) : Nonempty (LandmarkCode α ε m) := by
  have hcard : Fintype.card ((α × Bool) ⊕ ε) ≤
      Fintype.card ((Finset.univ : Finset (Fin m)).powersetCard 2) := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨⟨fun k => (e k).val, fun a b hab => e.injective (Subtype.ext hab), fun k => ?_⟩⟩
  have := (Finset.mem_powersetCard.mp (e k).property).2
  omega

/-! ### Profile bookkeeping -/

section Profile

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

theorem resolvingCount_top (C : Finset Q → Prop) [DecidablePred C] (hC : C Finset.univ) :
    resolvingCount Q C (Fintype.card Q) = 1 := by
  unfold resolvingCount
  rw [← Finset.card_univ, Finset.powersetCard_self, Finset.filter_singleton, if_pos hC,
    Finset.card_singleton]

theorem resolvingCount_eq_zero_of_lt (C : Finset Q → Prop) [DecidablePred C] {k : Nat}
    (hk : Fintype.card Q < k) : resolvingCount Q C k = 0 := by
  unfold resolvingCount
  rw [Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ]; exact hk)]
  simp

theorem card_filter_eq_sum_resolvingCount (C : Finset Q → Prop) [DecidablePred C] :
    ((Finset.univ : Finset (Finset Q)).filter C).card =
      ∑ k ∈ Finset.range (Fintype.card Q + 1), resolvingCount Q C k := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card)
    (t := Finset.range (Fintype.card Q + 1))]
  · apply Finset.sum_congr rfl
    intro k _
    unfold resolvingCount
    congr 1
    ext S
    simp [Finset.mem_powersetCard, and_comm]
  · intro S _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S))

end Profile

/-! ### pdim of the gadget graph -/

section Formula

variable {m : Nat}

theorem card_pairOf_fiber (p : PairLabel α ε m) :
    ((Finset.univ : Finset (GadgetVertex α ε m)).filter fun v => pairOf v = some p).card = 2 := by
  have h : ((Finset.univ : Finset (GadgetVertex α ε m)).filter fun v => pairOf v = some p) =
      {some (p, false), some (p, true)} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairOf_eq_some,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨b, rfl⟩; cases b <;> simp
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  rw [h, Finset.card_pair (by simp)]

omit [DecidableEq α] [DecidableEq ε] in
theorem card_gadgetVertex :
    Fintype.card (GadgetVertex α ε m) = 2 * (m + Fintype.card (α ⊕ ε)) + 1 := by
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_bool]
  ring

open Classical in
/-- pdim of the gadget graph, through the profile `a_k` of the cover constraint:
`pdim = (2K+1)/(2K) * (K H_K - ∑_{k < M} a_k / C(K-1, m+k))` with `M = |α| + |ε|`
and `K = m + M`. -/
theorem gadget_pdimClosedForm (D : EdgeList α ε) (c : LandmarkCode α ε m)
    (hpos : 0 < m + Fintype.card (α ⊕ ε)) :
    pdimClosedForm (GadgetVertex α ε m) (vertexSystem (gadgetGraph D c)).Resolving =
      ((2 * (m + Fintype.card (α ⊕ ε)) + 1 : Nat) : Rat) /
          ((2 * (m + Fintype.card (α ⊕ ε)) : Nat) : Rat) *
        (((m + Fintype.card (α ⊕ ε) : Nat) : Rat) * harmonic (m + Fintype.card (α ⊕ ε)) -
          ∑ k ∈ Finset.range (Fintype.card (α ⊕ ε)),
            (resolvingCount (α ⊕ ε) (coverConstraint D) k : Rat) /
              (Nat.choose (m + Fintype.card (α ⊕ ε) - 1) (m + k) : Rat)) := by
  rw [pdimClosedForm_congr (B := fun S => requireLeft m (coverConstraint D) (blocksHit pairOf S))
      (gadget_resolving_iff D c),
    pdimClosedForm_blocksHit pairOf 2 (by norm_num) card_pairOf_fiber _
      (requireLeft_upwardClosed m (coverConstraint_upwardClosed D))
      (requireLeft_univ m (coverConstraint_univ D)),
    pdimClosedForm_requireLeft m _ hpos, card_gadgetVertex]
  simp

end Formula

/-! ### The recovery theorem -/

open Classical in
/-- If the gadget graphs of two edge lists on the same vertex and edge types
have equal pdim for `r = 1, ..., |ε| + 1` copies of every edge and for
`|α| + r|ε|` consecutive landmark counts starting at `m₀`, then the two edge
lists have the same number of vertex covers. -/
theorem vertexCoverCount_eq_of_gadget_pdim_eq (D D' : EdgeList α ε) (m₀ : Nat)
    (h : ∀ r, 1 ≤ r → r ≤ Fintype.card ε + 1 →
      ∀ j < Fintype.card (α ⊕ (ε × Fin r)),
        ∃ (c c' : LandmarkCode α (ε × Fin r) (m₀ + j)),
          pdimClosedForm (GadgetVertex α (ε × Fin r) (m₀ + j))
              (vertexSystem (gadgetGraph (D.copies r) c)).Resolving =
            pdimClosedForm (GadgetVertex α (ε × Fin r) (m₀ + j))
              (vertexSystem (gadgetGraph (D'.copies r) c')).Resolving) :
    D.vertexCoverCount = D'.vertexCoverCount := by
  apply vertexCoverCount_eq_of_coverConstraint_card_eq D D'
  intro r hr1 hr2
  set M := Fintype.card (α ⊕ (ε × Fin r))
  have hprofile : ∀ k < M,
      (resolvingCount (α ⊕ (ε × Fin r)) (coverConstraint (D.copies r)) k : Rat) =
        resolvingCount (α ⊕ (ε × Fin r)) (coverConstraint (D'.copies r)) k := by
    apply eq_of_requireLeft_sums_eq M m₀
    intro j hj
    obtain ⟨c, c', hcc⟩ := h r hr1 hr2 j hj
    have hpos : 0 < m₀ + j + M := by omega
    rw [gadget_pdimClosedForm _ c hpos, gadget_pdimClosedForm _ c' hpos] at hcc
    have hfac : ((2 * (m₀ + j + M) + 1 : Nat) : Rat) / ((2 * (m₀ + j + M) : Nat) : Rat) ≠ 0 := by
      have h1 : ((2 * (m₀ + j + M) + 1 : Nat) : Rat) ≠ 0 := by positivity
      have h2 : ((2 * (m₀ + j + M) : Nat) : Rat) ≠ 0 := by
        exact_mod_cast (show 2 * (m₀ + j + M) ≠ 0 by omega)
      exact div_ne_zero h1 h2
    have := mul_left_cancel₀ hfac hcc
    linarith
  rw [card_filter_eq_sum_resolvingCount, card_filter_eq_sum_resolvingCount]
  apply Finset.sum_congr rfl
  intro k hk
  rcases lt_trichotomy k M with hkM | rfl | hkM
  · exact_mod_cast hprofile k hkM
  · rw [resolvingCount_top _ (coverConstraint_univ _), resolvingCount_top _ (coverConstraint_univ _)]
  · rw [resolvingCount_eq_zero_of_lt _ hkM, resolvingCount_eq_zero_of_lt _ hkM]

open Classical in
/-- The recovery theorem with every pair of valid codes allowed, and a single
lower bound on `m₀` that guarantees codes exist. -/
theorem vertexCoverCount_eq_of_pdim_eq (D D' : EdgeList α ε) (m₀ : Nat)
    (hm₀ : 2 * Fintype.card α + Fintype.card ε * (Fintype.card ε + 1) ≤ m₀.choose 2)
    (h : ∀ r, 1 ≤ r → r ≤ Fintype.card ε + 1 →
      ∀ j < Fintype.card (α ⊕ (ε × Fin r)),
        ∀ (c c' : LandmarkCode α (ε × Fin r) (m₀ + j)),
          pdimClosedForm (GadgetVertex α (ε × Fin r) (m₀ + j))
              (vertexSystem (gadgetGraph (D.copies r) c)).Resolving =
            pdimClosedForm (GadgetVertex α (ε × Fin r) (m₀ + j))
              (vertexSystem (gadgetGraph (D'.copies r) c')).Resolving) :
    D.vertexCoverCount = D'.vertexCoverCount := by
  apply vertexCoverCount_eq_of_gadget_pdim_eq D D' m₀
  intro r hr1 hr2 j hj
  have hcodes : Fintype.card ((α × Bool) ⊕ (ε × Fin r)) ≤ (m₀ + j).choose 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    calc Fintype.card α * 2 + Fintype.card ε * r
        ≤ 2 * Fintype.card α + Fintype.card ε * (Fintype.card ε + 1) := by
          have := Nat.mul_le_mul_left (Fintype.card ε) hr2
          omega
      _ ≤ m₀.choose 2 := hm₀
      _ ≤ (m₀ + j).choose 2 := Nat.choose_le_choose 2 (by omega)
  obtain ⟨c⟩ := LandmarkCode.nonempty_of_card_le_choose hcodes
  exact ⟨c, c, h r hr1 hr2 j hj c c⟩

end ProbMetricDimProof.Hardness
