import ProbMetricDimProof.Complexity.VertexCover

/-!
# pdim of the vertex-cover gadget graph

A set resolves the gadget exactly when it meets every landmark pair and the choice and gadget
pairs it meets satisfy the cover constraint; one vertex of a pair suffices to meet it. Block lumping and the required-block formula then
express the closed form of the gadget as an explicit affine function of the profile of the cover
constraint. `Complexity.GadgetRecovery` inverts this relation for consecutive landmark counts.
-/

namespace ProbMetricDimProof.Hardness

open scoped BigOperators
open ProbMetricDimProof.Graph

variable {α ε : Type*} [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε]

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

end ProbMetricDimProof.Hardness
