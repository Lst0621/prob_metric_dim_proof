import ProbMetricDimProof.Complexity.UnifiedResolving
import ProbMetricDimProof.Complexity.UnifiedLayout
import ProbMetricDimProof.Complexity.GadgetCounts
import ProbMetricDimProof.Complexity.InfinityMembership

/-! The cover profile of the shared gadget with paired choices. -/

namespace ProbMetricDimProof.Hardness.Unified

open ProbMetricDimProof.Graph ProbMetricDimProof.Counting
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {α ε : Type*} {m : Nat} [Fintype α] [Fintype ε]

abbrev PairedCentre (α ε : Type*) (m : Nat) := Centre (α × Bool) ε m
abbrev PairedVertex (α ε : Type*) (m : Nat) := Vertex (α × Bool) ε m

abbrev PairCoupon (α ε : Type*) [Fintype α] [Fintype ε] (m : Nat) :=
  Fin (Fintype.card (PairedCentre α ε m)) ⊕ (α ⊕ ε)

noncomputable abbrev centreIndex : PairedCentre α ε m ≃ Fin (Fintype.card (PairedCentre α ε m)) :=
  Fintype.equivFin _

noncomputable def pairOf : PairedVertex α ε m → Option (PairCoupon α ε m)
  | .inr (c, _) => some (.inl (centreIndex c))
  | .inl (.choice (x, _)) => some (.inr (.inl x))
  | .inl (.probe g _) => some (.inr (.inr g))
  | _ => none

noncomputable def pairVertex (p : PairCoupon α ε m) (b : Bool) : PairedVertex α ε m :=
  match p with
  | .inl j => leaf (centreIndex.symm j) b
  | .inr (.inl x) => choice (x, b)
  | .inr (.inr g) => probe g b

theorem pairOf_eq_some (v : PairedVertex α ε m) (p : PairCoupon α ε m) :
    pairOf v = some p ↔ ∃ b, v = pairVertex p b := by
  rcases p with j | (x | g) <;> rcases v with (v | ⟨c, b⟩)
  all_goals first
    | (cases v <;> simp [pairOf, pairVertex])
    | (simp [pairOf, pairVertex, ← Equiv.eq_symm_apply])
  rename_i a
  obtain ⟨a, b⟩ := a
  cases b <;> simp

theorem pairOf_fiber (p : PairCoupon α ε m) :
    ((Finset.univ : Finset (PairedVertex α ε m)).filter fun v => pairOf v = some p).card = 2 := by
  have hh : ((Finset.univ : Finset (PairedVertex α ε m)).filter fun v => pairOf v = some p) =
      {pairVertex p false, pairVertex p true} := by
    ext v
    simp [pairOf_eq_some]
  rw [hh, Finset.card_pair]
  rcases p with j | (x | g) <;> simp [pairVertex]

theorem mem_paired_blocks (S : Finset (PairedVertex α ε m)) (p : PairCoupon α ε m) :
    p ∈ blocksHit pairOf S ↔ pairVertex p false ∈ S ∨ pairVertex p true ∈ S := by
  rw [mem_blocksHit]
  constructor
  · rintro ⟨v, hv, hp⟩
    obtain ⟨b, rfl⟩ := (pairOf_eq_some v p).mp hp
    cases b <;> simp_all
  · rintro (h | h)
    · exact ⟨_, h, (pairOf_eq_some _ p).mpr ⟨false, rfl⟩⟩
    · exact ⟨_, h, (pairOf_eq_some _ p).mpr ⟨true, rfl⟩⟩

omit [Fintype α] [Fintype ε] in
theorem paired_witness_iff (D : EdgeList α ε) (S : Finset (PairedVertex α ε m)) (g : ε) :
    (∃ w ∈ S, probeWitness (Source.paired D) g w) ↔
      (probe g false ∈ S ∨ probe g true ∈ S) ∨
      (choice (D.src g, false) ∈ S ∨ choice (D.src g, true) ∈ S) ∨
      (choice (D.dst g, false) ∈ S ∨ choice (D.dst g, true) ∈ S) := by
  constructor
  · rintro ⟨w, hw, rfl | rfl | ⟨⟨x, b⟩, rfl, h⟩⟩
    · exact Or.inl (Or.inr hw)
    · exact Or.inl (Or.inl hw)
    · rcases h with rfl | rfl <;> cases b <;> simp_all
  · rintro ((h | h) | (h | h) | (h | h)) <;>
      exact ⟨_, h, by simp [probeWitness, Source.paired]⟩

theorem paired_required_iff (D : EdgeList α ε) (S : Finset (PairedVertex α ε m)) :
    requireLeft (Fintype.card (PairedCentre α ε m)) (coverConstraint D) (blocksHit pairOf S) ↔
      HitsLeafPairs S ∧ HitsProbes (Source.paired D) S := by
  unfold requireLeft HitsLeafPairs HitsProbes
  apply and_congr
  · constructor
    · intro h c
      simpa [pairVertex] using (mem_paired_blocks S (.inl (centreIndex c))).mp (h _)
    · intro h j
      exact (mem_paired_blocks S (.inl j)).mpr (h (centreIndex.symm j))
  · unfold coverConstraint
    apply forall_congr'
    intro g
    rw [paired_witness_iff D S g]
    simp only [Finset.mem_toRight, mem_paired_blocks, pairVertex]

abbrev MixedCoupon (α ε : Type*) [Fintype α] [Fintype ε] (m : Nat) :=
  Fin (Fintype.card (PairedCentre α ε m × Bool)) ⊕ ((α ⊕ ε) × Bool)

noncomputable abbrev leafIndex :
    PairedCentre α ε m × Bool ≃ Fin (Fintype.card (PairedCentre α ε m × Bool)) := Fintype.equivFin _

noncomputable def mixedCouponOf : PairedVertex α ε m → Option (MixedCoupon α ε m)
  | .inr (c, b) => some (.inl (leafIndex (c, b)))
  | .inl (.choice (x, b)) => some (.inr (.inl x, b))
  | .inl (.probe g b) => some (.inr (.inr g, b))
  | _ => none

noncomputable def mixedCouponVertex : MixedCoupon α ε m → PairedVertex α ε m
  | .inl j => leaf (leafIndex.symm j).1 (leafIndex.symm j).2
  | .inr (.inl x, b) => choice (x, b)
  | .inr (.inr g, b) => probe g b

theorem mixedCouponOf_eq_some (v : PairedVertex α ε m) (p : MixedCoupon α ε m) :
    mixedCouponOf v = some p ↔ v = mixedCouponVertex p := by
  rcases p with j | ⟨(x | g), b⟩ <;> rcases v with (v | ⟨c, a⟩)
  all_goals first
    | (cases v <;> simp [mixedCouponOf, mixedCouponVertex, Prod.ext_iff])
    | (simp [mixedCouponOf, mixedCouponVertex, ← Equiv.eq_symm_apply, Prod.ext_iff])

theorem mixedCoupon_fiber (p : MixedCoupon α ε m) :
    ((Finset.univ : Finset (PairedVertex α ε m)).filter fun v => mixedCouponOf v = some p).card = 1 := by
  have hh : ((Finset.univ : Finset (PairedVertex α ε m)).filter fun v => mixedCouponOf v = some p) =
      {mixedCouponVertex p} := by
    ext v
    simp [mixedCouponOf_eq_some]
  rw [hh, Finset.card_singleton]

theorem mem_mixed_blocks (S : Finset (PairedVertex α ε m)) (p : MixedCoupon α ε m) :
    p ∈ blocksHit mixedCouponOf S ↔ mixedCouponVertex p ∈ S := by
  simp [mem_blocksHit, mixedCouponOf_eq_some]

theorem mixed_required_iff (D : EdgeList α ε) (S : Finset (PairedVertex α ε m)) :
    requireLeft (Fintype.card (PairedCentre α ε m × Bool)) (forkMixedFreeFamily D)
      (blocksHit mixedCouponOf S) ↔ ContainsLeaves S ∧ HitsProbes (Source.paired D) S := by
  unfold requireLeft ContainsLeaves HitsProbes
  apply and_congr
  · constructor
    · intro h c b
      simpa [mixedCouponVertex] using (mem_mixed_blocks S (.inl (leafIndex (c, b)))).mp (h _)
    · intro h j
      exact (mem_mixed_blocks S (.inl j)).mpr (h _ _)
  · unfold forkMixedFreeFamily coverConstraint
    apply forall_congr'
    intro g
    rw [paired_witness_iff D S g]
    simp only [mem_cloneSupport_pair, Finset.mem_toRight, mem_mixed_blocks, mixedCouponVertex]

def resolves (notion : PdimNotion) (D : Source α ε) (S : Finset (Vertex α ε m)) : Prop :=
  match notion with
  | .vertex => (vertexSystem (graph D)).Resolving S
  | .edge => (edgeSystem (graph D)).Resolving S
  | .mixed => (mixedSystem (graph D)).Resolving S

def profileFactor : PdimNotion → Nat
  | .vertex | .edge => 1
  | .mixed => 2

def centreCount (v f j : Nat) : Nat := 6 * v + f + j + 2
def graphOrder (v f j : Nat) : Nat := 3 * centreCount v f j + 2 * v + 2 * f + 1

theorem card_paired_centre : Fintype.card (PairedCentre α ε m) =
    centreCount (Fintype.card α) (Fintype.card ε) m := by
  simp only [PairedCentre, card_centre, Fintype.card_prod, Fintype.card_bool, centreCount]
  omega

theorem card_paired_vertex : Fintype.card (PairedVertex α ε m) =
    graphOrder (Fintype.card α) (Fintype.card ε) m := by
  rw [card_vertex, card_paired_centre]
  simp only [Fintype.card_prod, Fintype.card_bool, graphOrder]
  omega

private theorem idle_pair_count :
    ((Finset.univ : Finset (PairedVertex α ε m)).filter fun v => pairOf v = none).card =
      Fintype.card (PairedCentre α ε m) + 1 := by
  have h := card_unblocked_add (@pairOf α ε m _ _) 2 pairOf_fiber
  rw [card_paired_vertex] at h
  simp only [Fintype.card_sum, Fintype.card_fin, card_paired_centre, graphOrder] at h
  rw [card_paired_centre]
  omega

private theorem idle_mixed_count :
    ((Finset.univ : Finset (PairedVertex α ε m)).filter fun v => mixedCouponOf v = none).card =
      Fintype.card (PairedCentre α ε m) + 1 := by
  have h := card_unblocked_add (@mixedCouponOf α ε m _ _) 1 mixedCoupon_fiber
  rw [card_paired_vertex, Fintype.card_sum, Fintype.card_fin] at h
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, card_paired_centre, graphOrder] at h
  rw [card_paired_centre]
  omega

private theorem plain_resolves (notion : PdimNotion) (hn : notion ≠ .mixed) (D : EdgeList α ε)
    (S : Finset (PairedVertex α ε m)) : resolves notion (Source.paired D) S ↔
      requireLeft (Fintype.card (PairedCentre α ε m)) (coverConstraint D) (blocksHit pairOf S) := by
  cases notion
  · exact (vertex_resolving_iff _ S).trans (paired_required_iff D S).symm
  · exact (edge_resolving_iff _ S).trans (paired_required_iff D S).symm
  · exact (hn rfl).elim

private theorem mixed_resolves (D : EdgeList α ε) (S : Finset (PairedVertex α ε m)) :
    resolves .mixed (Source.paired D) S ↔
      requireLeft (Fintype.card (PairedCentre α ε m × Bool)) (forkMixedFreeFamily D)
        (blocksHit mixedCouponOf S) :=
  (mixed_resolving_iff _ S).trans (mixed_required_iff D S).symm

def countConst (notion : PdimNotion) (v f : Nat) : Nat :=
  2 ^ (centreCount v f 0 + 1) * if notion = .mixed then 1 else 3 ^ centreCount v f 0

theorem card_resolves (notion : PdimNotion) (D : EdgeList α ε) :
    ((Finset.univ : Finset (Finset (PairedVertex α ε 0))).filter (resolves notion (Source.paired D))).card =
      countConst notion (Fintype.card α) (Fintype.card ε) * coverWeight D := by
  classical
  by_cases hn : notion = .mixed
  · subst notion
    have hc : countConst .mixed (Fintype.card α) (Fintype.card ε) =
        2 ^ (centreCount (Fintype.card α) (Fintype.card ε) 0 + 1) := by simp [countConst]
    rw [Finset.filter_congr (fun S _ => mixed_resolves D S),
      card_filter_blocksHit mixedCouponOf 1 mixedCoupon_fiber, idle_mixed_count, card_paired_centre, hc]
    simp only [show 2 ^ 1 - 1 = (1 : Nat) by decide]
    congr 1
    rw [sum_requireLeft]
    simp only [one_pow, one_mul]
    have hsum := Finset.sum_boole (R := Nat) (forkMixedFreeFamily D) Finset.univ
    simp only [Nat.cast_id] at hsum
    rw [hsum]
    unfold forkMixedFreeFamily
    have hfree := card_filter_cloneSupport (T := Bool) (coverConstraint D)
    refine Eq.trans ?_ (hfree.trans ?_)
    · apply congrArg Finset.card
      ext U
      simp
    · rw [coverWeight_eq]
      simp
  · rw [Finset.filter_congr (fun S _ => plain_resolves notion hn D S),
      card_filter_blocksHit pairOf 2 pairOf_fiber, idle_pair_count, countConst]
    simp only [ite_eq_right hn, show 2 ^ 2 - 1 = (3 : Nat) by decide]
    rw [sum_requireLeft, card_paired_centre, mul_assoc, coverWeight_eq]

def activeBlocks (v f j : Nat) : Nat := centreCount v f j + v + f

noncomputable def profile (notion : PdimNotion) (D : EdgeList α ε) (k : Nat) : Nat :=
  if notion = .mixed then resolvingCount ((α ⊕ ε) × Bool) (forkMixedFreeFamily D) k
  else resolvingCount (α ⊕ ε) (coverConstraint D) k

theorem pdim_resolves (notion : PdimNotion) (D : EdgeList α ε) :
    let v := Fintype.card α
    let f := Fintype.card ε
    let d := profileFactor notion
    pdimClosedForm (PairedVertex α ε m) (resolves notion (Source.paired D)) =
      (graphOrder v f m : Rat) / ((2 * activeBlocks v f m : Nat) : Rat) *
        (((d * activeBlocks v f m : Nat) : Rat) * harmonic (d * activeBlocks v f m) -
          ∑ k ∈ Finset.range (d * (v + f)),
            (profile notion D k : Rat) /
              (Nat.choose (d * activeBlocks v f m - 1) (d * centreCount v f m + k) : Rat)) := by
  classical
  dsimp only
  by_cases hn : notion = .mixed
  · subst notion
    have hL : Fintype.card (PairedCentre α ε m × Bool) =
        2 * centreCount (Fintype.card α) (Fintype.card ε) m := by
      rw [Fintype.card_prod, Fintype.card_bool, card_paired_centre, Nat.mul_comm]
    have hM : Fintype.card ((α ⊕ ε) × Bool) = 2 * (Fintype.card α + Fintype.card ε) := by
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Nat.mul_comm]
    have htot : Fintype.card (PairedCentre α ε m × Bool) + Fintype.card ((α ⊕ ε) × Bool) =
        2 * activeBlocks (Fintype.card α) (Fintype.card ε) m := by
      rw [hL, hM, activeBlocks]
      omega
    rw [pdimClosedForm_congr (mixed_resolves D),
      pdimClosedForm_blocksHit mixedCouponOf 1 (by decide) mixedCoupon_fiber _
        (requireLeft_upwardClosed _ (forkMixedFreeFamily_upward D))
        (requireLeft_univ _ (forkMixedFreeFamily_univ D)),
      pdimClosedForm_requireLeft _ _ (by rw [hL]; unfold centreCount; omega)]
    rw [card_paired_vertex]
    simp only [MixedCoupon, Fintype.card_sum, Fintype.card_fin]
    rw [htot, hM, hL]
    simp [profileFactor, profile]
  · have hd : profileFactor notion = 1 := by cases notion <;> simp_all [profileFactor]
    rw [pdimClosedForm_congr (plain_resolves notion hn D),
      pdimClosedForm_blocksHit pairOf 2 (by decide) pairOf_fiber _
        (requireLeft_upwardClosed _ (coverConstraint_upwardClosed D))
        (requireLeft_univ _ (coverConstraint_univ D)),
      pdimClosedForm_requireLeft _ _ (by rw [card_paired_centre]; unfold centreCount; omega)]
    rw [card_paired_vertex]
    simp only [PairCoupon, Fintype.card_sum, Fintype.card_fin, card_paired_centre,
      hd, Nat.one_mul, profile, ite_eq_right hn, activeBlocks, Nat.add_assoc]

end ProbMetricDimProof.Hardness.Unified
