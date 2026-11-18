import ProbMetricDimProof.Complexity.ForkProfile
import ProbMetricDimProof.Complexity.PairPolynomial

set_option backward.isDefEq.respectTransparency true

/-! Mixed profile queries use individual leaf coupons and the same required-block functional. -/

namespace ProbMetricDimProof.Hardness

open ProbMetricDimProof.Graph
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {α ε : Type*} [Fintype α] [Fintype ε] {m : Nat}

abbrev ForkMixedCoupon (α ε : Type*) [Fintype α] [Fintype ε] (m : Nat) :=
  Fin (Fintype.card (ForkCoordinate α ε m × Bool)) ⊕ ((α ⊕ ε) × Bool)

noncomputable abbrev forkLeafEquiv : (ForkCoordinate α ε m × Bool) ≃
    Fin (Fintype.card (ForkCoordinate α ε m × Bool)) := Fintype.equivFin _

noncomputable def forkMixedCouponOf : ForkVertex α ε m → Option (ForkMixedCoupon α ε m)
  | some (.inl (i, some b)) => some (.inl (forkLeafEquiv (i, b)))
  | some (.inr (.inl (a, b))) => some (.inr (.inl a, b))
  | some (.inr (.inr (.inl (g, b)))) => some (.inr (.inr g, b))
  | _ => none

noncomputable def forkMixedCouponVertex : ForkMixedCoupon α ε m → ForkVertex α ε m
  | .inl j => forkLeaf (forkLeafEquiv.symm j).1 (forkLeafEquiv.symm j).2
  | .inr (.inl a, b) => forkCoreVertex (forkChoice a b)
  | .inr (.inr g, b) => forkCoreVertex (forkArm g b)

theorem forkMixedCouponOf_eq_some (v : ForkVertex α ε m) (p : ForkMixedCoupon α ε m) :
    forkMixedCouponOf v = some p ↔ v = forkMixedCouponVertex p := by
  rcases p with j | ⟨(a | g), b⟩ <;>
    rcases v with _ | (⟨i, _ | c⟩ | (⟨a', c⟩ | ⟨g', c⟩ | g')) <;>
    simp [forkMixedCouponOf, forkMixedCouponVertex, ← Equiv.eq_symm_apply];
    exact Prod.ext_iff

theorem forkMixedCoupon_fiber_card (p : ForkMixedCoupon α ε m) :
    ((Finset.univ : Finset (ForkVertex α ε m)).filter fun v => forkMixedCouponOf v = some p).card = 1 := by
  have hh : ((Finset.univ : Finset (ForkVertex α ε m)).filter fun v => forkMixedCouponOf v = some p) =
      {forkMixedCouponVertex p} := by
    ext v
    simp [forkMixedCouponOf_eq_some]
  rw [hh, Finset.card_singleton]

theorem mem_forkMixedCouponBlocks (S : Finset (ForkVertex α ε m)) (p : ForkMixedCoupon α ε m) :
    p ∈ blocksHit forkMixedCouponOf S ↔ forkMixedCouponVertex p ∈ S := by
  simp [mem_blocksHit, forkMixedCouponOf_eq_some]

theorem mem_cloneSupport_pair {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (V × Bool)) (v : V) :
    v ∈ cloneSupport U ↔ (v, false) ∈ U ∨ (v, true) ∈ U := by
  rw [mem_cloneSupport]
  constructor
  · rintro ⟨b, hb⟩
    have hh := (mem_cloneFiber U v b).mp hb
    cases b <;> simp_all
  · rintro (h | h)
    · exact ⟨false, (mem_cloneFiber U v false).mpr h⟩
    · exact ⟨true, (mem_cloneFiber U v true).mpr h⟩

def forkMixedFreeFamily (D : EdgeList α ε) (U : Finset ((α ⊕ ε) × Bool)) : Prop :=
  coverConstraint D (cloneSupport U)

omit [Fintype α] [Fintype ε] in
theorem forkMixedFreeFamily_upward (D : EdgeList α ε) : UpwardClosed (forkMixedFreeFamily D) := by
  intro S T hST hS
  apply coverConstraint_upwardClosed D (Finset.image_subset_image hST) hS

theorem forkMixedFreeFamily_univ (D : EdgeList α ε) : forkMixedFreeFamily D Finset.univ := by
  intro g
  exact Or.inl ((mem_cloneSupport_pair (V := α ⊕ ε) Finset.univ (Sum.inr g)).mpr
    (Or.inl (Finset.mem_univ _)))

theorem fork_mixed_required_iff (D : EdgeList α ε) (S : Finset (ForkVertex α ε m)) :
    requireLeft (Fintype.card (ForkCoordinate α ε m × Bool)) (forkMixedFreeFamily D)
      (blocksHit forkMixedCouponOf S) ↔
      (∀ i b, forkLeaf i b ∈ S) ∧ ∀ g, ∃ s ∈ S, forkCoreCovers D g s := by
  unfold requireLeft
  apply and_congr
  · constructor
    · intro h i b
      have hh := (mem_forkMixedCouponBlocks S (.inl (forkLeafEquiv (i, b)))).mp (h _)
      simpa [forkMixedCouponVertex] using hh
    · intro h j
      apply (mem_forkMixedCouponBlocks S (.inl j)).mpr
      exact h _ _
  · unfold forkMixedFreeFamily coverConstraint
    apply forall_congr'
    intro g
    rw [fork_cover_exists_iff]
    simp only [mem_cloneSupport_pair, Finset.mem_toRight,
      mem_forkMixedCouponBlocks, forkMixedCouponVertex]

theorem fork_mixed_pdimClosedForm (D : EdgeList α ε) :
    pdimClosedForm (ForkVertex α ε m) (mixedSystem (forkGraph D m)).Resolving =
      (Fintype.card (ForkVertex α ε m) : Rat) /
          ((Fintype.card (ForkCoordinate α ε m × Bool) + Fintype.card ((α ⊕ ε) × Bool) : Nat) : Rat) *
        (((Fintype.card (ForkCoordinate α ε m × Bool) + Fintype.card ((α ⊕ ε) × Bool) : Nat) : Rat) *
          harmonic (Fintype.card (ForkCoordinate α ε m × Bool) + Fintype.card ((α ⊕ ε) × Bool)) -
          ∑ k ∈ Finset.range (Fintype.card ((α ⊕ ε) × Bool)),
            (resolvingCount ((α ⊕ ε) × Bool) (forkMixedFreeFamily D) k : Rat) /
              (Nat.choose (Fintype.card (ForkCoordinate α ε m × Bool) + Fintype.card ((α ⊕ ε) × Bool) - 1)
                (Fintype.card (ForkCoordinate α ε m × Bool) + k) : Rat)) := by
  have hres : ∀ S, (mixedSystem (forkGraph D m)).Resolving S ↔
      requireLeft (Fintype.card (ForkCoordinate α ε m × Bool)) (forkMixedFreeFamily D)
        (blocksHit forkMixedCouponOf S) :=
    fun S => (fork_mixed_resolving_iff D S).trans (fork_mixed_required_iff D S).symm
  rw [pdimClosedForm_congr hres,
    pdimClosedForm_blocksHit forkMixedCouponOf 1 (by decide) forkMixedCoupon_fiber_card _
      (requireLeft_upwardClosed _ (forkMixedFreeFamily_upward D))
      (requireLeft_univ _ (forkMixedFreeFamily_univ D)),
    pdimClosedForm_requireLeft _ _ (by simp [ForkCoordinate])]
  simp [ForkMixedCoupon]

theorem fork_mixed_free_polynomial (D : EdgeList α ε) :
    resolvingPolynomial ((α ⊕ ε) × Bool) (forkMixedFreeFamily D) =
      (resolvingPolynomial (α ⊕ ε) (coverConstraint D)).comp
        (2 * Polynomial.X + Polynomial.X ^ 2) := by
  calc
    resolvingPolynomial ((α ⊕ ε) × Bool) (forkMixedFreeFamily D) =
        resolvingPolynomial ((α ⊕ ε) × Bool) (fun U => coverConstraint D (cloneSupport U)) :=
      resolvingPolynomial_congr (fun _ => Iff.rfl)
    _ = _ := resolvingPolynomial_pairs (coverConstraint D)

end ProbMetricDimProof.Hardness
