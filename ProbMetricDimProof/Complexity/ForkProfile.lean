import ProbMetricDimProof.Complexity.ForkMixedResolving
import ProbMetricDimProof.Complexity.SharpPHardness

set_option backward.isDefEq.respectTransparency true

/-! The edge gadget uses the existing required-block profile recovery matrix. -/

namespace ProbMetricDimProof.Hardness

open ProbMetricDimProof.Graph
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {α ε : Type*} [Fintype α] [Fintype ε] {m : Nat}

noncomputable abbrev forkCoordinateEquiv :
    ForkCoordinate α ε m ≃ Fin (Fintype.card (ForkCoordinate α ε m)) := Fintype.equivFin _

abbrev ForkCoupon (α ε : Type*) [Fintype α] [Fintype ε] (m : Nat) :=
  Fin (Fintype.card (ForkCoordinate α ε m)) ⊕ (α ⊕ ε)

noncomputable def forkCouponOf : ForkVertex α ε m → Option (ForkCoupon α ε m)
  | some (.inl (i, some _)) => some (.inl (forkCoordinateEquiv i))
  | some (.inr (.inl (a, _))) => some (.inr (.inl a))
  | some (.inr (.inr (.inl (g, _)))) => some (.inr (.inr g))
  | _ => none

noncomputable def forkCouponVertex (p : ForkCoupon α ε m) (b : Bool) : ForkVertex α ε m :=
  match p with
  | .inl j => forkLeaf (forkCoordinateEquiv.symm j) b
  | .inr (.inl a) => forkCoreVertex (forkChoice a b)
  | .inr (.inr g) => forkCoreVertex (forkArm g b)

theorem forkCouponOf_eq_some (v : ForkVertex α ε m) (p : ForkCoupon α ε m) :
    forkCouponOf v = some p ↔ ∃ b, v = forkCouponVertex p b := by
  rcases p with j | (a | g) <;>
    rcases v with _ | (⟨i, _ | b⟩ | (⟨a', b⟩ | ⟨g', b⟩ | g')) <;>
    simp [forkCouponOf, forkCouponVertex, ← Equiv.eq_symm_apply]

theorem forkCouponVertex_bool_injective (p : ForkCoupon α ε m) :
    Function.Injective (forkCouponVertex p) := by
  intro b c h
  rcases p with j | (a | g) <;> simpa [forkCouponVertex] using h

theorem forkCoupon_fiber_card (p : ForkCoupon α ε m) :
    ((Finset.univ : Finset (ForkVertex α ε m)).filter fun v => forkCouponOf v = some p).card = 2 := by
  have hh : ((Finset.univ : Finset (ForkVertex α ε m)).filter fun v => forkCouponOf v = some p) =
      {forkCouponVertex p false, forkCouponVertex p true} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, forkCouponOf_eq_some,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨b, rfl⟩
      cases b <;> simp
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  rw [hh, Finset.card_pair (fun h => Bool.false_ne_true (forkCouponVertex_bool_injective p h))]

theorem mem_forkCouponBlocks (S : Finset (ForkVertex α ε m)) (p : ForkCoupon α ε m) :
    p ∈ blocksHit forkCouponOf S ↔ forkCouponVertex p false ∈ S ∨ forkCouponVertex p true ∈ S := by
  rw [mem_blocksHit]
  constructor
  · rintro ⟨v, hv, hp⟩
    obtain ⟨b, rfl⟩ := (forkCouponOf_eq_some v p).mp hp
    cases b <;> simp_all
  · rintro (h | h)
    · exact ⟨_, h, (forkCouponOf_eq_some _ p).mpr ⟨false, rfl⟩⟩
    · exact ⟨_, h, (forkCouponOf_eq_some _ p).mpr ⟨true, rfl⟩⟩

omit [Fintype α] [Fintype ε] in
theorem fork_cover_exists_iff (D : EdgeList α ε) (S : Finset (ForkVertex α ε m)) (g : ε) :
    (∃ s ∈ S, forkCoreCovers D g s) ↔
      (forkCoreVertex (forkArm g false) ∈ S ∨ forkCoreVertex (forkArm g true) ∈ S) ∨
      (forkCoreVertex (forkChoice (D.src g) false) ∈ S ∨
        forkCoreVertex (forkChoice (D.src g) true) ∈ S) ∨
      (forkCoreVertex (forkChoice (D.dst g) false) ∈ S ∨
        forkCoreVertex (forkChoice (D.dst g) true) ∈ S) := by
  constructor
  · rintro ⟨s, hs, hc⟩
    rcases s with _ | (⟨i, _ | b⟩ | (⟨a, b⟩ | ⟨h, b⟩ | h)) <;>
      simp only [forkCoreCovers] at hc
    · rcases hc with rfl | rfl <;> cases b <;> simp_all
    · subst h
      cases b <;> simp_all
  · rintro ((h | h) | (h | h) | (h | h)) <;>
      exact ⟨_, h, by simp [forkCoreCovers]⟩

theorem fork_required_iff (D : EdgeList α ε) (S : Finset (ForkVertex α ε m)) :
    requireLeft (Fintype.card (ForkCoordinate α ε m)) (coverConstraint D) (blocksHit forkCouponOf S) ↔
      (∀ i, forkLeaf i false ∈ S ∨ forkLeaf i true ∈ S) ∧
        ∀ g, ∃ s ∈ S, forkCoreCovers D g s := by
  unfold requireLeft
  apply and_congr
  · constructor
    · intro h i
      have hi := (mem_forkCouponBlocks S (.inl (forkCoordinateEquiv i))).mp (h _)
      simpa [forkCouponVertex] using hi
    · intro h j
      apply (mem_forkCouponBlocks S (.inl j)).mpr
      exact h (forkCoordinateEquiv.symm j)
  · unfold coverConstraint
    apply forall_congr'
    intro g
    rw [fork_cover_exists_iff]
    simp only [Finset.mem_toRight, mem_forkCouponBlocks, forkCouponVertex]

theorem fork_edge_pdimClosedForm (D : EdgeList α ε) :
    pdimClosedForm (ForkVertex α ε m) (edgeSystem (forkGraph D m)).Resolving =
      (Fintype.card (ForkVertex α ε m) : Rat) /
          ((2 * (Fintype.card (ForkCoordinate α ε m) + Fintype.card (α ⊕ ε)) : Nat) : Rat) *
        (((Fintype.card (ForkCoordinate α ε m) + Fintype.card (α ⊕ ε) : Nat) : Rat) *
          harmonic (Fintype.card (ForkCoordinate α ε m) + Fintype.card (α ⊕ ε)) -
          ∑ k ∈ Finset.range (Fintype.card (α ⊕ ε)),
            (resolvingCount (α ⊕ ε) (coverConstraint D) k : Rat) /
              (Nat.choose (Fintype.card (ForkCoordinate α ε m) + Fintype.card (α ⊕ ε) - 1)
                (Fintype.card (ForkCoordinate α ε m) + k) : Rat)) := by
  have hres : ∀ S, (edgeSystem (forkGraph D m)).Resolving S ↔
      requireLeft (Fintype.card (ForkCoordinate α ε m)) (coverConstraint D) (blocksHit forkCouponOf S) :=
    fun S => (fork_edge_resolving_iff D S).trans (fork_required_iff D S).symm
  rw [pdimClosedForm_congr hres,
    pdimClosedForm_blocksHit forkCouponOf 2 (by decide) forkCoupon_fiber_card _
      (requireLeft_upwardClosed _ (coverConstraint_upwardClosed D))
      (requireLeft_univ _ (coverConstraint_univ D)),
    pdimClosedForm_requireLeft _ _ (by simp [ForkCoordinate])]
  simp [ForkCoupon]

end ProbMetricDimProof.Hardness
