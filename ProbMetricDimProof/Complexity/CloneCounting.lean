import ProbMetricDimProof.Complexity.VertexCover
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting subsets of cloned vertices

Replacing each original vertex by `t` independent copies assigns weight
`2^t - 1` to every active original vertex. This exact fiber-counting identity
is used to extract maximum-size independent sets from a total cover count.
-/

namespace ProbMetricDimProof.Hardness

open scoped BigOperators

variable {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]

def cloneSupport (S : Finset (V × T)) : Finset V := S.image Prod.fst

def cloneFiber (S : Finset (V × T)) (v : V) : Finset T :=
  (S.filter fun x => x.1 = v).image Prod.snd

@[simp]
theorem mem_cloneFiber (S : Finset (V × T)) (v : V) (t : T) :
    t ∈ cloneFiber S v ↔ (v, t) ∈ S := by
  simp only [cloneFiber, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, ha⟩, hb⟩
    simpa [ha, hb] using hab
  · intro h
    exact ⟨v, t, ⟨h, rfl⟩, rfl⟩

theorem mem_cloneSupport (S : Finset (V × T)) (v : V) :
    v ∈ cloneSupport S ↔ (cloneFiber S v).Nonempty := by
  simp only [cloneSupport, Finset.mem_image, Prod.exists, Finset.Nonempty, mem_cloneFiber]
  constructor
  · rintro ⟨a, t, hat, rfl⟩
    exact ⟨t, hat⟩
  · rintro ⟨t, ht⟩
    exact ⟨v, t, ht, rfl⟩

def assembleClones (I : Finset V) (f : I → {U : Finset T // U.Nonempty}) : Finset (V × T) :=
  Finset.univ.biUnion fun v : I => (f v).val.image fun t => (v.val, t)

@[simp]
theorem mem_assembleClones (I : Finset V) (f : I → {U : Finset T // U.Nonempty})
    (v : V) (t : T) : (v, t) ∈ assembleClones I f ↔ ∃ hv : v ∈ I, t ∈ (f ⟨v, hv⟩).val := by
  simp only [assembleClones, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u, hu⟩, t', ht', heq, rfl⟩
    change u = v at heq
    subst u
    exact ⟨hu, ht'⟩
  · rintro ⟨hv, ht⟩
    exact ⟨⟨v, hv⟩, t, ht, rfl, rfl⟩

theorem cloneSupport_assembleClones (I : Finset V)
    (f : I → {U : Finset T // U.Nonempty}) : cloneSupport (assembleClones I f) = I := by
  ext v
  rw [mem_cloneSupport]
  constructor
  · rintro ⟨t, ht⟩
    exact (mem_assembleClones I f v t).mp ((mem_cloneFiber _ _ _).mp ht) |>.choose
  · intro hv
    obtain ⟨t, ht⟩ := (f ⟨v, hv⟩).property
    exact ⟨t, (mem_cloneFiber _ _ _).mpr ((mem_assembleClones I f v t).mpr ⟨hv, ht⟩)⟩

/-- A subset with support `I` is precisely a nonempty subset of copies at each `v ∈ I`. -/
def cloneSupportEquiv (I : Finset V) :
    {S : Finset (V × T) // cloneSupport S = I} ≃
      (I → {U : Finset T // U.Nonempty}) where
  toFun S v := ⟨cloneFiber S.val v.val,
    (mem_cloneSupport S.val v.val).mp (S.property.symm ▸ v.property)⟩
  invFun f := ⟨assembleClones I f, cloneSupport_assembleClones I f⟩
  left_inv S := by
    apply Subtype.ext
    ext ⟨v, t⟩
    simp only [mem_assembleClones, mem_cloneFiber]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro ht
      have hv : v ∈ I := S.property ▸ Finset.mem_image.mpr ⟨(v, t), ht, rfl⟩
      exact ⟨hv, ht⟩
  right_inv f := by
    funext v
    apply Subtype.ext
    ext t
    simp only [mem_cloneFiber, mem_assembleClones]
    constructor
    · rintro ⟨hv, ht⟩
      exact ht
    · intro ht
      exact ⟨v.property, ht⟩

theorem card_nonempty_finsets : Fintype.card {U : Finset T // U.Nonempty} =
    2 ^ Fintype.card T - 1 := by
  rw [Fintype.card_subtype]
  have hfilter : ((Finset.univ : Finset (Finset T)).filter Finset.Nonempty) =
      Finset.univ.erase ∅ := by
    ext U
    simp [Finset.nonempty_iff_ne_empty]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset]

theorem card_cloneSupport_fiber (I : Finset V) :
    Fintype.card {S : Finset (V × T) // cloneSupport S = I} =
      (2 ^ Fintype.card T - 1) ^ I.card := by
  rw [Fintype.card_congr (cloneSupportEquiv (T := T) I), Fintype.card_fun,
    card_nonempty_finsets, Fintype.card_coe]

/-- Exact weighted count of every property that depends only on the active original vertices. -/
theorem card_cloneFilter (C : Finset V → Prop) [DecidablePred C] :
    ((Finset.univ : Finset (Finset (V × T))).filter fun S => C (cloneSupport S)).card =
      ∑ I : Finset V, if C I then (2 ^ Fintype.card T - 1) ^ I.card else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := cloneSupport)
    (t := (Finset.univ : Finset (Finset V)))]
  · apply Finset.sum_congr rfl
    intro I _
    by_cases hC : C I
    · rw [if_pos hC]
      have hfilter :
          (((Finset.univ : Finset (Finset (V × T))).filter fun S => C (cloneSupport S)).filter
            fun S => cloneSupport S = I) = Finset.univ.filter fun S => cloneSupport S = I := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact And.right
        · intro hS
          exact ⟨hS.symm ▸ hC, hS⟩
      rw [hfilter, ← Fintype.card_subtype]
      exact card_cloneSupport_fiber I
    · rw [if_neg hC]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact hC (hS.2 ▸ hS.1)
  · simp

end ProbMetricDimProof.Hardness
