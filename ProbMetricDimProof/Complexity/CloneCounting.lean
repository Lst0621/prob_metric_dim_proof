import ProbMetricDimProof.Complexity.VertexCover
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

/-!
# Subsets of cloned vertices

A subset of `V × T` is determined by its support in `V` and a nonempty fiber
over each supported vertex. `Complexity.PairPolynomial` uses this decomposition
with `T = Bool` for the paired choices of the mixed fork gadget.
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

end ProbMetricDimProof.Hardness
