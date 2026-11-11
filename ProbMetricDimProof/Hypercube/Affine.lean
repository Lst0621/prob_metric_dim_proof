import ProbMetricDimProof.Hypercube.GraphModel
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith

/-! Affine sections of the Boolean cube: the elementary half-cube bound. -/
namespace ProbMetricDimProof.Hypercube
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

def affine (c : Int) (a : I → Int) (x : Vertex I) : Int :=
  c + ∑ i, if x i then a i else 0

def zeroSet (c : Int) (a : I → Int) : Finset (Vertex I) :=
  Finset.univ.filter fun x => affine c a x = 0

@[simp] theorem mem_zeroSet (c : Int) (a : I → Int) (x : Vertex I) :
    x ∈ zeroSet c a ↔ affine c a x = 0 := by simp [zeroSet]

@[simp] theorem affine_false (c : Int) (a : I → Int) :
    affine c a (fun _ => false) = c := by simp [affine]

theorem affine_update (c : Int) (a : I → Int) (x : Vertex I) (i : I) (b : Bool) :
    affine c a (Function.update x i b) =
      affine c a x + (if b then a i else 0) - (if x i then a i else 0) := by
  unfold affine
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have heq : (∑ j ∈ Finset.univ.erase i,
      if Function.update x i b j then a j else 0) =
      ∑ j ∈ Finset.univ.erase i, if x j then a j else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self]
  rw [heq]
  omega

theorem affine_flip (c : Int) (a : I → Int) (x : Vertex I) (i : I) :
    affine c a (flip x i) = affine c a x + (if x i then -a i else a i) := by
  rw [flip, affine_update]
  cases x i <;> simp <;> omega

theorem zeroSet_disjoint_flip (c : Int) (a : I → Int) {i : I} (hi : a i ≠ 0) :
    Disjoint (zeroSet c a) ((zeroSet c a).image fun x => flip x i) := by
  apply Finset.disjoint_left.mpr
  intro x hx hxf
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxf
  have hx' := (mem_zeroSet _ _ _).mp hx
  have hy' := (mem_zeroSet _ _ _).mp hy
  rw [affine_flip, hy'] at hx'
  cases hyi : y i <;> simp_all [hyi]

/-- Flipping a coordinate with nonzero coefficient injects the zero section
into its complement. Thus any nonconstant affine section has at most half
of all Boolean words. -/
theorem twice_card_zeroSet_le (c : Int) (a : I → Int) {i : I} (hi : a i ≠ 0) :
    2 * (zeroSet c a).card ≤ 2 ^ Fintype.card I := by
  have hc : ((zeroSet c a).image fun x => flip x i).card = (zeroSet c a).card :=
    Finset.card_image_of_injective _ (by
      intro x y h
      have := congrArg (fun z => flip z i) h
      simpa using this)
  have hb := Finset.card_le_univ ((zeroSet c a) ∪
    (zeroSet c a).image (fun x => flip x i))
  rw [Finset.card_union_of_disjoint (zeroSet_disjoint_flip c a hi), hc, card_vertex] at hb
  omega

/-- At equality each coordinate fiber has exactly one zero. -/
theorem zero_or_flip_zero_of_twice_card_eq (c : Int) (a : I → Int)
    {i : I} (hi : a i ≠ 0)
    (hcard : 2 * (zeroSet c a).card = 2 ^ Fintype.card I) (x : Vertex I) :
    affine c a x = 0 ∨ affine c a (flip x i) = 0 := by
  have hc : ((zeroSet c a).image fun x => flip x i).card = (zeroSet c a).card :=
    Finset.card_image_of_injective _ (by
      intro x y h
      have := congrArg (fun z => flip z i) h
      simpa using this)
  have heq : zeroSet c a ∪ (zeroSet c a).image (fun x => flip x i) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint (zeroSet_disjoint_flip c a hi), hc,
      Finset.card_univ, card_vertex]
    omega
  have hx : x ∈ zeroSet c a ∪ (zeroSet c a).image (fun x => flip x i) := by
    rw [heq]; exact Finset.mem_univ _
  rcases Finset.mem_union.mp hx with h | h
  · exact Or.inl ((mem_zeroSet _ _ _).mp h)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    exact Or.inr (by simpa using (mem_zeroSet _ _ _).mp hy)

/-- A two-valued affine sum has at most one nonzero summand. This is the
algebraic reason maximal sections depend on at most two coordinates. -/
theorem two_value_coefficients (c t : Int) (a : I → Int)
    (ht : t ≠ 0)
    (h : ∀ x : Vertex I, affine c a x = 0 ∨ affine c a x = t) :
    ∀ i j, a i ≠ 0 → a j ≠ 0 → i = j := by
  intro i j hi hj
  by_contra hij
  have h0 := h (fun _ => false)
  have h1 := h (Function.update (fun _ => false) i true)
  have h2 := h (Function.update (fun _ => false) j true)
  have h3 := h (Function.update (Function.update (fun _ => false) i true) j true)
  simp only [affine_update, affine_false, Function.update_of_ne (Ne.symm hij),
    Bool.false_eq_true, ↓reduceIte] at h0 h1 h2 h3
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> omega


theorem affine_erase_coefficient (c : Int) (a : I → Int) (x : Vertex I) (i : I) :
    affine c (Function.update a i 0) x = affine c a (Function.update x i false) := by
  unfold affine
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i <;> simp [h, Function.update_of_ne]

/-- Equality in the half-cube bound leaves at most one nonzero coefficient
apart from any selected nonzero coefficient. -/
theorem maximal_zeroSet_support (c : Int) (a : I → Int) {i : I} (hi : a i ≠ 0)
    (hcard : 2 * (zeroSet c a).card = 2 ^ Fintype.card I) :
    ∀ j k, j ≠ i → k ≠ i → a j ≠ 0 → a k ≠ 0 → j = k := by
  have htwo : ∀ x : Vertex I,
      affine c (Function.update a i 0) x = 0 ∨
      affine c (Function.update a i 0) x = -a i := by
    intro x
    rw [affine_erase_coefficient]
    have h := zero_or_flip_zero_of_twice_card_eq c a hi hcard
      (Function.update x i false)
    rw [affine_flip] at h
    simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  intro j k hji hki hj hk
  apply two_value_coefficients c (-a i) (Function.update a i 0) (by omega) htwo j k
  · simpa [hji] using hj
  · simpa [hki] using hk

/-- Maximal affine zero sections are coordinate slices or two-coordinate XOR
hyperplanes. This proof uses fibers, with no distributional counting premise. -/
theorem maximal_zeroSet_classification (c : Int) (a : I → Int)
    (hnonzero : ∃ i, a i ≠ 0)
    (hcard : 2 * (zeroSet c a).card = 2 ^ Fintype.card I) :
    (∃ i b, ∀ x, affine c a x = 0 ↔ x i = b) ∨
      (∃ i j, i ≠ j ∧ ∃ b, ∀ x, affine c a x = 0 ↔ Bool.xor (x i) (x j) = b) := by
  obtain ⟨i, hi⟩ := hnonzero
  have hbase := zero_or_flip_zero_of_twice_card_eq c a hi hcard (fun _ => false)
  rw [affine_flip, affine_false] at hbase
  simp only [Bool.false_eq_true, ↓reduceIte] at hbase
  by_cases hother : ∃ j, j ≠ i ∧ a j ≠ 0
  · obtain ⟨j, hji, hj⟩ := hother
    have hsupp : ∀ k, k ≠ i → k ≠ j → a k = 0 := by
      intro k hki hkj
      by_contra hk
      exact hkj (maximal_zeroSet_support c a hi hcard k j hki hji hk hj)
    have hsum (x : Vertex I) : affine c a x =
        c + (if x i then a i else 0) + (if x j then a j else 0) := by
      unfold affine
      have hsum := Finset.sum_subset (Finset.subset_univ ({i, j} : Finset I))
        (f := fun k => if x k then a k else 0) (by
          intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [hsupp k hk.1 hk.2]
          simp)
      rw [← hsum]
      simp [Ne.symm hji, add_assoc]
    have hjbase := zero_or_flip_zero_of_twice_card_eq c a hi hcard
      (Function.update (fun _ => false) j true)
    rw [affine_flip] at hjbase
    simp [affine_update, hji, Ne.symm hji] at hjbase
    refine Or.inr ⟨i, j, Ne.symm hji, ?_⟩
    rcases hbase with hc | hc
    · refine ⟨false, fun x => ?_⟩
      have haj : a j = -a i := by rcases hjbase with h | h <;> omega
      rw [hsum, hc, haj]
      cases hxi : x i <;> cases hxj : x j <;> simp [hxi, hxj] <;> omega
    · refine ⟨true, fun x => ?_⟩
      have haj : a j = a i := by rcases hjbase with h | h <;> omega
      rw [hsum, haj]
      cases hxi : x i <;> cases hxj : x j <;> simp [hxi, hxj] <;> omega
  · have hsupp : ∀ k, k ≠ i → a k = 0 := by
      intro k hki
      by_contra hk
      exact hother ⟨k, hki, hk⟩
    have hsum (x : Vertex I) : affine c a x = c + (if x i then a i else 0) := by
      unfold affine
      rw [Finset.sum_eq_single i]
      · intro k _ hki
        rw [hsupp k hki]; simp
      · simp
    refine Or.inl ⟨i, ?_⟩
    rcases hbase with hc | hc
    · refine ⟨false, fun x => ?_⟩
      rw [hsum, hc]
      cases hxi : x i <;> simp [hxi, hi]
    · refine ⟨true, fun x => ?_⟩
      rw [hsum]
      cases hxi : x i <;> simp [hxi] <;> omega

end ProbMetricDimProof.Hypercube
