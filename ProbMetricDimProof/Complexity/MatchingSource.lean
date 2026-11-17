import ProbMetricDimProof.Complexity.CountExtraction
import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic

/-!
# The permanent as a largest independent-set coefficient

The vertices are the true cells of a Boolean matrix. Two cells conflict when
they share a row or a column. Independent subsets are partial matchings, have
size at most the number of rows, and subsets of that size are exactly the
supported permutations counted by the permanent.
-/

namespace ProbMetricDimProof.Hardness

open Cslib.Complexity

abbrev MatrixCell (A : List (List Bool)) :=
  {p : Fin A.length × Fin A.length // A[p.1.val].getD p.2.val false = true}

def IsPartialMatching {A : List (List Bool)} (I : Finset (MatrixCell A)) : Prop :=
  Function.Injective (fun x : I => x.val.val.1) ∧
    Function.Injective (fun x : I => x.val.val.2)

instance (A : List (List Bool)) : DecidablePred (IsPartialMatching (A := A)) := by
  intro I
  unfold IsPartialMatching
  infer_instance

def CellConflict {A : List (List Bool)} (x y : MatrixCell A) : Prop :=
  x ≠ y ∧ (x.val.1 = y.val.1 ∨ x.val.2 = y.val.2)

theorem cellConflict_symm {A : List (List Bool)} : Symmetric (CellConflict (A := A)) := by
  intro x y h
  exact ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩

theorem cellConflict_irrefl {A : List (List Bool)} (x : MatrixCell A) : ¬ CellConflict x x := by
  simp [CellConflict]

theorem partialMatching_iff_no_conflicts {A : List (List Bool)} (I : Finset (MatrixCell A)) :
    IsPartialMatching I ↔ ∀ x ∈ I, ∀ y ∈ I, ¬ CellConflict x y := by
  constructor
  · intro h x hx y hy hxy
    rcases hxy.2 with hr | hc
    · have heq : (⟨x, hx⟩ : I) = ⟨y, hy⟩ := h.1 hr
      exact hxy.1 (congrArg Subtype.val heq)
    · have heq : (⟨x, hx⟩ : I) = ⟨y, hy⟩ := h.2 hc
      exact hxy.1 (congrArg Subtype.val heq)
  · intro h
    constructor
    · intro x y hrow
      apply Subtype.ext
      by_contra hne
      exact h x.val x.property y.val y.property ⟨hne, Or.inl hrow⟩
    · intro x y hcol
      apply Subtype.ext
      by_contra hne
      exact h x.val x.property y.val y.property ⟨hne, Or.inr hcol⟩

theorem partialMatching_card_le {A : List (List Bool)} (I : Finset (MatrixCell A))
    (hI : IsPartialMatching I) : I.card ≤ A.length := by
  have h := Fintype.card_le_of_injective _ hI.1
  simpa using h

theorem partialMatching_cloneSupport_iff {A : List (List Bool)} {T : Type*}
    [Fintype T] [DecidableEq T] (S : Finset (MatrixCell A × T)) :
    IsPartialMatching (cloneSupport S) ↔
      ∀ x ∈ S, ∀ y ∈ S, ¬ CellConflict x.1 y.1 := by
  rw [partialMatching_iff_no_conflicts]
  constructor
  · intro h x hx y hy
    exact h x.1 (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      y.1 (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
  · intro h x hx y hy
    obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, hvy⟩ := Finset.mem_image.mp hy
    simpa only [hux, hvy] using h u hu v hv

abbrev SupportedPermutation (A : List (List Bool)) :=
  {σ : Equiv.Perm (Fin A.length) // ∀ i : Fin A.length, A[i.val].getD (σ i).val false = true}

def permutationCells {A : List (List Bool)} (σ : SupportedPermutation A) : Finset (MatrixCell A) :=
  Finset.univ.image fun i : Fin A.length => (⟨(i, σ.val i), σ.property i⟩ : MatrixCell A)

@[simp]
theorem mem_permutationCells {A : List (List Bool)} (σ : SupportedPermutation A) (x : MatrixCell A) :
    x ∈ permutationCells σ ↔ x.val.2 = σ.val x.val.1 := by
  simp only [permutationCells, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · intro hx
    refine ⟨x.val.1, Subtype.ext ?_⟩
    exact Prod.ext rfl hx.symm

theorem permutationCells_card {A : List (List Bool)} (σ : SupportedPermutation A) :
    (permutationCells σ).card = A.length := by
  rw [permutationCells, Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact congrArg (fun x : MatrixCell A => x.val.1) h

theorem permutationCells_partialMatching {A : List (List Bool)} (σ : SupportedPermutation A) :
    IsPartialMatching (permutationCells σ) := by
  have hcol (x : permutationCells σ) := (mem_permutationCells σ x.val).mp x.property
  constructor
  · intro x y hrow
    change x.val.val.1 = y.val.val.1 at hrow
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext hrow (by rw [hcol x, hcol y, hrow])
  · intro x y hxy
    have hrow : x.val.val.1 = y.val.val.1 :=
      σ.val.injective (by rw [← hcol x, ← hcol y]; exact hxy)
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext hrow hxy

abbrev FullMatching (A : List (List Bool)) :=
  {I : Finset (MatrixCell A) // IsPartialMatching I ∧ I.card = A.length}

noncomputable def matchingRowsEquiv {A : List (List Bool)} (I : FullMatching A) :
    I.val ≃ Fin A.length :=
  Equiv.ofBijective (fun x => x.val.val.1)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨I.property.1.1, by simp [I.property.2]⟩)

noncomputable def matchingColumnsEquiv {A : List (List Bool)} (I : FullMatching A) :
    I.val ≃ Fin A.length :=
  Equiv.ofBijective (fun x => x.val.val.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨I.property.1.2, by simp [I.property.2]⟩)

@[simp]
theorem matchingRowsEquiv_apply {A : List (List Bool)} (I : FullMatching A) (x : I.val) :
    matchingRowsEquiv I x = x.val.val.1 := rfl

@[simp]
theorem matchingColumnsEquiv_apply {A : List (List Bool)} (I : FullMatching A) (x : I.val) :
    matchingColumnsEquiv I x = x.val.val.2 := rfl

noncomputable def matchingPermutation {A : List (List Bool)} (I : FullMatching A) :
    SupportedPermutation A :=
  ⟨(matchingRowsEquiv I).symm.trans (matchingColumnsEquiv I), by
    intro i
    let x := (matchingRowsEquiv I).symm i
    have hx : x.val.val.1 = i := (matchingRowsEquiv I).apply_symm_apply i
    have hcell := x.val.property
    change A[i.val].getD x.val.val.2.val false = true
    simpa only [hx] using hcell⟩

theorem matchingPermutation_at {A : List (List Bool)} (I : FullMatching A) (x : I.val) :
    (matchingPermutation I).val x.val.val.1 = x.val.val.2 := by
  change matchingColumnsEquiv I ((matchingRowsEquiv I).symm (matchingRowsEquiv I x)) = _
  rw [Equiv.symm_apply_apply, matchingColumnsEquiv_apply]

theorem permutationCells_matchingPermutation {A : List (List Bool)} (I : FullMatching A) :
    permutationCells (matchingPermutation I) = I.val := by
  ext x
  rw [mem_permutationCells]
  constructor
  · intro hx
    let y := (matchingRowsEquiv I).symm x.val.1
    have hyrow : y.val.val.1 = x.val.1 := (matchingRowsEquiv I).apply_symm_apply _
    have hycol : y.val.val.2 = x.val.2 := hx.symm
    have hyx : y.val = x := Subtype.ext (Prod.ext hyrow hycol)
    exact hyx ▸ y.property
  · intro hx
    exact (matchingPermutation_at I ⟨x, hx⟩).symm

/-- The finite bijection establishing that the top matching coefficient is the permanent. -/
noncomputable def fullMatchingEquiv (A : List (List Bool)) : SupportedPermutation A ≃ FullMatching A where
  toFun σ := ⟨permutationCells σ, permutationCells_partialMatching σ, permutationCells_card σ⟩
  invFun I := matchingPermutation I
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    let x : MatrixCell A := ⟨(i, σ.val i), σ.property i⟩
    have hx : x ∈ permutationCells σ := (mem_permutationCells σ x).mpr rfl
    exact matchingPermutation_at
      ⟨permutationCells σ, permutationCells_partialMatching σ, permutationCells_card σ⟩ ⟨x, hx⟩
  right_inv I := Subtype.ext (permutationCells_matchingPermutation I)

theorem sizedPartialMatchingCount_eq_permanent (A : List (List Bool)) :
    sizedSubsetCount (IsPartialMatching (A := A)) A.length = ZeroOnePermanent A := by
  rw [sizedSubsetCount, ← Fintype.card_subtype, ← Fintype.card_congr (fullMatchingEquiv A)]
  rw [zeroOnePermanent_eq_card, ← Fintype.card_subtype]
  rfl

end ProbMetricDimProof.Hardness
