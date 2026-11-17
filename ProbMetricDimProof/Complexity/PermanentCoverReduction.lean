import ProbMetricDimProof.Complexity.MatrixCellEncoding
import ProbMetricDimProof.Complexity.GraphCoverEncoding
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

set_option backward.isDefEq.respectTransparency true

/-!
# A polynomial-time metric reduction from the permanent to vertex-cover counting

The conflict graph has one vertex for each true matrix cell, cloned `v + 2`
times. Independent sets activate a partial matching. Their total number is
the matching polynomial evaluated at `2^(v+2) - 1`; integer division extracts
the perfect-matching coefficient. This closes the source-hardness obligation
using CSLib's verified Valiant theorem.
-/

namespace ProbMetricDimProof.Hardness

open Turing.MultiTapeTM Cslib.Complexity
open scoped CoverInput

def clonedCellIndex (A : List (List Bool)) (u : Nat) : Nat :=
  let cells := trueCells A
  let t := cloneWidth cells.length
  cells.getD (u / t) 0

def matrixCellConflictTest (p : (Nat × Nat) × Nat) : Bool :=
  !(p.1.1 == p.1.2) &&
    ((p.1.1 / p.2 == p.1.2 / p.2) || (p.1.1 % p.2 == p.1.2 % p.2))

def clonedCellAdj (A : List (List Bool)) (u v : Nat) : Bool :=
  matrixCellConflictTest ((clonedCellIndex A u, clonedCellIndex A v), A.length)

def permanentCoverInput (A : List (List Bool)) : CoverInput :=
  graphCoverInput ((trueCells A).length * cloneWidth (trueCells A).length) (clonedCellAdj A)

def permanentCoverDecode (A : List (List Bool)) (count : Nat) : Nat :=
  count / cloneBase (trueCells A).length ^ A.length

noncomputable def clonedCellEquiv (A : List (List Bool)) :
    Fin ((trueCells A).length * cloneWidth (trueCells A).length) ≃
      MatrixCell A × Fin (cloneWidth (trueCells A).length) :=
  finProdFinEquiv.symm.trans ((matrixCellEquiv A).prodCongr (Equiv.refl _))

theorem matrixCellFlat_injective (A : List (List Bool)) :
    Function.Injective (fun x : MatrixCell A => x.val.1.val * A.length + x.val.2.val) := by
  intro x y h
  apply Subtype.ext
  apply finProdFinEquiv.injective
  apply Fin.ext
  simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using h

theorem clonedCellEquiv_row (A : List (List Bool))
    (u : Fin ((trueCells A).length * cloneWidth (trueCells A).length)) :
    (clonedCellEquiv A u).1.val.1.val =
      ((trueCells A).getD (u.val / cloneWidth (trueCells A).length) 0) / A.length := by
  change (indexedMatrixCell A (finProdFinEquiv.symm u).1).val.1.val = _
  rw [indexedMatrixCell_row]
  have hdiv : u.val / cloneWidth (trueCells A).length < (trueCells A).length :=
    (finProdFinEquiv.symm u).1.isLt
  rw [List.getD_eq_getElem _ _ hdiv]
  rfl

theorem clonedCellEquiv_column (A : List (List Bool))
    (u : Fin ((trueCells A).length * cloneWidth (trueCells A).length)) :
    (clonedCellEquiv A u).1.val.2.val =
      ((trueCells A).getD (u.val / cloneWidth (trueCells A).length) 0) % A.length := by
  change (indexedMatrixCell A (finProdFinEquiv.symm u).1).val.2.val = _
  rw [indexedMatrixCell_column]
  have hdiv : u.val / cloneWidth (trueCells A).length < (trueCells A).length :=
    (finProdFinEquiv.symm u).1.isLt
  rw [List.getD_eq_getElem _ _ hdiv]
  rfl

theorem clonedCellEquiv_flat (A : List (List Bool))
    (u : Fin ((trueCells A).length * cloneWidth (trueCells A).length)) :
    (clonedCellEquiv A u).1.val.1.val * A.length + (clonedCellEquiv A u).1.val.2.val =
      (trueCells A).getD (u.val / cloneWidth (trueCells A).length) 0 := by
  rw [clonedCellEquiv_row, clonedCellEquiv_column]
  simpa only [Nat.mul_comm] using Nat.div_add_mod
    ((trueCells A).getD (u.val / cloneWidth (trueCells A).length) 0) A.length

theorem clonedCellAdj_correct (A : List (List Bool))
    (u v : Fin ((trueCells A).length * cloneWidth (trueCells A).length)) :
    clonedCellAdj A u.val v.val = true ↔
      CellConflict (clonedCellEquiv A u).1 (clonedCellEquiv A v).1 := by
  have hne : (trueCells A).getD (u.val / cloneWidth (trueCells A).length) 0 ≠
        (trueCells A).getD (v.val / cloneWidth (trueCells A).length) 0 ↔
      (clonedCellEquiv A u).1 ≠ (clonedCellEquiv A v).1 := by
    rw [← clonedCellEquiv_flat A u, ← clonedCellEquiv_flat A v]
    exact (matrixCellFlat_injective A).ne_iff
  simp only [clonedCellAdj, matrixCellConflictTest, clonedCellIndex,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
  change _ ↔ CellConflict (clonedCellEquiv A u).1 (clonedCellEquiv A v).1
  rw [CellConflict, hne]
  simp only [← clonedCellEquiv_row, ← clonedCellEquiv_column, Fin.val_inj]

theorem permanentCoverInput_count (A : List (List Bool)) :
    coverCount (permanentCoverInput A) =
      ((Finset.univ : Finset (Finset (MatrixCell A × Fin (cloneWidth (trueCells A).length)))).filter
        fun S => IsPartialMatching (cloneSupport S)).card := by
  rw [permanentCoverInput, coverCount_graphCoverInput]
  apply card_filter_finset_equiv (clonedCellEquiv A)
  intro S
  rw [graphIndependent_map_iff _ _ (clonedCellEquiv A)
    (fun x y => CellConflict x.1 y.1)
    (fun _ _ h => cellConflict_symm h) (fun x => cellConflict_irrefl x.1)
    (clonedCellAdj_correct A)]
  exact (partialMatching_cloneSupport_iff _).symm

/-- One graph-cover answer recovers the 0/1 permanent, including empty and zero matrices. -/
theorem permanentCoverReduction_correct (A : List (List Bool)) :
    permanentCoverDecode A (coverCount (permanentCoverInput A)) = ZeroOnePermanent A := by
  rw [permanentCoverDecode, permanentCoverInput_count, card_cloneFilter]
  have hB : 2 ^ Fintype.card (MatrixCell A) < cloneBase (trueCells A).length := by
    rw [← length_trueCells_eq_card]
    exact cloneBase_gt _
  have h := weightedSubsetCount_div (IsPartialMatching (A := A)) A.length
    (cloneBase (trueCells A).length) partialMatching_card_le hB
  rw [sizedPartialMatchingCount_eq_permanent] at h
  simpa only [weightedSubsetCount, Fintype.card_fin, cloneBase] using h

@[fun_prop]
theorem polyTime_cloneWidth :
    ComputableInPolyTime cloneWidth encUnary encUnary := by
  unfold cloneWidth
  fun_prop

@[fun_prop]
theorem polyTime_cloneBase :
    ComputableInPolyTime cloneBase encUnary encNat := by
  unfold cloneBase
  fun_prop

@[fun_prop]
theorem polyTime_clonedCellIndex :
    ComputableInPolyTime (fun p : List (List Bool) × Nat => clonedCellIndex p.1 p.2)
      (encPair encBoolTable encUnary) encUnary := by
  unfold clonedCellIndex
  fun_prop

@[fun_prop]
theorem polyTime_clonedCellIndex' {X : Type} {enc : X ↪ List Bool}
    {A : X → List (List Bool)} {u : X → Nat}
    (hA : ComputableInPolyTime A enc encBoolTable)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x => clonedCellIndex (A x) (u x)) enc encUnary :=
  polyTime_clonedCellIndex.comp (g := fun x => (A x, u x)) (hA.prod hu)

@[fun_prop]
theorem polyTime_matrixCellConflictTest :
    ComputableInPolyTime matrixCellConflictTest
      (encPair (encPair encUnary encUnary) encUnary) encBool := by
  unfold matrixCellConflictTest
  fun_prop

@[fun_prop]
theorem polyTime_clonedCellAdj :
    ComputableInPolyTime (fun p : List (List Bool) × (Nat × Nat) =>
      clonedCellAdj p.1 p.2.1 p.2.2)
      (encPair encBoolTable (encPair encUnary encUnary)) encBool := by
  unfold clonedCellAdj
  apply polyTime_matrixCellConflictTest.comp
    (g := fun p : List (List Bool) × (Nat × Nat) =>
      ((clonedCellIndex p.1 p.2.1, clonedCellIndex p.1 p.2.2), p.1.length))
  fun_prop

@[fun_prop]
theorem polyTime_clonedCellAdj' {X : Type} {enc : X ↪ List Bool}
    {A : X → List (List Bool)} {u v : X → Nat}
    (hA : ComputableInPolyTime A enc encBoolTable)
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => clonedCellAdj (A x) (u x) (v x)) enc encBool :=
  polyTime_clonedCellAdj.comp (g := fun x => (A x, (u x, v x))) (hA.prod (hu.prod hv))

theorem polyTime_permanentCoverInput :
    ComputableInPolyTime permanentCoverInput encBoolTable CoverInput.enc := by
  have he : ComputableInPolyTime
      (fun A => graphEdges ((trueCells A).length * cloneWidth (trueCells A).length) (clonedCellAdj A))
      encBoolTable (encList (encPair encUnary encUnary)) := by
    unfold graphEdges
    fun_prop
  unfold permanentCoverInput graphCoverInput
  fun_prop

theorem polyTime_permanentCoverDecode :
    ComputableInPolyTime (fun p : List (List Bool) × Nat => permanentCoverDecode p.1 p.2)
      (encPair encBoolTable encNat) encNat := by
  unfold permanentCoverDecode
  fun_prop

theorem metricReducible_permanent_coverCount :
    MetricReducible encBoolTable CoverInput.enc encNat encNat ZeroOnePermanent coverCount :=
  ⟨permanentCoverInput, (fun p => permanentCoverDecode p.1 p.2),
    polyTime_permanentCoverInput, polyTime_permanentCoverDecode,
    fun A => (permanentCoverReduction_correct A).symm⟩

/-- Source hardness obtained from CSLib's verified Valiant theorem. -/
theorem coverCount_sharpPMetricHard : SharpPMetricHard CoverInput.enc encNat coverCount :=
  zeroOnePermanent_sharpPMetricComplete.2.trans metricReducible_permanent_coverCount

end ProbMetricDimProof.Hardness
