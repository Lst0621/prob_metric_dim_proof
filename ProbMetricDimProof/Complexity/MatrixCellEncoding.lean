import ProbMetricDimProof.Complexity.MatchingSource
import ProbMetricDimProof.Complexity.CoverReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Explicit enumeration of the true cells of a Boolean table

The list contains row-major indices below `n²`, so it is generated in
polynomial time even on ragged input. Its indices are in bijection with the
finite cell type used in the permanent's matching interpretation.
-/

namespace ProbMetricDimProof.Hardness

open Cslib.Complexity Turing.MultiTapeTM

def trueCells (A : List (List Bool)) : List Nat :=
  (List.range (A.length * A.length)).filter fun k =>
    (A.getD (k / A.length) []).getD (k % A.length) false

@[simp]
theorem mem_trueCells (A : List (List Bool)) (k : Nat) :
    k ∈ trueCells A ↔ k < A.length * A.length ∧
      (A.getD (k / A.length) []).getD (k % A.length) false = true := by
  simp [trueCells]

theorem nodup_trueCells (A : List (List Bool)) : (trueCells A).Nodup :=
  List.nodup_range.filter _

def indexedMatrixCell (A : List (List Bool)) (i : Fin (trueCells A).length) : MatrixCell A := by
  let k := (trueCells A)[i.val]
  have hk := (mem_trueCells A k).mp (List.getElem_mem i.isLt)
  have hn : 0 < A.length := by nlinarith [hk.1]
  have hrow : k / A.length < A.length := (Nat.div_lt_iff_lt_mul hn).mpr hk.1
  have hcol : k % A.length < A.length := Nat.mod_lt _ hn
  refine ⟨(⟨k / A.length, hrow⟩, ⟨k % A.length, hcol⟩), ?_⟩
  simpa only [List.getD_eq_getElem _ _ hrow] using hk.2

@[simp]
theorem indexedMatrixCell_row (A : List (List Bool)) (i : Fin (trueCells A).length) :
    (indexedMatrixCell A i).val.1.val = (trueCells A)[i.val] / A.length := rfl

@[simp]
theorem indexedMatrixCell_column (A : List (List Bool)) (i : Fin (trueCells A).length) :
    (indexedMatrixCell A i).val.2.val = (trueCells A)[i.val] % A.length := rfl

theorem indexedMatrixCell_flat (A : List (List Bool)) (i : Fin (trueCells A).length) :
    (indexedMatrixCell A i).val.1.val * A.length + (indexedMatrixCell A i).val.2.val =
      (trueCells A)[i.val] := by
  simp only [indexedMatrixCell_row, indexedMatrixCell_column]
  simpa only [Nat.mul_comm] using Nat.div_add_mod (trueCells A)[i.val] A.length

theorem indexedMatrixCell_injective (A : List (List Bool)) :
    Function.Injective (indexedMatrixCell A) := by
  intro i j hij
  have h := congrArg (fun x : MatrixCell A => x.val.1.val * A.length + x.val.2.val) hij
  simp only [indexedMatrixCell_flat] at h
  exact Fin.ext ((nodup_trueCells A).getElem_inj.mp h)

theorem indexedMatrixCell_surjective (A : List (List Bool)) :
    Function.Surjective (indexedMatrixCell A) := by
  intro x
  let k := (finProdFinEquiv x.val).val
  have hp := (finProdFinEquiv (m := A.length) (n := A.length)).symm_apply_apply x.val
  have hrow : k / A.length = x.val.1.val := congrArg (fun z => z.1.val) hp
  have hcol : k % A.length = x.val.2.val := congrArg (fun z => z.2.val) hp
  have hk : k ∈ trueCells A := by
    rw [mem_trueCells]
    refine ⟨(finProdFinEquiv x.val).isLt, ?_⟩
    rw [hrow, hcol, List.getD_eq_getElem _ _ x.val.1.isLt]
    exact x.property
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hk
  refine ⟨i, Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
  · simpa only [indexedMatrixCell_row, ← List.get_eq_getElem, hi] using hrow
  · simpa only [indexedMatrixCell_column, ← List.get_eq_getElem, hi] using hcol

noncomputable def matrixCellEquiv (A : List (List Bool)) :
    Fin (trueCells A).length ≃ MatrixCell A :=
  Equiv.ofBijective (indexedMatrixCell A)
    ⟨indexedMatrixCell_injective A, indexedMatrixCell_surjective A⟩

@[simp]
theorem matrixCellEquiv_apply (A : List (List Bool)) (i : Fin (trueCells A).length) :
    matrixCellEquiv A i = indexedMatrixCell A i := rfl

theorem length_trueCells_eq_card (A : List (List Bool)) :
    (trueCells A).length = Fintype.card (MatrixCell A) := by
  simpa using Fintype.card_congr (matrixCellEquiv A)

@[fun_prop]
theorem polyTime_trueCells :
    ComputableInPolyTime trueCells encBoolTable (encList encUnary) := by
  unfold trueCells encBoolTable
  fun_prop

end ProbMetricDimProof.Hardness
