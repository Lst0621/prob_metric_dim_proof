import ProbMetricDimProof.Complexity.ProfileAlgorithm
import ProbMetricDimProof.Complexity.CoverWeight

set_option backward.isDefEq.respectTransparency false

/-!
# Recovering cover counts by size

The values `Σ_j c_j y_t^j` at the `N + 1` distinct points `y_t = 3 · 16^t / 15^t` determine the
coefficients `c_0, …, c_N`. CSLib's verified rational solver computes them from the Vandermonde
system. Each entry `y_t^k` is the quotient of two natural powers, so the table is built in
polynomial time.
-/

namespace ProbMetricDimProof.Hardness

open Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped Matrix BigOperators RatTable LinearSystemInput LinearSolveResult

/-- The interpolation point `3 · 16^t / 15^t`. -/
def coverPoint (t : Nat) : Rat := ((3 * 16 ^ t : Nat) : Rat) / ((15 ^ t : Nat) : Rat)

theorem coverPoint_eq (t : Nat) : coverPoint t = 3 * (16 / 15 : Rat) ^ t := by
  rw [coverPoint, div_pow]
  push_cast
  ring

theorem coverPoint_injective : Function.Injective coverPoint := by
  have hmono : StrictMono coverPoint := by
    intro a b hab
    rw [coverPoint_eq, coverPoint_eq]
    have h := pow_lt_pow_right₀ (by norm_num : (1 : Rat) < 16 / 15) hab
    linarith
  exact hmono.injective

/-- The Vandermonde table at the points `coverPoint 0, …, coverPoint N`. -/
def coverPointTable (N : Nat) : RatTable :=
  ⟨N + 1, N + 1, (List.range (N + 1)).map fun t => (List.range (N + 1)).map fun k =>
    (((3 * 16 ^ t) ^ k : Nat) : Rat) / (((15 ^ t) ^ k : Nat) : Rat)⟩

theorem coverPointTable_toMatrix (N : Nat) :
    (coverPointTable N).toMatrix = Matrix.vandermonde fun t : Fin (N + 1) => coverPoint t := by
  ext t k
  have ht : t.val < N + 1 := t.isLt
  have hk : k.val < N + 1 := k.isLt
  simp [coverPointTable, Cslib.RowTable.toMatrix, Cslib.RowTable.entry, Matrix.vandermonde, coverPoint,
    div_pow, ht, hk]

/-- Solve for `c_0, …, c_N` from the values at the `N + 1` points. -/
def solveCoverCounts (N : Nat) (values : List Rat) : List Rat :=
  (ratSolve ⟨coverPointTable N, values⟩).solution.getD []

theorem solveCoverCounts_eq (N : Nat) (c : Nat → Rat) :
    solveCoverCounts N (List.ofFn fun t : Fin (N + 1) =>
      ∑ k ∈ Finset.range (N + 1), c k * coverPoint t ^ k) =
        List.ofFn fun k : Fin (N + 1) => c k := by
  unfold solveCoverCounts
  rw [ratSolve_eq_some_of_injective _ _ (fun k => c k.val)]
  · rfl
  · rw [coverPointTable_toMatrix]
    apply Matrix.mulVec_injective_of_det_ne_zero
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j h
    exact Fin.ext (coverPoint_injective h)
  · rw [coverPointTable_toMatrix]
    funext t
    have ht : t.val < N + 1 := t.isLt
    have hlen : t.val < (List.ofFn fun t : Fin (N + 1) =>
        ∑ k ∈ Finset.range (N + 1), c k * coverPoint t ^ k).length := by simpa using ht
    rw [List.getD_eq_getElem _ _ hlen, List.getElem_ofFn]
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    change ∑ k : Fin (N + 1), coverPoint t ^ (k : Nat) * c k = _
    rw [Fin.sum_univ_eq_sum_range (fun k => coverPoint t ^ k * c k) (N + 1)]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

@[fun_prop]
theorem polyTime_coverPointTable :
    ComputableInPolyTime coverPointTable encUnary RatTable.enc := by
  unfold coverPointTable
  fun_prop

@[fun_prop]
theorem polyTime_solveCoverCounts :
    ComputableInPolyTime (fun p : Nat × List Rat => solveCoverCounts p.1 p.2)
      (encProd encUnary (encList encRat)) (encList encRat) := by
  have hm : ComputableInPolyTime (fun p : Nat × List Rat => coverPointTable p.1)
      (encProd encUnary (encList encRat)) RatTable.enc :=
    polyTime_coverPointTable.comp (ComputableInPolyTime.fst _ _)
  have hz : ComputableInPolyTime (fun _ : Nat × List Rat => ([] : List Rat))
      (encProd encUnary (encList encRat)) (encList encRat) := ComputableInPolyTime.const _
  unfold solveCoverCounts
  fun_prop

end ProbMetricDimProof.Hardness
