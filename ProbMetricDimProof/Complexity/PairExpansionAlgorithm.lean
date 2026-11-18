import ProbMetricDimProof.Complexity.PairPolynomial
import ProbMetricDimProof.Complexity.ProfileAlgorithm
import Mathlib.LinearAlgebra.Matrix.Block

set_option backward.isDefEq.respectTransparency false

/-! Invert the triangular coefficient transform induced by replacing coupons with pairs. -/

namespace ProbMetricDimProof

open Polynomial Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped Matrix BigOperators RatTable LinearSystemInput LinearSolveResult

def pairExpansionCoeff (j k : Nat) : Nat :=
  if j ≤ k then Nat.choose j (k - j) * 2 ^ (j - (k - j)) else 0

theorem coeff_pairPower {R : Type*} [CommSemiring R] (j k : Nat) :
    (((2 * X + X ^ 2 : R[X]) ^ j).coeff k) = (pairExpansionCoeff j k : R) := by
  have hq : (2 * X + X ^ 2 : R[X]) = X * (X + C 2) := by
    simp only [map_ofNat]
    ring
  rw [hq, mul_pow, coeff_X_pow_mul', coeff_X_add_C_pow]
  by_cases h : j ≤ k <;> simp [pairExpansionCoeff, h, Nat.cast_mul, Nat.cast_pow, mul_comm]

def pairExpansionMatrix (M : Nat) : Matrix (Fin M) (Fin M) Rat :=
  fun k j => (pairExpansionCoeff j.val k.val : Rat)

theorem pairExpansionMatrix_injective (M : Nat) :
    Function.Injective (pairExpansionMatrix M).mulVec := by
  have ht : (pairExpansionMatrix M).IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    simp [pairExpansionMatrix, pairExpansionCoeff, not_le.mpr hij']
  have hd : (pairExpansionMatrix M).det ≠ 0 := ht.det_ne_zero_iff.mpr (by
    intro i
    simp [Matrix.diag, pairExpansionMatrix, pairExpansionCoeff])
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)

theorem coeff_pair_comp (M : Nat) (P : Rat[X]) (hP : P.natDegree ≤ M) (k : Fin M) :
    ((P.comp (2 * X + X ^ 2)).coeff k.val) =
      ∑ j : Fin M, (pairExpansionCoeff j.val k.val : Rat) * P.coeff j.val := by
  have hp := P.as_sum_range_C_mul_X_pow' (n := M + 1) (by omega)
  conv_lhs => rw [hp, Polynomial.sum_comp]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, coeff_pairPower]
  rw [Finset.sum_range_succ]
  have hz : pairExpansionCoeff M k.val = 0 := by
    simp [pairExpansionCoeff, not_le.mpr k.isLt]
  rw [hz, Nat.cast_zero, mul_zero, add_zero]
  symm
  simpa only [mul_comm] using Fin.sum_univ_eq_sum_range
    (fun j : Nat => (pairExpansionCoeff j k.val : Rat) * P.coeff j) M

def pairExpansionTable (M : Nat) : RatTable :=
  ⟨M, M, (List.range M).map fun k => (List.range M).map fun j => (pairExpansionCoeff j k : Rat)⟩

theorem pairExpansionTable_toMatrix (M : Nat) :
    (pairExpansionTable M).toMatrix = pairExpansionMatrix M := by
  ext k j
  simp [pairExpansionTable, pairExpansionMatrix, RatTable.toMatrix, RatTable.entry]

def collapsePairProfile (M : Nat) (values : List Rat) : List Rat :=
  (ratSolve ⟨pairExpansionTable M, values⟩).solution.getD []

theorem collapsePairProfile_eq_of_entries (M : Nat) (P : Rat[X]) (hP : P.natDegree ≤ M)
    (values : List Rat)
    (hv : ∀ k : Fin M, values.getD k.val 0 = (P.comp (2 * X + X ^ 2)).coeff k.val) :
    collapsePairProfile M values = List.ofFn (fun k : Fin M => P.coeff k.val) := by
  unfold collapsePairProfile
  rw [ratSolve_eq_some_of_injective _ _ (fun k => P.coeff k.val)]
  · rfl
  · rw [pairExpansionTable_toMatrix]
    exact pairExpansionMatrix_injective M
  · rw [pairExpansionTable_toMatrix]
    funext k
    change (pairExpansionMatrix M *ᵥ (fun j => P.coeff j.val)) (show Fin M from k) = _
    exact (coeff_pair_comp M P hP k).symm.trans (hv k).symm

theorem collapsePairProfile_eq (M : Nat) (P : Rat[X]) (hP : P.natDegree ≤ M) :
    collapsePairProfile M (List.ofFn fun k : Fin M => (P.comp (2 * X + X ^ 2)).coeff k.val) =
      List.ofFn (fun k : Fin M => P.coeff k.val) := by
  unfold collapsePairProfile
  rw [ratSolve_eq_some_of_injective _ _ (fun k => P.coeff k.val)]
  · rfl
  · rw [pairExpansionTable_toMatrix]
    exact pairExpansionMatrix_injective M
  · rw [pairExpansionTable_toMatrix]
    funext k
    have hk : k.val < M := k.isLt
    change (pairExpansionMatrix M *ᵥ (fun j => P.coeff j.val)) (show Fin M from k) = _
    rw [show (pairExpansionMatrix M *ᵥ (fun j => P.coeff j.val)) (show Fin M from k) =
      (P.comp (2 * X + X ^ 2)).coeff k.val from (coeff_pair_comp M P hP k).symm]
    simp [hk]

theorem collapsePairResolvingProfile {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (A : Finset V → Prop) [DecidablePred A] (B : Finset W → Prop) [DecidablePred B]
    (hsize : Fintype.card V ≤ Fintype.card W)
    (hpoly : resolvingPolynomial W B = (resolvingPolynomial V A).comp (2 * X + X ^ 2)) :
    collapsePairProfile (Fintype.card V)
      (List.ofFn fun k : Fin (Fintype.card W) => (resolvingCount W B k.val : Rat)) =
        List.ofFn (fun k : Fin (Fintype.card V) => (resolvingCount V A k.val : Rat)) := by
  let P : Rat[X] := (resolvingPolynomial V A).map (Int.castRingHom Rat)
  have hp : P.natDegree ≤ Fintype.card V :=
    Polynomial.natDegree_map_le.trans (Hardness.resolvingPolynomial_natDegree_le_card A)
  have hm : (resolvingPolynomial W B).map (Int.castRingHom Rat) = P.comp (2 * X + X ^ 2) := by
    rw [hpoly, Polynomial.map_comp]
    simp [P]
  have hv : ∀ k : Fin (Fintype.card V),
      (List.ofFn fun i : Fin (Fintype.card W) => (resolvingCount W B i.val : Rat)).getD k.val 0 =
        (P.comp (2 * X + X ^ 2)).coeff k.val := by
    intro k
    have hk : k.val < Fintype.card W := lt_of_lt_of_le k.isLt hsize
    rw [← hm]
    simp [List.getD, hk, Polynomial.coeff_map, coeff_resolvingPolynomial]
  rw [collapsePairProfile_eq_of_entries _ P hp _ hv]
  simp [P, Polynomial.coeff_map, coeff_resolvingPolynomial]

@[fun_prop]
theorem polyTime_pairExpansionCoeff :
    ComputableInPolyTime (fun p : Nat × Nat => pairExpansionCoeff p.1 p.2)
      (encPair encUnary encUnary) encNat := by
  unfold pairExpansionCoeff
  fun_prop

@[fun_prop]
theorem polyTime_pairExpansionTable :
    ComputableInPolyTime pairExpansionTable encUnary RatTable.enc := by
  unfold pairExpansionTable
  fun_prop

@[fun_prop]
theorem polyTime_collapsePairProfile :
    ComputableInPolyTime (fun p : Nat × List Rat => collapsePairProfile p.1 p.2)
      (encPair encUnary (encList encRat)) (encList encRat) := by
  unfold collapsePairProfile
  fun_prop

end ProbMetricDimProof
