import ProbMetricDimProof.Complexity.ManuscriptProbability
import ProbMetricDimProof.Complexity.RationalArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import Mathlib.Data.Fin.Rev

set_option backward.isDefEq.respectTransparency false

/-! The two rational systems in Section 7.5 and their certified solver. -/

namespace ProbMetricDimProof.Hardness.Unified

open Polynomial Cslib.LinearAlgebra Turing.MultiTapeTM ProbMetricDimProof.Counting
open scoped BigOperators Matrix RatTable LinearSystemInput LinearSolveResult
attribute [local instance] Classical.propDecidable

noncomputable def testBasis (notion : PdimNotion) (k : ℕ) : ℚ[X] :=
  if notion = .mixed then (1 - X) ^ k else X ^ k

private def halfInteger (k : ℕ) : ℚ := ((k : ℚ) + 1) / 2

private theorem halfInteger_pos (k : ℕ) : 0 < halfInteger k := by
  unfold halfInteger
  positivity

private theorem risingProduct_add (x : ℚ) (a b : ℕ) :
    risingProduct x (a + b) = risingProduct x a * risingProduct (x + a) b := by
  unfold risingProduct
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  ring

noncomputable def manuscriptMatrix (notion : PdimNotion) (q base : ℕ) : Matrix (Fin q) (Fin q) ℚ :=
  Matrix.of fun j k =>
    coefficientAverage (testBasis notion k.val * leafProbability notion ^ (base + j.val))

private theorem standard_matrix_entry (notion : PdimNotion) (h : notion ≠ .mixed)
    {q base : ℕ} (j k : Fin q) :
    manuscriptMatrix notion q base j k =
      ((base + j.val).factorial : ℚ) / (2 * risingProduct (halfInteger k.val) (base + j.val + 1)) := by
  simpa [manuscriptMatrix, testBasis, leafProbability, h, halfInteger] using
    coefficientAverage_block 2 k.val (base + j.val) (by decide)

private theorem mixed_matrix_entry {q base : ℕ} (j k : Fin q) :
    manuscriptMatrix .mixed q base j k = 1 / (2 * ((base + j.val : ℕ) : ℚ) + 1 + k.val) := by
  simp only [manuscriptMatrix, Matrix.of_apply, testBasis, leafProbability, ite_true, ← pow_mul,
    ← pow_add, coefficientAverage_one_sub_pow]
  push_cast
  ring

private theorem standard_matrix_injective (notion : PdimNotion) (h : notion ≠ .mixed) (q base : ℕ) :
    Function.Injective (manuscriptMatrix notion q base).mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  let x (k : Fin q) : ℚ := halfInteger k.val
  let P (i : Fin q) : ℚ[X] :=
    ∏ t ∈ Finset.range i.val, (X + C (((base + q - i.val : ℕ) : ℚ) + t))
  let E : Matrix (Fin q) (Fin q) ℚ := Matrix.of fun k i => (P i).eval (x k)
  let R (j : Fin q) : ℚ := 2 / ((base + j.val).factorial : ℚ)
  let C' (k : Fin q) : ℚ := risingProduct (x k) (base + q)
  have hmonic i : (P i).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _
  have hdeg (i : Fin q) : (P i).natDegree = i.val := by
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C, Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_id, mul_one]
  have hx : Function.Injective x := by
    intro i j hij
    apply Fin.ext
    have hval : (i.val : ℚ) = j.val := by
      dsimp [x, halfInteger] at hij
      linarith
    exact_mod_cast hval
  have hE : E.det ≠ 0 := by
    rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x P hdeg hmonic]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have hscale : Matrix.diagonal R * manuscriptMatrix notion q base * Matrix.diagonal C' =
      E.transpose.submatrix Fin.revPerm id := by
    ext j k
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, standard_matrix_entry _ h]
    have hlen : base + j.val + 1 + j.rev.val = base + q := by
      change base + j.val + 1 + (q - (j.val + 1)) = base + q
      omega
    have hfirst : base + q - j.rev.val = base + j.val + 1 := by omega
    have hprod : C' k =
        risingProduct (x k) (base + j.val + 1) * risingProduct (x k + (base + j.val + 1 : ℕ)) j.rev.val := by
      dsimp only [C']
      rw [← hlen, risingProduct_add]
    rw [hprod]
    have hpos : risingProduct (x k) (base + j.val + 1) ≠ 0 :=
      ne_of_gt (risingProduct_pos (halfInteger_pos k.val) (base + j.val + 1))
    have hf : ((base + j.val).factorial : ℚ) ≠ 0 := by positivity
    change R j * _ * _ = (P j.rev).eval (x k)
    have hPeval : (P j.rev).eval (x k) =
        risingProduct (x k + (base + j.val + 1 : ℕ)) j.rev.val := by
      simp only [P, hfirst, eval_prod, eval_add, eval_X, eval_C, risingProduct]
      apply Finset.prod_congr rfl
      intro i _
      ring
    rw [hPeval]
    unfold R
    change (2 / ((base + j.val).factorial : ℚ)) *
      (((base + j.val).factorial : ℚ) / (2 * risingProduct (x k) (base + j.val + 1))) *
      (risingProduct (x k) (base + j.val + 1) *
        risingProduct (x k + (base + j.val + 1 : ℕ)) j.rev.val) = _
    field_simp [hf, hpos]
  have hn : (E.transpose.submatrix Fin.revPerm id).det ≠ 0 := by
    rw [Matrix.det_permute, Matrix.det_transpose]
    exact mul_ne_zero (by simp) hE
  rw [← hscale, Matrix.det_mul, Matrix.det_mul] at hn
  exact fun he => hn (by simp [he])

private theorem mixed_matrix_injective (q base : ℕ) :
    Function.Injective (manuscriptMatrix .mixed q base).mulVec := by
  intro a b h
  let c (k : Fin q) : ℚ := a k - b k
  let x (j : Fin q) : ℚ := 2 * ((base + j.val : ℕ) : ℚ) + 1
  let P : ℚ[X] := ∑ k : Fin q, C (c k) *
    ∏ i ∈ Finset.univ.erase k, (X + C (i.val : ℚ))
  have hz (j : Fin q) : (0 : ℚ) < x j := by unfold x; positivity
  have heval (j : Fin q) : P.eval (x j) = 0 := by
    have hsum : ∑ k : Fin q, c k / (x j + k.val) = 0 := by
      have hj := congrFun h j
      simp only [Matrix.mulVec, dotProduct, mixed_matrix_entry, one_div_mul_eq_div] at hj
      rw [show (∑ k : Fin q, c k / (x j + k.val)) =
          (∑ k : Fin q, a k / (x j + k.val)) - ∑ k : Fin q, b k / (x j + k.val) by
        simp only [c, sub_div, Finset.sum_sub_distrib]]
      exact sub_eq_zero.mpr hj
    unfold P
    simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]
    calc
      _ = (∏ i : Fin q, (x j + i.val)) * ∑ k : Fin q, c k / (x j + k.val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        have hn : x j + k.val ≠ 0 := by have := hz j; positivity
        field_simp
      _ = 0 := by rw [hsum, mul_zero]
  have hP0 (hq : 0 < q) : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (f := x)
    · intro i j hij
      apply Fin.ext
      have hval : (i.val : ℚ) = j.val := by dsimp [x] at hij; push_cast at hij; linarith
      exact_mod_cast hval
    · exact heval
    · rw [Fintype.card_fin]
      apply lt_of_le_of_lt _ (show q - 1 < q by omega)
      unfold P
      apply natDegree_sum_le_of_forall_le
      intro k _
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, zero_add, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
      simp only [natDegree_X_add_C, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, Nat.cast_id, le_refl]
  funext k
  have hklt := k.isLt
  have hk := congrArg (Polynomial.eval (-(k.val : ℚ))) (hP0 (by omega))
  unfold P at hk
  simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X, eval_zero] at hk
  rw [Finset.sum_eq_single k] at hk
  · have hprod : (∏ i ∈ Finset.univ.erase k, (-(k.val : ℚ) + i.val)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi he
      have hval : (i.val : ℚ) = k.val := by linarith
      exact (Finset.ne_of_mem_erase hi) (Fin.ext (by exact_mod_cast hval))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_right hprod)
  · intro i _ hi
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ k⟩) (by simp), mul_zero]
  · simp

theorem manuscriptMatrix_injective (notion : PdimNotion) (q base : ℕ) :
    Function.Injective (manuscriptMatrix notion q base).mulVec := by
  by_cases h : notion = .mixed
  · subst notion
    exact mixed_matrix_injective q base
  · exact standard_matrix_injective notion h q base

private def standardDenominator (eta k : ℕ) : ℕ :=
  ((List.range (eta + 1)).map fun h => k + 1 + 2 * h).prod

def manuscriptEntry (notion : PdimNotion) (eta k : ℕ) : ℚ :=
  if notion = .mixed then 1 / ((2 * eta + k + 1 : ℕ) : ℚ)
  else ((eta.factorial * 2 ^ eta : ℕ) : ℚ) / (standardDenominator eta k : ℚ)

private theorem denominator_eq (eta k : ℕ) :
    (standardDenominator eta k : ℚ) = 2 ^ (eta + 1) * risingProduct (halfInteger k) (eta + 1) := by
  have hp (n : ℕ) : ((((List.range n).map fun h => k + 1 + 2 * h).prod : ℕ) : ℚ) =
      (2 : ℚ) ^ n * risingProduct (halfInteger k) n := by
    induction n with
    | zero => simp [risingProduct]
    | succ n ih =>
      rw [List.prod_range_succ, Nat.cast_mul, ih, pow_succ, risingProduct_succ]
      unfold halfInteger
      push_cast
      ring
  exact hp _

theorem manuscriptEntry_eq (notion : PdimNotion) (q base : ℕ) (j k : Fin q) :
    manuscriptEntry notion (base + j.val) k.val = manuscriptMatrix notion q base j k := by
  by_cases h : notion = .mixed
  · subst notion
    rw [mixed_matrix_entry]
    simp only [manuscriptEntry, ite_true]
    push_cast
    ring
  · rw [standard_matrix_entry _ h]
    simp only [manuscriptEntry, ite_eq_right h, denominator_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_succ]
    have hpos := ne_of_gt (risingProduct_pos (halfInteger_pos k.val) (base + j.val + 1))
    field_simp [hpos]

def manuscriptMatrixTable (notion : PdimNotion) (q base : ℕ) : RatTable :=
  ⟨q, q, (List.range q).map fun j => (List.range q).map fun k => manuscriptEntry notion (base + j) k⟩

theorem manuscriptMatrixTable_toMatrix (notion : PdimNotion) (q base : ℕ) :
    (manuscriptMatrixTable notion q base).toMatrix = manuscriptMatrix notion q base := by
  ext j k
  simpa [manuscriptMatrixTable, Cslib.RowTable.toMatrix, Cslib.RowTable.entry] using manuscriptEntry_eq notion q base j k

def solveManuscript (notion : PdimNotion) (q base : ℕ) (answers : List ℚ) : List ℚ :=
  (ratSolve ⟨manuscriptMatrixTable notion q base, answers⟩).solution.getD []

theorem solveManuscript_eq (notion : PdimNotion) (q base : ℕ) (answers : List ℚ)
    (x : Fin q → ℚ) (hx : (manuscriptMatrix notion q base).mulVec x = fun j => answers.getD j.val 0) :
    solveManuscript notion q base answers = List.ofFn x := by
  unfold solveManuscript
  rw [ratSolve_eq_some_of_injective _ _ x]
  · rfl
  · rw [manuscriptMatrixTable_toMatrix]
    exact manuscriptMatrix_injective notion q base
  · rwa [manuscriptMatrixTable_toMatrix]

@[fun_prop] private theorem polyTime_standardDenominator :
    ComputableInPolyTime (fun p : ℕ × ℕ => standardDenominator p.1 p.2)
      (encProd encUnary encUnary) encNat := by
  unfold standardDenominator
  exact ComputableInPolyTime.binary_prod.comp (by fun_prop)

@[fun_prop] private theorem polyTime_manuscriptEntry (notion : PdimNotion) :
    ComputableInPolyTime (fun p : ℕ × ℕ => manuscriptEntry notion p.1 p.2)
      (encProd encUnary encUnary) encRat := by
  cases notion <;> simp only [manuscriptEntry, reduceCtorEq, ite_true, ite_false] <;> fun_prop

@[fun_prop] private theorem polyTime_manuscriptMatrixTable (notion : PdimNotion) :
    ComputableInPolyTime (fun p : ℕ × ℕ => manuscriptMatrixTable notion p.1 p.2)
      (encProd encUnary encUnary) RatTable.enc := by
  unfold manuscriptMatrixTable
  fun_prop

@[fun_prop] theorem polyTime_solveManuscript (notion : PdimNotion) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℚ => solveManuscript notion p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList encRat)) (encList encRat) := by
  unfold solveManuscript
  fun_prop

end ProbMetricDimProof.Hardness.Unified
