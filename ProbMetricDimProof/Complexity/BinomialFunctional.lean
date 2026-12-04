import ProbMetricDimProof.Complexity.RequiredBlock
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.LinearCombination

/-! The rational coefficient functional used for the single-choice recovery. -/

namespace ProbMetricDimProof.Hardness.Unified

open Polynomial
open scoped BigOperators

private noncomputable def coefficientAverageCoeffs : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.lsum ℚ (fun k : ℕ => (1 / ((k : ℚ) + 1)) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))

private def polynomialCoefficients : ℚ[X] →ₗ[ℚ] (ℕ →₀ ℚ) where
  toFun p := p.coeff
  map_add' := by intro p q; ext k; simp
  map_smul' := by intro a p; ext k; simp

noncomputable def coefficientAverage : ℚ[X] →ₗ[ℚ] ℚ :=
  coefficientAverageCoeffs.comp polynomialCoefficients

@[simp] theorem coefficientAverage_X_pow (k : ℕ) :
    coefficientAverage ((X : ℚ[X]) ^ k) = 1 / ((k : ℚ) + 1) := by
  rw [X_pow_eq_monomial]
  change coefficientAverageCoeffs ((monomial k (1 : ℚ)).coeff) = _
  rw [Polynomial.coeff_monomial]
  unfold coefficientAverageCoeffs
  rw [Finsupp.lsum_single]
  simp

def risingProduct (x : ℚ) (t : ℕ) : ℚ := ∏ h ∈ Finset.range t, (x + h)

theorem risingProduct_pos {x : ℚ} (hx : 0 < x) (t : ℕ) : 0 < risingProduct x t := by
  apply Finset.prod_pos
  intro h _
  positivity

theorem risingProduct_succ (x : ℚ) (t : ℕ) :
    risingProduct x (t + 1) = risingProduct x t * (x + t) := by
  simp [risingProduct, Finset.prod_range_succ]

theorem risingProduct_shift (x : ℚ) (t : ℕ) :
    risingProduct x (t + 1) = x * risingProduct (x + 1) t := by
  rw [risingProduct, Finset.prod_range_succ']
  simp only [Nat.cast_zero, add_zero]
  rw [risingProduct, mul_comm x]
  congr 1
  apply Finset.prod_congr rfl
  intro h _
  push_cast
  ring

private theorem binomial_recurrence (x : ℚ) (hx : 0 < x) (t : ℕ) :
    (t.factorial : ℚ) / risingProduct x (t + 1) -
      (t.factorial : ℚ) / risingProduct (x + 1) (t + 1) =
      ((t + 1).factorial : ℚ) / risingProduct x (t + 2) := by
  rw [risingProduct_shift x t, risingProduct_succ (x + 1) t,
    risingProduct_succ x (t + 1), risingProduct_shift x t, Nat.factorial_succ]
  have hz := ne_of_gt (risingProduct_pos (show 0 < x + 1 by positivity) t)
  have hxt : 0 < x + (t : ℚ) + 1 := by positivity
  have hxt' : 0 < x + 1 + (t : ℚ) := by positivity
  push_cast
  field_simp [ne_of_gt hx, hz, ne_of_gt hxt, ne_of_gt hxt', add_assoc]
  ring

/-- The alternating binomial sum via the recurrence from adjoining a factor of one minus X to a power. -/
theorem coefficientAverage_block (d k t : ℕ) (hd : 0 < d) :
    coefficientAverage ((X : ℚ[X]) ^ k * (1 - X ^ d) ^ t) =
      (t.factorial : ℚ) / ((d : ℚ) * risingProduct (((k : ℚ) + 1) / d) (t + 1)) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdp : (0 : ℚ) < d := by exact_mod_cast hd
  induction t generalizing k with
  | zero =>
    simp [risingProduct]
    field_simp
  | succ t ih =>
    have he :
        (X : ℚ[X]) ^ k * (1 - X ^ d) ^ (t + 1) =
          X ^ k * (1 - X ^ d) ^ t - X ^ (k + d) * (1 - X ^ d) ^ t := by
      rw [pow_succ, pow_add]
      ring
    rw [he, map_sub, ih, ih, show (((k + d : ℕ) : ℚ) + 1) / d =
      ((k : ℚ) + 1) / d + 1 by push_cast; field_simp; ring]
    simp only [mul_comm (d : ℚ), div_mul_eq_div_div]
    rw [← sub_div, binomial_recurrence _ (div_pos (by positivity) hdp)]

theorem coefficientAverage_bernstein (n k : ℕ) (hk : k < n) :
    coefficientAverage ((1 - (X : ℚ[X])) ^ k * X ^ (n - k - 1)) =
      1 / ((n : ℚ) * (n - 1).choose k) := by
  have he := coefficientAverage_block 1 (n - k - 1) k (by decide)
  simp only [pow_one, Nat.cast_one, div_one, one_mul] at he
  rw [mul_comm, he]
  have hnk : ((n - k - 1 : ℕ) : ℚ) + 1 = ((n - k : ℕ) : ℚ) := by
    exact_mod_cast (show n - k - 1 + 1 = n - k by omega)
  rw [hnk]
  have hfac : ((n - k - 1).factorial : ℚ) * risingProduct ((n - k : ℕ) : ℚ) (k + 1) =
      (n.factorial : ℚ) := by
    rw [risingProduct, ← hnk]
    have h := Nat.factorial_mul_ascFactorial (n - k - 1) (k + 1)
    rw [show n - k - 1 + (k + 1) = n by omega, Nat.ascFactorial_eq_prod_range] at h
    exact_mod_cast h
  have hc := Nat.choose_mul_factorial_mul_factorial (show k ≤ n - 1 by omega)
  have hcn : (n - 1).choose k * k.factorial * (n - k - 1).factorial * n = n.factorial := by
    rw [show n - k - 1 = n - 1 - k by omega, hc, Nat.mul_comm]
    simpa only [show n - 1 + 1 = n by omega] using (Nat.factorial_succ (n - 1)).symm
  have hcp : ((n - 1).choose k : ℚ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (show k ≤ n - 1 by omega)
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hp := ne_of_gt (risingProduct_pos (show (0 : ℚ) < (n - k : ℕ) by
    exact_mod_cast (show 0 < n - k by omega)) (k + 1))
  have hs : ((n - k - 1).factorial : ℚ) ≠ 0 := by positivity
  apply (div_eq_div_iff hp (mul_ne_zero hn hcp)).mpr
  apply mul_left_cancel₀ hs
  have hcn' : ((n - 1).choose k : ℚ) * (k.factorial : ℚ) *
      ((n - k - 1).factorial : ℚ) * (n : ℚ) = (n.factorial : ℚ) := by exact_mod_cast hcn
  linear_combination hcn' - hfac

@[simp] theorem coefficientAverage_one_sub_pow (t : ℕ) :
    coefficientAverage ((1 - (X : ℚ[X])) ^ t) = 1 / ((t : ℚ) + 1) := by
  have h := coefficientAverage_bernstein (t + 1) t (by omega)
  simpa using h

end ProbMetricDimProof.Hardness.Unified
