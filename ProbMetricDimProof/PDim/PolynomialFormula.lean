import ProbMetricDimProof.PDim.ProfileComparison
import ProbMetricDimProof.PDim.ResolvingPolynomial
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Harmonic.Defs

/-!
# Recovering the closed-form value from the resolving polynomial

This is the finite coefficient-functional identity in Section 3.2 of the paper.
It does not require a graph or an upward-closed family.
-/

namespace ProbMetricDimProof

open Polynomial
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem resolvingCount_add_nonResolvingCount
    (A : Finset V → Prop) [DecidablePred A] (k : Nat) :
    resolvingCount V A k + nonResolvingCount V A k = Nat.choose (Fintype.card V) k := by
  simpa [resolvingCount, nonResolvingCount, nonResolvingSubsets] using
    Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V).powersetCard k) A

/-- The generating polynomial of the non-resolving sets. -/
noncomputable def nonResolvingPolynomial (V : Type*) [Fintype V] [DecidableEq V]
    (A : Finset V → Prop) [DecidablePred A] : Polynomial Int :=
  resolvingPolynomial V (fun S => ¬ A S)

theorem coeff_nonResolvingPolynomial
    (A : Finset V → Prop) [DecidablePred A] (k : Nat) :
    (nonResolvingPolynomial V A).coeff k = (nonResolvingCount V A k : Int) := by
  exact coeff_resolvingPolynomial (fun S => ¬ A S) k

theorem resolvingPolynomial_add_nonResolvingPolynomial
    (A : Finset V → Prop) [DecidablePred A] :
    resolvingPolynomial V A + nonResolvingPolynomial V A =
      ((1 : Polynomial Int) + X) ^ Fintype.card V := by
  ext k
  rw [Polynomial.coeff_add, coeff_resolvingPolynomial, coeff_nonResolvingPolynomial,
    Polynomial.coeff_one_add_X_pow, ← Nat.cast_add, resolvingCount_add_nonResolvingCount]

theorem nonResolvingPolynomial_eq_sub
    (A : Finset V → Prop) [DecidablePred A] :
    nonResolvingPolynomial V A =
      ((1 : Polynomial Int) + X) ^ Fintype.card V - resolvingPolynomial V A := by
  have h := resolvingPolynomial_add_nonResolvingPolynomial A
  exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using h)

/-- The paper's functional `C_n`, on integer-coefficient polynomials. -/
noncomputable def couponPolynomialFunctional (n : Nat) (P : Polynomial Int) : Rat :=
  couponSum n (fun k => (P.coeff k : Rat))

theorem couponPolynomialFunctional_add (n : Nat) (P Q : Polynomial Int) :
    couponPolynomialFunctional n (P + Q) =
      couponPolynomialFunctional n P + couponPolynomialFunctional n Q := by
  simp [couponPolynomialFunctional, couponSum, mul_add, add_div, Finset.sum_add_distrib]

theorem couponPolynomialFunctional_sub (n : Nat) (P Q : Polynomial Int) :
    couponPolynomialFunctional n (P - Q) =
      couponPolynomialFunctional n P - couponPolynomialFunctional n Q := by
  simp [couponPolynomialFunctional, couponSum, mul_sub, sub_div, Finset.sum_sub_distrib]

theorem pdimClosedForm_eq_nonResolvingPolynomial_functional
    (A : Finset V → Prop) [DecidablePred A] :
    pdimClosedForm V A =
      couponPolynomialFunctional (Fintype.card V) (nonResolvingPolynomial V A) := by
  simp [pdimClosedForm, couponPolynomialFunctional, couponSum, coeff_nonResolvingPolynomial]

/-- Cancellation of the coupon weight with the ambient binomial coefficient. -/
theorem coupon_choose_reduce {n j : Nat} (hn : 0 < n) (hj : j < n) :
    couponWeight n j / (Nat.choose n j : Rat) =
      (1 : Rat) / (Nat.choose (n - 1) j : Rat) := by
  unfold couponWeight
  have hden : ((n - j : Nat) : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.sub_pos_of_lt hj))
  have hcn : (Nat.choose n j : Rat) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero (Nat.le_of_lt hj))
  have hcn1 : (Nat.choose (n - 1) j : Rat) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero (by omega : j ≤ n - 1))
  have hidentNat : Nat.choose (n - 1) j * n = Nat.choose n j * (n - j) := by
    simpa [Nat.succ_eq_add_one, Nat.sub_add_cancel hn] using
      Nat.choose_mul_succ_eq (n - 1) j
  have hident : (Nat.choose (n - 1) j : Rat) * n =
      (Nat.choose n j : Rat) * (n - j : Nat) := by exact_mod_cast hidentNat
  field_simp [hden, hcn, hcn1]
  nlinarith [hident]

theorem couponSum_eq_sum_div_choose_pred {n : Nat} (hn : 0 < n) (a : Nat → Rat) :
    couponSum n a = ∑ k ∈ Finset.range n, a k / (Nat.choose (n - 1) k : Rat) := by
  apply Finset.sum_congr rfl
  intro k hk
  have h := coupon_choose_reduce hn (Finset.mem_range.mp hk)
  calc
    couponWeight n k * a k / (Nat.choose n k : Rat) =
        a k * (couponWeight n k / (Nat.choose n k : Rat)) := by ring
    _ = a k / (Nat.choose (n - 1) k : Rat) := by rw [h]; ring

theorem sum_couponWeight (n : Nat) :
    (∑ k ∈ Finset.range n, couponWeight n k) = (n : Rat) * harmonic n := by
  rw [← Finset.sum_range_reflect (fun k => couponWeight n k) n]
  unfold harmonic
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have heq : n - (n - 1 - k) = k + 1 := by
    have := Finset.mem_range.mp hk
    omega
  simp [couponWeight, heq, div_eq_mul_inv]

theorem couponPolynomialFunctional_one_add_X_pow (n : Nat) :
    couponPolynomialFunctional n (((1 : Polynomial Int) + X) ^ n) =
      (n : Rat) * harmonic n := by
  unfold couponPolynomialFunctional couponSum
  simp only [Polynomial.coeff_one_add_X_pow, Int.cast_natCast]
  calc
    (∑ k ∈ Finset.range n, couponWeight n k * (Nat.choose n k : Rat) /
        (Nat.choose n k : Rat)) = ∑ k ∈ Finset.range n, couponWeight n k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact mul_div_cancel_right₀ _ (ne_of_gt (choose_cast_pos (Finset.mem_range.mp hk)))
    _ = _ := sum_couponWeight n

/-- Equation (pdim-from-R): the recurrence value is determined by the resolving polynomial. -/
theorem pdimClosedForm_eq_harmonic_sub_functional
    (A : Finset V → Prop) [DecidablePred A] :
    pdimClosedForm V A = (Fintype.card V : Rat) * harmonic (Fintype.card V) -
      couponPolynomialFunctional (Fintype.card V) (resolvingPolynomial V A) := by
  rw [pdimClosedForm_eq_nonResolvingPolynomial_functional, nonResolvingPolynomial_eq_sub,
    couponPolynomialFunctional_sub, couponPolynomialFunctional_one_add_X_pow]

theorem pdimClosedForm_eq_harmonic_sub_coeff_sum
    (A : Finset V → Prop) [DecidablePred A] (hn : 0 < Fintype.card V) :
    pdimClosedForm V A = (Fintype.card V : Rat) * harmonic (Fintype.card V) -
      ∑ k ∈ Finset.range (Fintype.card V),
        (resolvingCount V A k : Rat) / (Nat.choose (Fintype.card V - 1) k : Rat) := by
  rw [pdimClosedForm_eq_harmonic_sub_functional]
  unfold couponPolynomialFunctional
  rw [couponSum_eq_sum_div_choose_pred hn]
  simp [coeff_resolvingPolynomial]

end ProbMetricDimProof
