import ProbMetricDimProof.PDim.PolynomialFormula
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The non-resolving polynomial as a real integral

The beta-prime monomial integral is proved by an elementary primitive
recurrence. Nonnegativity and the fundamental theorem on a half-line establish
integrability at the same time, without assuming an integral evaluation.
-/
namespace ProbMetricDimProof
open scoped BigOperators Topology
open Set Filter MeasureTheory Polynomial

noncomputable def polynomialKernel (n k : Nat) (z : Real) : Real :=
  z^k / (1+z)^(n+1)

private noncomputable def powerRatio (n k : Nat) (z : Real) : Real :=
  z^k / (1+z)^n

private theorem powerRatio_deriv {n : Nat} (hn : 0 < n) (k : Nat) {z : Real} (hz : 0 ≤ z) :
    HasDerivAt (powerRatio n k)
      ((k : Real) * powerRatio n (k-1) z - (n : Real) * polynomialKernel n k z) z := by
  have hb : 1+z ≠ 0 := by linarith
  have hd := ((hasDerivAt_id z).pow k).div
    (((hasDerivAt_const z (1 : Real)).add (hasDerivAt_id z)).pow n) (pow_ne_zero n hb)
  apply hd.congr_deriv
  dsimp [powerRatio, polynomialKernel]
  have hn' : n-1+1 = n := by omega
  rw [show (1+z)^n = (1+z)^(n-1)*(1+z) by rw [← pow_succ, hn']]
  simp only [pow_succ, zero_add, mul_one]
  field_simp
  simp only [show (1+z)^n = (1+z)^(n-1)*(1+z) by rw [← pow_succ, hn']]
  ring

private theorem powerRatio_tendsto_zero {n k : Nat} (hk : k < n) :
    Tendsto (powerRatio n k) atTop (𝓝 0) := by
  have hu : Tendsto (fun z : Real => 1/(1+z)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_id)
  apply squeeze_zero' (f := powerRatio n k) (g := fun z : Real => 1/(1+z))
    ?_ ?_ hu
  · filter_upwards [eventually_ge_atTop (0 : Real)] with z hz
    dsimp [powerRatio]
    positivity
  · filter_upwards [eventually_ge_atTop (0 : Real)] with z hz
    dsimp [powerRatio]
    have hb : 0 < 1+z := by linarith
    apply (div_le_div_iff₀ (pow_pos hb n) hb).mpr
    simp only [one_mul]
    calc
      z^k * (1+z) ≤ (1+z)^k * (1+z) := by
        gcongr
        linarith
      _ = (1+z)^(k+1) := (pow_succ _ _).symm
      _ ≤ (1+z)^n := pow_le_pow_right₀ (by linarith) hk

private theorem kernel_primitive (n k : Nat) (hk : k < n) :
    ∃ F : Real → Real,
      (∀ z ∈ Ici 0, HasDerivAt F (polynomialKernel n k z) z) ∧
      Tendsto F atTop (𝓝 0) ∧ F 0 = -1 / ((n : Real) * (Nat.choose (n-1) k : Real)) := by
  induction k generalizing n with
  | zero =>
    have hn : (n : Real) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    refine ⟨fun z => -powerRatio n 0 z / n, ?_, ?_, ?_⟩
    · intro z hz
      have hd := ((powerRatio_deriv (by omega : 0 < n) 0 hz).neg).div_const (n : Real)
      apply hd.congr_deriv
      simp only [Nat.cast_zero, zero_mul, zero_sub, neg_neg]
      field_simp
    · convert ((powerRatio_tendsto_zero (show 0 < n from hk)).neg).div_const (n : Real) using 1
      simp
    · simp [powerRatio]
  | succ k ih =>
    have hn : (n : Real) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    obtain ⟨F,hF,hlim,hF0⟩ := ih (n-1) (by omega)
    refine ⟨fun z => ((k+1 : Nat) * F z - powerRatio n (k+1) z) / n, ?_, ?_, ?_⟩
    · intro z hz
      have hd := (((hF z hz).const_mul ((k+1 : Nat) : Real)).sub
        (powerRatio_deriv (by omega : 0 < n) (k+1) hz)).div_const (n : Real)
      apply hd.congr_deriv
      dsimp [polynomialKernel, powerRatio]
      simp only [show n-1+1 = n by omega]
      field_simp
      ring
    · have hg := powerRatio_tendsto_zero (show k+1 < n from hk)
      convert ((hlim.const_mul ((k+1 : Nat) : Real)).sub hg).div_const (n : Real) using 1
      simp
    · simp only [powerRatio, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero]
      rw [hF0]
      have hchoose : (n-1) * Nat.choose (n-2) k = Nat.choose (n-1) (k+1) * (k+1) := by
        simpa [show n-2+1 = n-1 by omega] using Nat.add_one_mul_choose_eq (n-2) k
      have hchooseR : ((n-1 : Nat) : Real) * (Nat.choose (n-2) k : Real) =
          (Nat.choose (n-1) (k+1) : Real) * ((k+1 : Nat) : Real) := by exact_mod_cast hchoose
      have hm : (((n-1 : Nat) : Real)) ≠ 0 := by exact_mod_cast (by omega : n-1 ≠ 0)
      have hc : (Nat.choose (n-2) k : Real) ≠ 0 := by
        exact_mod_cast Nat.choose_ne_zero (by omega : k ≤ n-2)
      have hc' : (Nat.choose (n-1) (k+1) : Real) ≠ 0 := by
        exact_mod_cast Nat.choose_ne_zero (by omega : k+1 ≤ n-1)
      have he : n-1-1 = n-2 := by omega
      rw [he]
      field_simp
      nlinarith [hchooseR]

/-- Integrability of the beta-prime monomials below the full-set level. -/
theorem integrableOn_polynomialKernel {n k : Nat} (hk : k < n) :
    IntegrableOn (polynomialKernel n k) (Ioi 0) := by
  obtain ⟨F,hF,hlim,_⟩ := kernel_primitive n k hk
  apply integrableOn_Ioi_deriv_of_nonneg' hF ?_ hlim
  intro z hz
  have hz' : 0 < z := hz
  dsimp [polynomialKernel]
  positivity

/-- The monomial beta-prime integral, evaluated in elementary binomial form. -/
theorem integral_polynomialKernel {n k : Nat} (hk : k < n) :
    (∫ z in Ioi (0 : Real), polynomialKernel n k z) =
      1 / ((n : Real) * (Nat.choose (n-1) k : Real)) := by
  obtain ⟨F,hF,hlim,hF0⟩ := kernel_primitive n k hk
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hF ?_ hlim, hF0]
  · ring
  · intro z hz
    have hz' : 0 < z := hz
    dsimp [polynomialKernel]
    positivity


private theorem polynomial_eq_range_sum (n : Nat) (P : Polynomial Int)
    (hcoeff : ∀ k, n ≤ k → P.coeff k = 0) :
    P = ∑ k ∈ Finset.range n, C (P.coeff k) * X^k := by
  by_cases hP : P = 0
  · simp [hP]
  · apply P.as_sum_range_C_mul_X_pow'
    by_contra hdeg
    have hc := hcoeff P.natDegree (by omega)
    rw [coeff_natDegree] at hc
    exact (leadingCoeff_ne_zero.mpr hP) hc

private theorem polynomial_div_eq_sum_kernel (n : Nat) (P : Polynomial Int)
    (hcoeff : ∀ k, n ≤ k → P.coeff k = 0) :
    (fun z : Real => P.eval₂ (Int.castRingHom Real) z / (1+z)^(n+1)) =
      fun z => ∑ k ∈ Finset.range n, (P.coeff k : Real) * polynomialKernel n k z := by
  funext z
  have heval : P.eval₂ (Int.castRingHom Real) z =
      ∑ k ∈ Finset.range n, (P.coeff k : Real) * z^k := by
    conv_lhs => rw [polynomial_eq_range_sum n P hcoeff]
    simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
    rfl
  rw [heval, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  dsimp [polynomialKernel]
  ring

/-- A polynomial of degree below `n` gives an integrable rational integrand
with denominator `(1+z)^(n+1)` on the positive half-line. -/
theorem integrableOn_polynomial_div_pow (n : Nat) (P : Polynomial Int)
    (hcoeff : ∀ k, n ≤ k → P.coeff k = 0) :
    IntegrableOn (fun z : Real => P.eval₂ (Int.castRingHom Real) z / (1+z)^(n+1)) (Ioi 0) := by
  rw [polynomial_div_eq_sum_kernel n P hcoeff]
  apply integrable_finsetSum
  intro k hk
  exact (integrableOn_polynomialKernel (Finset.mem_range.mp hk)).const_mul (P.coeff k : Real)

/-- The paper's coefficient functional is the stated half-line integral
whenever the polynomial has no terms of degree `n` or higher. -/
theorem couponPolynomialFunctional_eq_integral {n : Nat} (hn : 0 < n) (P : Polynomial Int)
    (hcoeff : ∀ k, n ≤ k → P.coeff k = 0) :
    (couponPolynomialFunctional n P : Real) =
      (n : Real) * ∫ z in Ioi (0 : Real),
        P.eval₂ (Int.castRingHom Real) z / (1+z)^(n+1) := by
  rw [polynomial_div_eq_sum_kernel n P hcoeff]
  have hint : ∀ k ∈ Finset.range n,
      IntegrableOn (fun z => (P.coeff k : Real) * polynomialKernel n k z) (Ioi 0) := by
    intro k hk
    exact (integrableOn_polynomialKernel (Finset.mem_range.mp hk)).const_mul _
  rw [integral_finsetSum _ hint, Finset.mul_sum]
  unfold couponPolynomialFunctional
  rw [couponSum_eq_sum_div_choose_pred hn]
  simp only [Rat.cast_sum, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_const_mul, integral_polynomialKernel (Finset.mem_range.mp hk)]
  have hn' : (n : Real) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp

/-- Adding `m` unrestricted variables multiplies the coefficient functional
by the ratio of the two sampling denominators. The coefficient hypotheses
express exactly the convergence conditions for the two polynomial integrals. -/
theorem couponPolynomialFunctional_mul_one_add_X_pow
    {n m : Nat} (hn : 0 < n) (P : Polynomial Int)
    (hP : ∀ k, n ≤ k → P.coeff k = 0)
    (hQ : ∀ k, n+m ≤ k → (((1 : Polynomial Int)+X)^m * P).coeff k = 0) :
    couponPolynomialFunctional (n+m) (((1 : Polynomial Int)+X)^m * P) =
      ((n+m : Nat) : Rat) / (n : Rat) * couponPolynomialFunctional n P := by
  apply (Rat.cast_injective (α := Real))
  push_cast
  rw [couponPolynomialFunctional_eq_integral (by omega) _ hQ,
    couponPolynomialFunctional_eq_integral hn P hP]
  have hint : (∫ z in Ioi (0 : Real),
      (((1 : Polynomial Int)+X)^m * P).eval₂ (Int.castRingHom Real) z /
        (1+z)^(n+m+1)) =
      ∫ z in Ioi (0 : Real), P.eval₂ (Int.castRingHom Real) z / (1+z)^(n+1) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    have hb : 1+z ≠ 0 := by have hz' : 0 < z := hz; linarith
    simp only [eval₂_mul, eval₂_pow, eval₂_add, eval₂_one, eval₂_X]
    rw [show n+m+1 = m+(n+1) by omega, pow_add]
    field_simp
  rw [hint]
  have hn' : (n : Real) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp
  push_cast
  ring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Full-set absorption removes every term of degree at least the number of
vertices from the non-resolving polynomial. -/
theorem coeff_nonResolvingPolynomial_eq_zero_of_card_le
    (A : Finset V → Prop) [DecidablePred A] (hfull : A Finset.univ)
    {k : Nat} (hk : Fintype.card V ≤ k) : (nonResolvingPolynomial V A).coeff k = 0 := by
  rw [coeff_nonResolvingPolynomial]
  have hz : nonResolvingCount V A k = 0 := by
    unfold nonResolvingCount nonResolvingSubsets
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨hS, hnS⟩ := Finset.mem_filter.mp hS
    have hcard := (Finset.mem_powersetCard.mp hS).2
    have hle := Finset.card_le_univ S
    have hSU : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
    rw [hSU] at hnS
    exact hnS hfull
  simp [hz]

/-- The integral representation in Section 3.2 of the manuscript, for any
finite resolving family whose full set is resolving. -/
theorem pdimClosedForm_eq_polynomial_integral
    (A : Finset V → Prop) [DecidablePred A] (hfull : A Finset.univ) :
    (pdimClosedForm V A : Real) =
      (Fintype.card V : Real) * ∫ z in Ioi (0 : Real),
        (nonResolvingPolynomial V A).eval₂ (Int.castRingHom Real) z /
          (1+z)^(Fintype.card V+1) := by
  by_cases hn : Fintype.card V = 0
  · simp [pdimClosedForm, hn]
  · rw [pdimClosedForm_eq_nonResolvingPolynomial_functional]
    exact couponPolynomialFunctional_eq_integral (Nat.pos_of_ne_zero hn) _
      (fun k hk => coeff_nonResolvingPolynomial_eq_zero_of_card_le A hfull hk)

/-- The rational integrand in the probabilistic-dimension representation is
integrable; the displayed integral is therefore a convergent real integral. -/
theorem integrableOn_nonResolvingPolynomial
    (A : Finset V → Prop) [DecidablePred A] (hfull : A Finset.univ) :
    IntegrableOn (fun z : Real =>
      (nonResolvingPolynomial V A).eval₂ (Int.castRingHom Real) z /
        (1+z)^(Fintype.card V+1)) (Ioi 0) :=
  integrableOn_polynomial_div_pow _ _
    (fun _ hk => coeff_nonResolvingPolynomial_eq_zero_of_card_le A hfull hk)

end ProbMetricDimProof
