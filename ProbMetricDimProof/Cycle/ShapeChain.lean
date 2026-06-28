import ProbMetricDimProof.PDim.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Algebra for the reduced cycle shape chains

This file proves the rational identities used after the mixed cycle process has
been reduced to the small "shape" Markov chains.  It deliberately avoids the
graph-theoretic classification of mixed resolving sets; that classification is
handled in `Cycle.MixedResolving`.
-/

namespace ProbMetricDimProof
namespace Cycle

/-- Closed form for the odd-cycle span state `E_r`, written with rational
variables.  In the paper this is
`E_r = ((2k + 2 - r)/(k + 1)) * ((2k + 1)/k)`. -/
def oddSpanExpectation (K R : Rat) : Rat :=
  ((2 * K + 2 - R) / (K + 1)) * ((2 * K + 1) / K)

theorem oddSpanExpectation_step (K R : Rat)
    (hK : K ≠ 0) (hK1 : K + 1 ≠ 0) :
    (2 * K + 1 - R) * oddSpanExpectation K R =
      (2 * K - R + 2) * oddSpanExpectation K (R + 1) := by
  unfold oddSpanExpectation
  field_simp [hK, hK1]
  ring

theorem oddSpanExpectation_start_closed (K : Rat)
    (hK : K ≠ 0) (hK1 : K + 1 ≠ 0) :
    1 + oddSpanExpectation K 1 = 5 + 1 / (K * (K + 1)) := by
  unfold oddSpanExpectation
  field_simp [hK, hK1]
  ring

theorem oddSpanExpectation_start_closed_nat {k : Nat} (hk : 1 ≤ k) :
    1 + oddSpanExpectation (k : Rat) 1 =
      5 + 1 / ((k : Rat) * (((k + 1 : Nat) : Rat))) := by
  have hK : (k : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hk))
  have hK1 : (k : Rat) + 1 ≠ 0 := by
    simpa [Nat.cast_add] using (show (((k + 1 : Nat) : Rat) ≠ 0) by
      exact_mod_cast (Nat.succ_ne_zero k))
  simpa [Nat.cast_add, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    oddSpanExpectation_start_closed (k : Rat) hK hK1

/-- Closed form for the even-cycle span state `E_r`, written with rational
variables.  In the paper this is `E_r = 2(2k-r+1)/(k+1)`. -/
def evenSpanExpectation (K R : Rat) : Rat :=
  2 * (2 * K - R + 1) / (K + 1)

theorem evenSpanExpectation_step (K R : Rat) (hK1 : K + 1 ≠ 0) :
    (2 * K - R) * evenSpanExpectation K R =
      (2 * K - R + 1) * evenSpanExpectation K (R + 1) := by
  unfold evenSpanExpectation
  field_simp [hK1]
  ring

/-- Closed form for the even opposite-pair state. -/
def evenOppositeExpectation (K : Rat) : Rat :=
  K / (K - 1)

theorem evenOppositeExpectation_equation (K : Rat)
    (hK : K ≠ 0) (hK1 : K - 1 ≠ 0) :
    1 + (1 / K) * evenOppositeExpectation K = evenOppositeExpectation K := by
  unfold evenOppositeExpectation
  field_simp [hK, hK1]
  ring_nf

/-- The singleton-state value obtained after substituting the even span-state
sum and the opposite-pair value. -/
def evenSingletonExpectation (K : Rat) : Rat :=
  4 * K / (K + 1) + K / ((K - 1) * (2 * K - 1))

theorem even_four_part (K : Rat) (hK1 : K + 1 ≠ 0) :
    1 + 4 * K / (K + 1) = 5 - 4 / (K + 1) := by
  field_simp [hK1]
  ring_nf

theorem even_partial_fraction_canonical (K : Rat)
    (hK1 : K - 1 ≠ 0) (h2K1 : -1 + K * 2 ≠ 0) :
    K / ((K - 1) * (-1 + K * 2)) =
      1 / (K - 1) - 1 / (-1 + K * 2) := by
  have hprod : (K - 1) * (-1 + K * 2) ≠ 0 := mul_ne_zero hK1 h2K1
  field_simp [hK1, h2K1, hprod]
  ring_nf

theorem even_partial_fraction (K : Rat)
    (hK1 : K - 1 ≠ 0) (h2K1 : 2 * K - 1 ≠ 0) :
    K / ((K - 1) * (2 * K - 1)) =
      1 / (K - 1) - 1 / (2 * K - 1) := by
  have h2K1' : -1 + K * 2 ≠ 0 := by
    simpa [mul_comm, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h2K1
  simpa [mul_comm, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
    even_partial_fraction_canonical K hK1 h2K1'

theorem evenSingletonExpectation_closed (K : Rat)
    (hKm1 : K - 1 ≠ 0) (hKp1 : K + 1 ≠ 0) (h2Km1 : 2 * K - 1 ≠ 0) :
    1 + evenSingletonExpectation K =
      5 + 1 / (K - 1) - 1 / (2 * K - 1) - 4 / (K + 1) := by
  unfold evenSingletonExpectation
  rw [even_partial_fraction K hKm1 h2Km1]
  have hf := even_four_part K hKp1
  ring_nf at hf ⊢
  rw [hf]

theorem evenSingletonExpectation_closed_nat {k : Nat} (hk : 2 ≤ k) :
    1 + evenSingletonExpectation (k : Rat) =
      5 + 1 / (((k - 1 : Nat) : Rat)) -
        1 / (((2 * k - 1 : Nat) : Rat)) -
        4 / (((k + 1 : Nat) : Rat)) := by
  have hkgt1 : 1 < k := Nat.lt_of_lt_of_le (by decide : 1 < 2) hk
  have hk1 : 1 ≤ k := Nat.le_of_lt hkgt1
  have hKm1 : (k : Rat) - 1 ≠ 0 := by
    have hnat : k - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hkgt1)
    simpa [Nat.cast_sub hk1] using (show (((k - 1 : Nat) : Rat) ≠ 0) by
      exact_mod_cast hnat)
  have hKp1 : (k : Rat) + 1 ≠ 0 := by
    simpa [Nat.cast_add] using (show (((k + 1 : Nat) : Rat) ≠ 0) by
      exact_mod_cast (Nat.succ_ne_zero k))
  have h2gt1 : 1 < 2 * k := by
    calc
      1 < 2 * 1 := by decide
      _ ≤ 2 * k := Nat.mul_le_mul_left 2 hk1
  have h2Km1 : 2 * (k : Rat) - 1 ≠ 0 := by
    have hnat : 2 * k - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt h2gt1)
    simpa [Nat.cast_sub (Nat.le_of_lt h2gt1), Nat.cast_mul] using
      (show (((2 * k - 1 : Nat) : Rat) ≠ 0) by exact_mod_cast hnat)
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_sub (Nat.le_of_lt h2gt1)] using
    evenSingletonExpectation_closed (k : Rat) hKm1 hKp1 h2Km1

end Cycle
end ProbMetricDimProof
