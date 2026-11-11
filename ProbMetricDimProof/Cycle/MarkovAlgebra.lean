import ProbMetricDimProof.Cycle.ShapeChain
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# First-step equations for the mixed-cycle span chains

These proofs solve the reduced Markov-chain equations directly. They do not
use resolving-profile counts or the profile formula for the expectation.
-/

namespace ProbMetricDimProof.Cycle

open scoped BigOperators

private theorem sum_Icc_split_first {a b : Nat} (hab : a ≤ b)
    (f : Nat → Rat) :
    (∑ s ∈ Finset.Icc a b, f s) = f a + ∑ s ∈ Finset.Icc (a + 1) b, f s := by
  have hset : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp)]

/-- The full first-step recurrence for an odd-cycle span class. -/
theorem oddSpanExpectation_recurrence {k r : Nat}
    (hk : 1 ≤ k) (_hr : 1 ≤ r) (hrk : r ≤ k + 1) :
    (2 * (k : Rat) + 1 - (r : Rat)) * oddSpanExpectation k r =
      2 * (k : Rat) + 1 +
        2 * ∑ s ∈ Finset.Icc (r + 1) (k + 1), oddSpanExpectation k s := by
  have hK : (k : Rat) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hK1 : (k : Rat) + 1 ≠ 0 := by positivity
  refine Nat.decreasingInduction' (m := r) (n := k + 1) ?_ hrk ?_
  · intro j hj _hjlo ih
    rw [sum_Icc_split_first (by omega : j + 1 ≤ k + 1)]
    have hs := oddSpanExpectation_step (k : Rat) (j : Rat) hK hK1
    have hs' : (2 * (k : Rat) + 1 - (j : Rat)) * oddSpanExpectation k j =
        (2 * (k : Rat) - (j : Rat) + 2) * oddSpanExpectation k (j + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hs
    norm_num only [Nat.cast_add, Nat.cast_one] at ih ⊢
    nlinarith [hs']
  · simp only [Finset.Icc_eq_empty_of_lt (by omega : k + 1 < k + 1 + 1),
      Finset.sum_empty, mul_zero, add_zero]
    unfold oddSpanExpectation
    push_cast
    field_simp
    ring

/-- The full first-step recurrence for a regular even-cycle span class. -/
theorem evenSpanExpectation_recurrence {k r : Nat}
    (_hk : 2 ≤ k) (_hr : 2 ≤ r) (hrk : r ≤ k) :
    (2 * (k : Rat) - (r : Rat)) * evenSpanExpectation k r =
      2 * (k : Rat) +
        2 * ∑ s ∈ Finset.Icc (r + 1) k, evenSpanExpectation k s := by
  have hK1 : (k : Rat) + 1 ≠ 0 := by positivity
  refine Nat.decreasingInduction' (m := r) (n := k) ?_ hrk ?_
  · intro j hj _hjlo ih
    rw [sum_Icc_split_first (by omega : j + 1 ≤ k)]
    have hs := evenSpanExpectation_step (k : Rat) (j : Rat) hK1
    have hs' : (2 * (k : Rat) - (j : Rat)) * evenSpanExpectation k j =
        (2 * (k : Rat) - (j : Rat) + 1) * evenSpanExpectation k (j + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hs
    norm_num only [Nat.cast_add, Nat.cast_one] at ih ⊢
    nlinarith [hs']
  · simp only [Finset.Icc_eq_empty_of_lt (by omega : k < k + 1),
      Finset.sum_empty, mul_zero, add_zero]
    unfold evenSpanExpectation
    field_simp
    ring

/-- The first-step recurrence at an even-cycle antipodal pair. -/
theorem evenOppositeExpectation_recurrence {k : Nat} (hk : 2 ≤ k) :
    (2 * (k : Rat) - 2) * evenOppositeExpectation k = 2 * (k : Rat) := by
  have hKm1 : (k : Rat) - 1 ≠ 0 := by
    have h : (1 : Rat) < (k : Rat) := by exact_mod_cast (by omega : 1 < k)
    linarith
  unfold evenOppositeExpectation
  field_simp

/-- The first-step recurrence at an even-cycle singleton. -/
theorem evenSingletonExpectation_recurrence {k : Nat} (hk : 2 ≤ k) :
    (2 * (k : Rat) - 1) * evenSingletonExpectation k =
      2 * (k : Rat) +
        2 * ∑ s ∈ Finset.Icc 2 k, evenSpanExpectation k s +
          evenOppositeExpectation k := by
  have htail := evenSpanExpectation_recurrence hk (by omega : 2 ≤ 2) hk
  rw [sum_Icc_split_first hk]
  have hKp1 : (k : Rat) + 1 ≠ 0 := by positivity
  have hKm1 : (k : Rat) - 1 ≠ 0 := by
    have h : (1 : Rat) < (k : Rat) := by exact_mod_cast (by omega : 1 < k)
    linarith
  have h2Km1 : 2 * (k : Rat) - 1 ≠ 0 := by
    have h : (2 : Rat) ≤ (k : Rat) := by exact_mod_cast hk
    linarith
  have hstart : (2 * (k : Rat) - 1) * evenSingletonExpectation k =
      2 * (k : Rat) * evenSpanExpectation k 2 + evenOppositeExpectation k := by
    unfold evenSingletonExpectation evenSpanExpectation evenOppositeExpectation
    field_simp
    ring
  push_cast at htail
  norm_num only [Nat.cast_ofNat] at htail ⊢
  nlinarith [hstart]

end ProbMetricDimProof.Cycle
