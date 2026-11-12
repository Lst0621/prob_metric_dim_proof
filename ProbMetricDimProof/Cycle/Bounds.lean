import ProbMetricDimProof.Cycle.GraphModel

/-!
# A uniform upper bound for mixed cycles

The consequence of Theorem 4.7 used in Example 6.6: the mixed expected
resolution time of every cycle of order at least three is at most `11 / 2`.
-/

namespace ProbMetricDimProof.Cycle

attribute [local instance] Classical.propDecidable

theorem mixedPDim_odd_cycle_le_eleven_halves {k : Nat} (hk : 1 ≤ k) :
    mixedPDim (2 * k + 1) (odd_len_pos k) ≤ (11 : Rat) / 2 := by
  rw [mixedPDim_odd_cycle hk]
  simp only [Nat.cast_add, Nat.cast_one]
  have hkq : (1 : Rat) ≤ k := by exact_mod_cast hk
  have hden : (2 : Rat) ≤ (k : Rat) * (k + 1) := by nlinarith
  have hinv := one_div_le_one_div_of_le (by norm_num : (0 : Rat) < 2) hden
  linarith

theorem mixedPDim_even_cycle_lt_five {k : Nat} (hk : 2 ≤ k) :
    mixedPDim (2 * k) (even_len_pos hk) < 5 := by
  rw [mixedPDim_even_cycle hk]
  simp only [Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  have hkq : (2 : Rat) ≤ k := by exact_mod_cast hk
  have hfrac : (1 : Rat) / ((k : Rat) - 1) ≤ 4 / ((k : Rat) + 1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have hpos : (0 : Rat) < 1 / (2 * (k : Rat) - 1) :=
    div_pos (by norm_num) (by linarith)
  linarith

/-- The uniform bound in Example 6.6, for all cycle orders at least three. -/
theorem mixedPDim_cycle_le_eleven_halves {n : Nat} (hn : 3 ≤ n) :
    mixedPDim n (by omega) ≤ (11 : Rat) / 2 := by
  let k := n / 2
  have hdiv : n = 2 * k + n % 2 := by
    simpa [k, Nat.mul_comm] using (Nat.div_add_mod n 2).symm
  by_cases heven : n % 2 = 0
  · have hk : 2 ≤ k := by omega
    have hnEq : n = 2 * k := by omega
    have hbound := (mixedPDim_even_cycle_lt_five hk).le.trans
      (by norm_num : (5 : Rat) ≤ 11 / 2)
    simpa only [hnEq] using hbound
  · have hk : 1 ≤ k := by omega
    have hnEq : n = 2 * k + 1 := by omega
    simpa only [hnEq] using mixedPDim_odd_cycle_le_eleven_halves hk

/-- The same bound for Mathlib's actual cycle graph. -/
theorem mixedPDim_cycleGraph_le_eleven_halves {n : Nat} (hn : 3 ≤ n) :
    Graph.mixedPDim (SimpleGraph.cycleGraph n) ≤ (11 : Rat) / 2 := by
  rw [mixedPDim_cycleGraph_eq_coordinate hn]
  exact mixedPDim_cycle_le_eleven_halves hn

/-- The bound for the expected hitting time on the infinite i.i.d. draw space. -/
theorem expected_cycleGraph_mixed_le_eleven_halves {n : Nat} [Nonempty (Fin n)]
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (hn : 3 ≤ n) :
    (∫ ω, (unboundedHittingTime
      (Graph.MixedResolving (SimpleGraph.cycleGraph n)) ∅ ω).toReal
      ∂iidDrawMeasure (Fin n)) ≤ (11 : Real) / 2 := by
  rw [expected_cycleGraph_mixed hn]
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    (Rat.cast_mono (K := Real) (mixedPDim_cycle_le_eleven_halves hn))

end ProbMetricDimProof.Cycle
