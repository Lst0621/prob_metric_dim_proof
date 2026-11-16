import ProbMetricDimProof.Cycle.MixedPDim
import ProbMetricDimProof.PDim.InfiniteSampling

/-!
# A uniform upper bound for mixed cycles

The consequence of Theorem 4.7 used in Example 6.6: the mixed expected
resolution time of every cycle of order at least three is at most `11 / 2`.
-/

namespace ProbMetricDimProof.Cycle

open SimpleGraph (cycleGraph)

attribute [local instance] Classical.propDecidable

theorem mixedPDimClosedForm_odd_cycle_le_eleven_halves {k : Nat} (hk : 1 ≤ k) :
    Graph.mixedPDimClosedForm (cycleGraph (2 * k + 1)) ≤ (11 : Rat) / 2 := by
  rw [mixedPDimClosedForm_odd_cycle hk]
  simp only [Nat.cast_add, Nat.cast_one]
  have hkq : (1 : Rat) ≤ k := by exact_mod_cast hk
  have hden : (2 : Rat) ≤ (k : Rat) * (k + 1) := by nlinarith
  have hinv := one_div_le_one_div_of_le (by norm_num : (0 : Rat) < 2) hden
  linarith

theorem mixedPDimClosedForm_even_cycle_lt_five {k : Nat} (hk : 2 ≤ k) :
    Graph.mixedPDimClosedForm (cycleGraph (2 * k)) < 5 := by
  rw [mixedPDimClosedForm_even_cycle hk]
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
theorem mixedPDimClosedForm_cycle_le_eleven_halves {n : Nat} (hn : 3 ≤ n) :
    Graph.mixedPDimClosedForm (cycleGraph n) ≤ (11 : Rat) / 2 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · exact (mixedPDimClosedForm_even_cycle_lt_five (by omega)).le.trans (by norm_num)
  · exact mixedPDimClosedForm_odd_cycle_le_eleven_halves (by omega)

/-- The bound for the expected hitting time on the infinite i.i.d. draw space. -/
theorem expected_cycleGraph_mixed_le_eleven_halves {n : Nat} [Nonempty (Fin n)]
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (hn : 3 ≤ n) :
    (∫ ω, (unboundedHittingTime
      (Graph.MixedResolving (cycleGraph n)) ∅ ω).toReal
      ∂iidDrawMeasure (Fin n)) ≤ (11 : Real) / 2 := by
  rw [integral_hittingTime_eq_pdimClosedForm (Graph.MixedResolving (cycleGraph n))
    (ResolverSystem.resolving_upwardClosed (Graph.mixedSystem (cycleGraph n)))
    (Graph.full_mixed_resolving _ ⟨SimpleGraph.cycleGraph_preconnected⟩)]
  change (Graph.mixedPDimClosedForm (cycleGraph n) : Real) ≤ _
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    (Rat.cast_mono (K := Real) (mixedPDimClosedForm_cycle_le_eleven_halves hn))

end ProbMetricDimProof.Cycle
