import ProbMetricDimProof.Cycle.MixedPDim
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The mixed-cycle limit

The final assertion of Theorem 4.7 follows from the two exact formulas.
As in `MixedPDim`, the values here are the closed-form recurrence values.
-/

namespace ProbMetricDimProof.Cycle

open Filter Topology

private theorem tendsto_nat_add_inv (c : Real) :
    Tendsto (fun k : Nat => ((k : Real) + c)⁻¹) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (tendsto_mul_add_inv_atTop_nhds_zero 1 c (by norm_num)).comp
    tendsto_natCast_atTop_atTop

theorem tendsto_odd_cycle_formula :
    Tendsto (fun k : Nat => (5 : Real) + 1 / ((k : Real) * (k + 1))) atTop (𝓝 5) := by
  have h := (tendsto_const_nhds (x := (5 : Real))).add
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := Real)).mul (tendsto_nat_add_inv 1))
  simpa [one_div, mul_inv, mul_comm] using h

theorem tendsto_even_cycle_formula :
    Tendsto (fun k : Nat => (5 : Real) + 1 / ((k : Real) - 1) -
      1 / (2 * (k : Real) - 1) - 4 / ((k : Real) + 1)) atTop (𝓝 5) := by
  have hm := tendsto_nat_add_inv (-1)
  have hdouble := (tendsto_mul_add_inv_atTop_nhds_zero 2 (-1) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := Real))
  have hp := tendsto_nat_add_inv 1
  have h := (((tendsto_const_nhds (x := (5 : Real))).add hm).sub hdouble).sub
    (hp.const_mul 4)
  simpa [one_div, div_eq_mul_inv, sub_eq_add_neg, Function.comp_def] using h

/-- Theorem 4.7, limit: the mixed values of `C_n` tend to five as `n → ∞`. -/
theorem tendsto_mixedPDimClosedForm_cycle :
    Tendsto (fun n : Nat => (Graph.mixedPDimClosedForm (SimpleGraph.cycleGraph (n + 3)) : Real)) atTop (𝓝 5) := by
  have hhalf : Tendsto (fun n : Nat => (n + 3) / 2) atTop atTop :=
    (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_add_atTop_nat 3)
  have hodd := tendsto_odd_cycle_formula.comp hhalf
  have heven := tendsto_even_cycle_formula.comp hhalf
  apply (heven.if' hodd (p := fun n => (n + 3) % 2 = 0)).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  let k := (n + 3) / 2
  have hdiv : n + 3 = 2 * k + (n + 3) % 2 := by
    simpa [k, Nat.mul_comm] using (Nat.div_add_mod (n + 3) 2).symm
  by_cases he : (n + 3) % 2 = 0
  · simp only [if_pos he]
    have hk : 2 ≤ k := by omega
    have hnEq : n + 3 = 2 * k := by omega
    have hformula := mixedPDimClosedForm_even_cycle hk
    have hcast := congrArg (fun q : Rat => (q : Real)) hformula
    have hk1 : 1 ≤ k := by omega
    have h2k1 : 1 ≤ 2 * k := by omega
    change (5 : Real) + 1 / ((k : Real) - 1) - 1 / (2 * (k : Real) - 1) -
      4 / ((k : Real) + 1) = (Graph.mixedPDimClosedForm (SimpleGraph.cycleGraph (n + 3)) : Real)
    rw [hnEq]
    simpa [Nat.cast_sub hk1, Nat.cast_sub h2k1] using hcast.symm
  · simp only [if_neg he]
    have hmod : (n + 3) % 2 = 1 := by omega
    have hk : 1 ≤ k := by omega
    have hnEq : n + 3 = 2 * k + 1 := by omega
    have hcast := congrArg (fun q : Rat => (q : Real)) (mixedPDimClosedForm_odd_cycle hk)
    change (5 : Real) + 1 / ((k : Real) * (k + 1)) =
      (Graph.mixedPDimClosedForm (SimpleGraph.cycleGraph (n + 3)) : Real)
    rw [hnEq]
    simpa using hcast.symm

end ProbMetricDimProof.Cycle
