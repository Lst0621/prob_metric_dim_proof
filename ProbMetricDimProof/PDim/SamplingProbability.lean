import ProbMetricDimProof.PDim.FiniteSampling
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Probability-space expectations for finite uniform draw strings

Every string of `t` vertices has probability `n⁻ᵗ`.  The integral of its capped
resolution time is the finite mean from `FiniteSampling`, and these actual
probability-space expectations converge to `pdimClosedForm`.

This file uses finite sample spaces.  A single infinite product sample space
and the integral of its unbounded hitting time are not constructed here.
-/

namespace ProbMetricDimProof

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

/-- Uniform probability mass on a nonempty finite type. -/
noncomputable def uniformFinitePMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ENNReal)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0))
      (by simp))

@[simp]
theorem uniformFinitePMF_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformFinitePMF α a = (Fintype.card α : ENNReal)⁻¹ := rfl

theorem integral_uniformFinitePMF {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → Real) :
    (∫ a, f a ∂(uniformFinitePMF α).toMeasure) =
      (∑ a, f a) / (Fintype.card α : Real) := by
  rw [PMF.integral_eq_sum]
  simp [smul_eq_mul, div_eq_mul_inv, ← Finset.sum_mul, mul_comm]

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The uniform joint law of `t` independent uniform vertex draws. -/
noncomputable def uniformDrawPMF (V : Type*) [Fintype V] [Nonempty V] (t : Nat) :
    PMF (Fin t → V) := uniformFinitePMF (Fin t → V)

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem uniformDrawPMF_apply (t : Nat) (draws : Fin t → V) :
    uniformDrawPMF V t draws = ((Fintype.card V : ENNReal) ^ t)⁻¹ := by
  simp [uniformDrawPMF]

/-- The capped marking time has the computed mean on the finite uniform sample space. -/
theorem integral_truncatedTime
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S : Finset V) :
    (∫ draws, (truncatedTime A t S draws : Real) ∂(uniformDrawPMF V t).toMeasure) =
      (truncatedMean A t S : Real) := by
  rw [uniformDrawPMF, integral_uniformFinitePMF]
  have h := congrArg (fun q : Rat => (q : Real))
    (truncatedMean_eq_uniform_average A t S)
  simpa [Fintype.card_fun] using h.symm

/-- The closed formula is the limit of the probability-space capped expectations. -/
theorem tendsto_integral_truncatedTime_pdimClosedForm
    (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (hfull : A (Finset.univ : Finset V)) :
    Tendsto (fun t =>
      ∫ draws, (truncatedTime A t ∅ draws : Real) ∂(uniformDrawPMF V t).toMeasure)
      atTop (𝓝 (pdimClosedForm V A : Real)) := by
  simp_rw [integral_truncatedTime]
  exact tendsto_truncatedMean_pdimClosedForm A hA hfull

end ProbMetricDimProof
