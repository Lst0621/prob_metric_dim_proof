import ProbMetricDimProof.PDim.HittingTime
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The expectation of the unbounded i.i.d. marking time

The sample space is `Nat → V` with the infinite product of the uniform vertex
law. Every finite prefix has the previously constructed uniform distribution.
Monotone convergence identifies the integral of the actual first hitting time
with the rational recurrence value. In particular the hitting time is finite
almost surely, and the general closed formula is a probability-space theorem.
-/

namespace ProbMetricDimProof

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Infinite independent uniform sampling of vertices. -/
noncomputable def iidDrawMeasure (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] : Measure (Nat → V) :=
  Measure.infinitePi (fun _ : Nat => (uniformFinitePMF V).toMeasure)

instance iidDrawMeasure_isProbability : IsProbabilityMeasure (iidDrawMeasure V) := by
  unfold iidDrawMeasure
  infer_instance

omit [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSingletonClass V] in
theorem measurable_streamPrefix (t : Nat) :
    Measurable (streamPrefix t : (Nat → V) → Fin t → V) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)

omit [DecidableEq V] in
/-- Finite marginals of the infinite sample space are exactly the uniform draw laws. -/
theorem iidDrawMeasure_map_prefix (t : Nat) :
    (iidDrawMeasure V).map (streamPrefix t) = (uniformDrawPMF V t).toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro draws
  rw [Measure.map_apply (measurable_streamPrefix t) (MeasurableSet.singleton draws)]
  let sets : Nat → Set V := fun i => if hi : i < t then {draws ⟨i, hi⟩} else Set.univ
  have hpre : streamPrefix t ⁻¹' {draws} = Set.pi (Finset.range t) sets := by
    ext ω
    change streamPrefix t ω = draws ↔ ∀ i, i ∈ Finset.range t → ω i ∈ sets i
    constructor
    · intro h i hi
      have hit := Finset.mem_range.mp hi
      have heq := congrFun h ⟨i, hit⟩
      simpa [sets, hit, streamPrefix] using heq
    · intro h
      funext i
      have hi := h i.val (Finset.mem_range.mpr i.isLt)
      simpa [sets, i.isLt, streamPrefix] using hi
  rw [hpre]
  change Measure.infinitePi (fun _ : Nat => (uniformFinitePMF V).toMeasure)
    (Set.pi (Finset.range t) sets) = _
  rw [Measure.infinitePi_pi _ (fun i hi => by
    simp [sets, Finset.mem_range.mp hi])]
  have hsets (i : Nat) (hi : i ∈ Finset.range t) :
      (uniformFinitePMF V).toMeasure (sets i) = (Fintype.card V : ENNReal)⁻¹ := by
    simp only [sets, dif_pos (Finset.mem_range.mp hi)]
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), uniformFinitePMF_apply]
  calc
    (∏ i ∈ Finset.range t, (uniformFinitePMF V).toMeasure (sets i)) =
        ∏ _i ∈ Finset.range t, (Fintype.card V : ENNReal)⁻¹ :=
      Finset.prod_congr rfl hsets
    _ = ((Fintype.card V : ENNReal) ^ t)⁻¹ := by simp [ENNReal.inv_pow]
    _ = (uniformDrawPMF V t).toMeasure {draws} := by
      rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), uniformDrawPMF_apply]

omit [Nonempty V] in
theorem measurable_cappedTime
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S : Finset V) :
    Measurable (cappedTime A t S : (Nat → V) → Nat) :=
  (measurable_of_finite (truncatedTime A t S)).comp (measurable_streamPrefix t)

omit [Nonempty V] in
theorem measurable_cappedTime_ennreal
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S : Finset V) :
    Measurable (fun ω : Nat → V => (cappedTime A t S ω : ENNReal)) :=
  (measurable_of_countable (fun n : Nat => (n : ENNReal))).comp (measurable_cappedTime A t S)

omit [Nonempty V] in
theorem measurable_unboundedHittingTime
    (A : Finset V → Prop) [DecidablePred A] (S : Finset V) :
    Measurable (unboundedHittingTime A S : (Nat → V) → ENNReal) :=
  Measurable.iSup (fun t => measurable_cappedTime_ennreal A t S)

theorem integral_cappedTime
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S : Finset V) :
    (∫ ω, (cappedTime A t S ω : Real) ∂iidDrawMeasure V) = (truncatedMean A t S : Real) := by
  rw [← integral_truncatedTime A t S, ← iidDrawMeasure_map_prefix t]
  exact (integral_map (measurable_streamPrefix t).aemeasurable
    (measurable_of_finite (fun draws => (truncatedTime A t S draws : Real))).aestronglyMeasurable).symm

theorem integrable_cappedTime
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S : Finset V) :
    Integrable (fun ω : Nat → V => (cappedTime A t S ω : Real)) (iidDrawMeasure V) := by
  have hm : Measurable (fun ω : Nat → V => (cappedTime A t S ω : Real)) :=
    (measurable_of_countable (fun n : Nat => (n : Real))).comp (measurable_cappedTime A t S)
  apply Integrable.of_bound hm.aestronglyMeasurable (t : Real)
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast cappedTime_le_horizon A t S ω

theorem lintegral_cappedTime
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S : Finset V) :
    (∫⁻ ω, (cappedTime A t S ω : ENNReal) ∂iidDrawMeasure V) =
      ENNReal.ofReal (truncatedMean A t S : Real) := by
  have h := ofReal_integral_eq_lintegral_ofReal (integrable_cappedTime A t S)
    (ae_of_all _ (fun ω => (Nat.cast_nonneg (cappedTime A t S ω) : (0 : Real) ≤ _)))
  rw [integral_cappedTime] at h
  simpa only [ENNReal.ofReal_natCast] using h.symm

/-- The unbounded hitting time has finite expectation equal to the recurrence solution. -/
theorem lintegral_unboundedHittingTime
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) :
    (∫⁻ ω, unboundedHittingTime A S ω ∂iidDrawMeasure V) =
      ENNReal.ofReal (recurrenceValue A S : Real) := by
  have hmono : Monotone (fun t : Nat => fun ω : Nat → V => (cappedTime A t S ω : ENNReal)) := by
    intro i j hij ω
    change (cappedTime A i S ω : ENNReal) ≤ (cappedTime A j S ω : ENNReal)
    exact_mod_cast cappedTime_mono A S ω hij
  unfold unboundedHittingTime
  rw [lintegral_iSup (fun t => measurable_cappedTime_ennreal A t S) hmono]
  simp_rw [lintegral_cappedTime]
  have hlimit := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_truncatedMean A hfull S)
  have hmono' : Monotone (fun t => ENNReal.ofReal (truncatedMean A t S : Real)) := by
    intro i j hij
    apply ENNReal.ofReal_le_ofReal
    exact_mod_cast truncatedMean_mono A S hij
  have heq := tendsto_nhds_unique (tendsto_atTop_iSup hmono') hlimit
  rwa [samplingLimit_eq_recurrenceValue A hfull S] at heq

theorem unboundedHittingTime_ae_finite
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) :
    ∀ᵐ ω ∂iidDrawMeasure V, unboundedHittingTime A S ω < ⊤ := by
  apply ae_lt_top (measurable_unboundedHittingTime A S)
  rw [lintegral_unboundedHittingTime A hfull S]
  exact ENNReal.ofReal_ne_top

theorem absorption_ae_exists
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) :
    ∀ᵐ ω ∂iidDrawMeasure V, ∃ t, A (markingState t S ω) := by
  filter_upwards [unboundedHittingTime_ae_finite A hfull S] with ω hω
  by_contra hno
  have ht := unboundedHittingTime_eq_top_of_no_hit A S ω (fun t ht => hno ⟨t, ht⟩)
  rw [ht] at hω
  exact (lt_irrefl _ hω)

theorem integrable_unboundedHittingTime
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) :
    Integrable (fun ω => (unboundedHittingTime A S ω).toReal) (iidDrawMeasure V) := by
  apply integrable_toReal_of_lintegral_ne_top (measurable_unboundedHittingTime A S).aemeasurable
  rw [lintegral_unboundedHittingTime A hfull S]
  exact ENNReal.ofReal_ne_top

theorem integral_unboundedHittingTime
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) :
    (∫ ω, (unboundedHittingTime A S ω).toReal ∂iidDrawMeasure V) = (recurrenceValue A S : Real) := by
  rw [integral_toReal (measurable_unboundedHittingTime A S).aemeasurable
    (unboundedHittingTime_ae_finite A hfull S), lintegral_unboundedHittingTime A hfull S,
    ENNReal.toReal_ofReal (by exact_mod_cast recurrenceValue_nonneg A S)]

/-- Theorem 3.1 for an actual infinite i.i.d. sampling process and its first hitting time. -/
theorem integral_hittingTime_eq_pdimClosedForm
    (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (hfull : A (Finset.univ : Finset V)) :
    (∫ ω, (unboundedHittingTime A ∅ ω).toReal ∂iidDrawMeasure V) = (pdimClosedForm V A : Real) := by
  rw [integral_unboundedHittingTime A hfull ∅, recurrenceValue_empty_eq_pdimClosedForm A hA hfull]

end ProbMetricDimProof
