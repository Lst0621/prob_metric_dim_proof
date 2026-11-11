import ProbMetricDimProof.PDim.MarkovMatrix

/-!
# The probability law of the subset-chain matrix powers

The operational state consumes independent uniform vertex draws and stays
fixed after the first absorbing subset. Its finite-horizon law is exactly a
row of `markingMatrix ^ t`, both on finite draw strings and on the infinite
i.i.d. sample space.
-/

namespace ProbMetricDimProof

open scoped BigOperators
open MeasureTheory Matrix Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The subset state after a finite draw string, held fixed after absorption. -/
def frozenState (A : Finset V → Prop) [DecidablePred A] :
    (t : Nat) → Finset V → (Fin t → V) → Finset V
  | 0, S, _ => S
  | t+1, S, draws =>
      frozenState A t (absorbingDraw A S (draws 0)) (fun i => draws i.succ)

omit [Fintype V] in
@[simp]
theorem frozenState_zero (A : Finset V → Prop) [DecidablePred A]
    (S : Finset V) (draws : Fin 0 → V) : frozenState A 0 S draws = S := rfl

omit [Fintype V] in
@[simp]
theorem frozenState_cons (A : Finset V → Prop) [DecidablePred A]
    (t : Nat) (S : Finset V) (v : V) (draws : Fin t → V) :
    frozenState A (t+1) S (Fin.cons v draws) =
      frozenState A t (absorbingDraw A S v) draws := rfl

omit [Fintype V] in
/-- Once absorption occurs, further draws leave the state fixed. -/
theorem frozenState_absorbing (A : Finset V → Prop) [DecidablePred A]
    (t : Nat) (S : Finset V) (hAS : A S) (draws : Fin t → V) :
    frozenState A t S draws = S := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [frozenState, absorbingDraw, if_pos hAS] using ih _

omit [DecidableEq V] in
private theorem sum_finite_draws_succ (t : Nat) (f : (Fin (t+1) → V) → Real) :
    (∑ draws, f draws) = ∑ v : V, ∑ tail : Fin t → V, f (Fin.cons v tail) := by
  calc
    (∑ draws, f draws) =
        ∑ p : V × (Fin t → V), f (Fin.cons p.1 p.2) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t+1) => V)).symm
        _ _ (fun draws => congrArg f
          ((Fin.consEquiv (fun _ : Fin (t+1) => V)).apply_symm_apply draws).symm)
    _ = _ := Fintype.sum_prod_type _

/-- Matrix evolution is exactly the uniform finite average of the operational state. -/
theorem markingMatrix_pow_mulVec_uniform_average [Nonempty V]
    (A : Finset V → Prop) [DecidablePred A] (t : Nat)
    (S : Finset V) (f : Finset V → Real) :
    (markingMatrix A ^ t *ᵥ f) S =
      (∑ draws : Fin t → V, f (frozenState A t S draws)) / (Fintype.card V : Real)^t := by
  have hn : (Fintype.card V : Real) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  induction t generalizing S with
  | zero => simp [frozenState]
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, markingMatrix_mulVec]
    simp_rw [ih]
    rw [sum_finite_draws_succ]
    simp only [frozenState_cons]
    rw [← Finset.sum_div, pow_succ]
    field_simp

/-- Every entry of a matrix power is the finite uniform event probability. -/
theorem markingMatrix_pow_eq_uniform_fraction [Nonempty V]
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S T : Finset V) :
    (markingMatrix A ^ t) S T =
      (((Finset.univ : Finset (Fin t → V)).filter
        (fun draws => frozenState A t S draws = T)).card : Real) /
          (Fintype.card V : Real)^t := by
  classical
  have h := markingMatrix_pow_mulVec_uniform_average A t S
    (fun U => if U = T then (1 : Real) else 0)
  simpa [Matrix.mulVec, dotProduct, Finset.sum_boole] using h

/-- The corresponding frozen state on infinite draw streams. -/
def frozenStreamState (A : Finset V → Prop) [DecidablePred A]
    (t : Nat) (S : Finset V) (ω : Nat → V) : Finset V :=
  frozenState A t S (streamPrefix t ω)

omit [Fintype V] in
theorem frozenStreamState_succ (A : Finset V → Prop) [DecidablePred A]
    (t : Nat) (S : Finset V) (ω : Nat → V) :
    frozenStreamState A (t+1) S ω =
      frozenStreamState A t (absorbingDraw A S (ω 0)) (fun i => ω (i+1)) := rfl

variable [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The finite sample-space integral agrees with matrix evolution. -/
theorem integral_frozenState (A : Finset V → Prop) [DecidablePred A]
    (t : Nat) (S : Finset V) (f : Finset V → Real) :
    (∫ draws, f (frozenState A t S draws) ∂(uniformDrawPMF V t).toMeasure) =
      (markingMatrix A ^ t *ᵥ f) S := by
  rw [uniformDrawPMF, integral_uniformFinitePMF, markingMatrix_pow_mulVec_uniform_average]
  simp

/-- Matrix evolution is also the expectation on the actual infinite i.i.d. space. -/
theorem integral_frozenStreamState (A : Finset V → Prop) [DecidablePred A]
    (t : Nat) (S : Finset V) (f : Finset V → Real) :
    (∫ ω, f (frozenStreamState A t S ω) ∂iidDrawMeasure V) =
      (markingMatrix A ^ t *ᵥ f) S := by
  rw [← integral_frozenState A t S f, ← iidDrawMeasure_map_prefix t]
  exact (integral_map (measurable_streamPrefix t).aemeasurable
    (measurable_of_finite (fun draws => f (frozenState A t S draws))).aestronglyMeasurable).symm

omit [Nonempty V] in
/-- Frozen-state events are measurable cylinder events. -/
theorem measurableSet_frozenStreamState (A : Finset V → Prop) [DecidablePred A]
    (t : Nat) (S T : Finset V) :
    MeasurableSet {ω : Nat → V | frozenStreamState A t S ω = T} := by
  have hset : MeasurableSet {draws : Fin t → V | frozenState A t S draws = T} :=
    (Set.toFinite _).measurableSet
  exact (measurable_streamPrefix t) hset

/-- The real probability of each operational state is the corresponding matrix entry. -/
theorem iidDrawMeasure_real_frozenStreamState
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S T : Finset V) :
    (iidDrawMeasure V).real {ω | frozenStreamState A t S ω = T} =
      (markingMatrix A ^ t) S T := by
  classical
  rw [← integral_indicator_one (measurableSet_frozenStreamState A t S T)]
  have h := integral_frozenStreamState A t S (fun U => if U = T then (1 : Real) else 0)
  simpa [Set.indicator, Matrix.mulVec, dotProduct] using h

/-- The complete probability-law bridge for powers of the subset transition matrix. -/
theorem iidDrawMeasure_frozenStreamState
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S T : Finset V) :
    iidDrawMeasure V {ω | frozenStreamState A t S ω = T} =
      ENNReal.ofReal ((markingMatrix A ^ t) S T) := by
  rw [← iidDrawMeasure_real_frozenStreamState A t S T, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Matrix power convergence is convergence of the actual operational state probabilities. -/
theorem tendsto_frozenStreamState_probability
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S T : Finset V) :
    Tendsto (fun t : Nat =>
      (iidDrawMeasure V).real {ω | frozenStreamState A t S ω = T})
      atTop (𝓝 (markingMatrixLimit A S T)) := by
  simp_rw [iidDrawMeasure_real_frozenStreamState]
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_markingMatrix_pow A hfull) S) T

end ProbMetricDimProof
