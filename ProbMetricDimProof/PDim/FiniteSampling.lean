import ProbMetricDimProof.PDim.RecurrenceSolution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field

/-!
# Uniform finite sampling and convergence of truncated expectations

`truncatedTime` runs the actual marking algorithm on a finite list of draws.
`truncatedMean` is its uniform average over all draw strings.  The averages
increase to the constructed rational recurrence value.  This supplies the
finite-horizon probability bridge without assuming an expectation recurrence.
-/

namespace ProbMetricDimProof

open scoped BigOperators
open Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of draws consumed before absorption, capped at the supplied horizon. -/
def truncatedTime (A : Finset V → Prop) [DecidablePred A] :
    (t : Nat) → Finset V → (Fin t → V) → Nat
  | 0, _, _ => 0
  | t + 1, S, draws => if A S then 0 else
      1 + truncatedTime A t (insert (draws 0) S) (fun i => draws i.succ)

/-- Finite-horizon mean, evaluated by conditioning on the first uniform draw. -/
noncomputable def truncatedMean (A : Finset V → Prop) [DecidablePred A] :
    Nat → Finset V → Rat
  | 0, _ => 0
  | t + 1, S => if A S then 0 else
      1 + (∑ v : V, truncatedMean A t (insert v S)) / (Fintype.card V : Rat)

theorem truncatedMean_absorbing (A : Finset V → Prop) [DecidablePred A]
    (t : Nat) (S : Finset V) (h : A S) : truncatedMean A t S = 0 := by
  cases t <;> simp [truncatedMean, h]

omit [DecidableEq V] in
private theorem sum_draws_succ (t : Nat) (f : (Fin (t + 1) → V) → Rat) :
    (∑ draws, f draws) = ∑ v : V, ∑ tail : Fin t → V, f (Fin.cons v tail) := by
  calc
    (∑ draws, f draws) =
        ∑ p : V × (Fin t → V), f (Fin.cons p.1 p.2) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t + 1) => V)).symm
        _ _ (fun draws => congrArg f
          ((Fin.consEquiv (fun _ : Fin (t + 1) => V)).apply_symm_apply draws).symm)
    _ = _ := Fintype.sum_prod_type _

/-- Every draw string has probability `n⁻ᵗ`; the dynamic recurrence computes its average. -/
theorem truncatedMean_eq_uniform_average [Nonempty V]
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S : Finset V) :
    truncatedMean A t S =
      (∑ draws : Fin t → V, (truncatedTime A t S draws : Rat)) /
        (Fintype.card V : Rat) ^ t := by
  have hn : (Fintype.card V : Rat) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  induction t generalizing S with
  | zero => simp [truncatedMean, truncatedTime]
  | succ t ih =>
    rw [sum_draws_succ]
    by_cases hAS : A S
    · simp [truncatedMean, truncatedTime, hAS]
    · simp only [truncatedMean, hAS, if_false, truncatedTime, Fin.cons_zero,
        Fin.cons_succ, Nat.cast_add, Nat.cast_one]
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ih]
      rw [← Finset.sum_div]
      simp only [Fintype.card_fun, Fintype.card_fin]
      simp only [Nat.cast_pow, mul_one]
      rw [pow_succ]
      field_simp [hn]

theorem truncatedMean_nonneg (A : Finset V → Prop) [DecidablePred A]
    (t : Nat) (S : Finset V) : 0 ≤ truncatedMean A t S := by
  induction t generalizing S with
  | zero => exact le_rfl
  | succ t ih =>
    rw [truncatedMean]
    split_ifs
    · exact le_rfl
    · exact add_nonneg (by norm_num)
        (div_nonneg (Finset.sum_nonneg (fun v _ => ih (insert v S))) (Nat.cast_nonneg _))

theorem truncatedMean_mono (A : Finset V → Prop) [DecidablePred A] (S : Finset V) :
    Monotone (fun t => truncatedMean A t S) := by
  apply monotone_nat_of_le_succ
  intro t
  induction t generalizing S with
  | zero => exact truncatedMean_nonneg A 1 S
  | succ t ih =>
    rw [truncatedMean, truncatedMean]
    split_ifs
    · exact le_rfl
    · exact add_le_add le_rfl
        (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun v _ => ih (insert v S)))
          (Nat.cast_nonneg _))

theorem truncatedMean_le_recurrenceValue
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (t : Nat) (S : Finset V) :
    truncatedMean A t S ≤ recurrenceValue A S := by
  induction t generalizing S with
  | zero => exact recurrenceValue_nonneg A S
  | succ t ih =>
    rw [truncatedMean]
    split_ifs with hAS
    · exact le_of_eq (recurrenceValue_of_absorbing A S hAS).symm
    · have hstep := (canonicalHittingRecurrence A).expectedFrom_uniform_step A hfull S hAS
      change recurrenceValue A S = _ at hstep
      rw [hstep]
      exact add_le_add le_rfl
        (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun v _ => ih (insert v S)))
          (Nat.cast_nonneg _))

/-- Limit of uniform finite-horizon averages. -/
noncomputable def samplingLimit (A : Finset V → Prop) [DecidablePred A] (S : Finset V) : Real :=
  ⨆ t : Nat, (truncatedMean A t S : Real)

theorem tendsto_truncatedMean
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) :
    Tendsto (fun t => (truncatedMean A t S : Real)) atTop (𝓝 (samplingLimit A S)) := by
  apply tendsto_atTop_ciSup
  · intro i j hij
    change (truncatedMean A i S : Real) ≤ (truncatedMean A j S : Real)
    exact_mod_cast truncatedMean_mono A S hij
  · refine ⟨(recurrenceValue A S : Real), ?_⟩
    rintro _ ⟨t, rfl⟩
    change (truncatedMean A t S : Real) ≤ (recurrenceValue A S : Real)
    exact_mod_cast truncatedMean_le_recurrenceValue A hfull t S

theorem samplingLimit_absorbing (A : Finset V → Prop) [DecidablePred A]
    (S : Finset V) (hAS : A S) : samplingLimit A S = 0 := by
  simp [samplingLimit, truncatedMean_absorbing A _ S hAS]

theorem samplingLimit_uniform_step
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) (hAS : ¬ A S) :
    samplingLimit A S =
      1 + (∑ v : V, samplingLimit A (insert v S)) / (Fintype.card V : Real) := by
  have hshift := (tendsto_truncatedMean A hfull S).comp (tendsto_add_atTop_nat 1)
  have hsum := tendsto_finsetSum (Finset.univ : Finset V)
    (fun v _ => tendsto_truncatedMean A hfull (insert v S))
  have hnext := (tendsto_const_nhds (x := (1 : Real))).add
    (hsum.div_const (Fintype.card V : Real))
  apply tendsto_nhds_unique hshift
  convert hnext using 1
  ext t
  simp [truncatedMean, hAS]

/-- The uniform finite-sampling means converge to the unique recurrence value. -/
theorem samplingLimit_eq_recurrenceValue
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) :
    samplingLimit A S = (recurrenceValue A S : Real) := by
  induction h : Fintype.card V - S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    by_cases hAS : A S
    · rw [samplingLimit_absorbing A S hAS, recurrenceValue_of_absorbing A S hAS]
      simp
    · have hproper : S.card < Fintype.card V := by
        have hle := Finset.card_le_univ (s := S)
        by_contra hnlt
        have hS : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
        exact hAS (hS.symm ▸ hfull)
      have hsum :
          (∑ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ S),
            samplingLimit A (insert v S)) =
          ∑ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ S),
            (recurrenceValue A (insert v S) : Real) := by
        apply Finset.sum_congr rfl
        intro v hv
        have hvnot := (Finset.mem_filter.mp hv).2
        have hlt : Fintype.card V - (insert v S).card < m := by
          rw [Finset.card_insert_of_notMem hvnot]
          omega
        exact ih _ hlt (insert v S) rfl
      have hL := samplingLimit_uniform_step A hfull S hAS
      have hQ := congrArg (fun q : Rat => (q : Real))
        ((canonicalHittingRecurrence A).expectedFrom_uniform_step A hfull S hAS)
      change (recurrenceValue A S : Real) = _ at hQ
      simp only [canonicalHittingRecurrence, Rat.cast_add, Rat.cast_one, Rat.cast_div,
        Rat.cast_sum, Rat.cast_natCast] at hQ
      rw [sum_insert_partition, hsum] at hL
      rw [sum_insert_partition (fun T => (recurrenceValue A T : Real)) S] at hQ
      have hn : (Fintype.card V : Real) ≠ 0 := by
        exact_mod_cast (Nat.ne_zero_of_lt hproper)
      have hpos : (S.card : Real) < Fintype.card V := by exact_mod_cast hproper
      field_simp [hn] at hL hQ
      nlinarith

theorem tendsto_truncatedMean_pdimClosedForm
    (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (hfull : A (Finset.univ : Finset V)) :
    Tendsto (fun t => (truncatedMean A t ∅ : Real)) atTop (𝓝 (pdimClosedForm V A : Real)) := by
  have h := tendsto_truncatedMean A hfull ∅
  rwa [samplingLimit_eq_recurrenceValue A hfull,
    recurrenceValue_empty_eq_pdimClosedForm A hA hfull] at h

end ProbMetricDimProof
