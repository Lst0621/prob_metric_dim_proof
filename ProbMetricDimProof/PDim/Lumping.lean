import ProbMetricDimProof.PDim.MarkovLaw

/-!
# Lumping the uniform subset marking chain

A class projection whose one-draw class counts depend only on the current
class intertwines the full marking matrix and a smaller transition matrix.
The same identity holds for every matrix power, and therefore for actual
finite-sampling event probabilities.  The last theorem verifies a candidate
hitting-time function directly from its first-step equations.
-/

namespace ProbMetricDimProof

open scoped BigOperators
open Matrix

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

omit [DecidableEq V] in
/-- Group a finite uniform sum by the value of a class map. -/
theorem sum_eq_class_counts {R : Type*} [Semiring R]
    (q : V → C) (f : C → R) :
    (∑ v : V, f (q v)) =
      ∑ c : C, (((Finset.univ : Finset V).filter (fun v => q v = c)).card : R) * f c := by
  classical
  have hf (c : C) :
      (((Finset.univ : Finset V).filter (fun v => q v = c)).card : R) * f c =
        ∑ v : V, if q v = c then f c else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [hf]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp

/-- Transition probabilities of a quotient chain, specified by draw counts. -/
noncomputable def lumpedMatrix (counts : C → C → Nat) : Matrix C C Real :=
  fun c d => (counts c d : Real) / (Fintype.card V : Real)

theorem markingMatrix_lumped_mulVec
    (A : Finset V → Prop) [DecidablePred A]
    (q : Finset V → C) (counts : C → C → Nat)
    (hcounts : ∀ S c,
      ((Finset.univ : Finset V).filter
        (fun v => q (absorbingDraw A S v) = c)).card = counts (q S) c)
    (f : C → Real) (S : Finset V) :
    (markingMatrix A *ᵥ (fun T => f (q T))) S =
      (lumpedMatrix (V := V) counts *ᵥ f) (q S) := by
  rw [markingMatrix_mulVec]
  rw [sum_eq_class_counts (fun v => q (absorbingDraw A S v)) f]
  simp_rw [hcounts]
  simp only [Matrix.mulVec, dotProduct, lumpedMatrix, div_mul_eq_mul_div,
    ← Finset.sum_div]

/-- One-step class probabilities depend only on the source class. -/
theorem markingMatrix_lumped_row
    (A : Finset V → Prop) [DecidablePred A]
    (q : Finset V → C) (counts : C → C → Nat)
    (hcounts : ∀ S c,
      ((Finset.univ : Finset V).filter
        (fun v => q (absorbingDraw A S v) = c)).card = counts (q S) c)
    (S : Finset V) (c : C) :
    (∑ T ∈ (Finset.univ : Finset (Finset V)).filter (fun T => q T = c),
      markingMatrix A S T) = lumpedMatrix (V := V) counts (q S) c := by
  have h := markingMatrix_lumped_mulVec A q counts hcounts
    (fun d => if d = c then (1 : Real) else 0) S
  simpa [Matrix.mulVec, dotProduct, Finset.sum_filter] using h

/-- The quotient intertwining identity persists at every time. -/
theorem markingMatrix_pow_lumped_mulVec
    (A : Finset V → Prop) [DecidablePred A]
    (q : Finset V → C) (counts : C → C → Nat)
    (hcounts : ∀ S c,
      ((Finset.univ : Finset V).filter
        (fun v => q (absorbingDraw A S v) = c)).card = counts (q S) c)
    (t : Nat) (f : C → Real) (S : Finset V) :
    (markingMatrix A ^ t *ᵥ (fun T => f (q T))) S =
      (lumpedMatrix (V := V) counts ^ t *ᵥ f) (q S) := by
  induction t generalizing f S with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hpull :
        markingMatrix A ^ t *ᵥ (fun T => f (q T)) =
          fun T => (lumpedMatrix (V := V) counts ^ t *ᵥ f) (q T) := by
      funext T
      exact ih f T
    rw [hpull, markingMatrix_lumped_mulVec A q counts hcounts]
    rw [pow_succ', ← Matrix.mulVec_mulVec]

/-- Summing full-chain probabilities over one class gives the reduced power. -/
theorem markingMatrix_pow_lumped_row
    (A : Finset V → Prop) [DecidablePred A]
    (q : Finset V → C) (counts : C → C → Nat)
    (hcounts : ∀ S c,
      ((Finset.univ : Finset V).filter
        (fun v => q (absorbingDraw A S v) = c)).card = counts (q S) c)
    (t : Nat) (S : Finset V) (c : C) :
    (∑ T ∈ (Finset.univ : Finset (Finset V)).filter (fun T => q T = c),
      (markingMatrix A ^ t) S T) = (lumpedMatrix (V := V) counts ^ t) (q S) c := by
  have h := markingMatrix_pow_lumped_mulVec A q counts hcounts t
    (fun d => if d = c then (1 : Real) else 0) S
  simpa [Matrix.mulVec, dotProduct, Finset.sum_filter] using h

/-- Quotient matrix powers are the actual probabilities of class events. -/
theorem lumpedMatrix_pow_eq_uniform_fraction [Nonempty V]
    (A : Finset V → Prop) [DecidablePred A]
    (q : Finset V → C) (counts : C → C → Nat)
    (hcounts : ∀ S c,
      ((Finset.univ : Finset V).filter
        (fun v => q (absorbingDraw A S v) = c)).card = counts (q S) c)
    (t : Nat) (S : Finset V) (c : C) :
    (lumpedMatrix (V := V) counts ^ t) (q S) c =
      (((Finset.univ : Finset (Fin t → V)).filter
        (fun draws => q (frozenState A t S draws) = c)).card : Real) /
          (Fintype.card V : Real)^t := by
  have h := markingMatrix_pow_mulVec_uniform_average A t S
    (fun T => if q T = c then (1 : Real) else 0)
  rw [markingMatrix_pow_lumped_mulVec A q counts hcounts t
    (fun d => if d = c then (1 : Real) else 0)] at h
  simpa [Matrix.mulVec, dotProduct, Finset.sum_boole] using h

/-- Every attained row is stochastic; surjectivity supplies all rows. -/
theorem lumpedMatrix_rowStochastic_of_surjective [Nonempty V]
    (A : Finset V → Prop) [DecidablePred A]
    (q : Finset V → C) (counts : C → C → Nat)
    (hcounts : ∀ S c,
      ((Finset.univ : Finset V).filter
        (fun v => q (absorbingDraw A S v) = c)).card = counts (q S) c)
    (hq : Function.Surjective q) :
    lumpedMatrix (V := V) counts ∈ Matrix.rowStochastic Real C := by
  rw [Matrix.mem_rowStochastic]
  constructor
  · intro c d
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · funext c
    obtain ⟨S, rfl⟩ := hq c
    have h := markingMatrix_lumped_mulVec A q counts hcounts (fun _ => 1) S
    rw [markingMatrix_mulVec] at h
    simpa [Matrix.mulVec, dotProduct, Fintype.card_ne_zero] using h.symm

/-- Verify a hitting-time candidate by first-step equations, without using
the non-resolving profile or its closed formula. -/
theorem recurrenceValue_eq_of_uniform_step
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (f : Finset V → Rat)
    (hzero : ∀ S, A S → f S = 0)
    (hstep : ∀ S, ¬ A S →
      f S = 1 + (∑ v : V, f (insert v S)) / (Fintype.card V : Rat))
    (S : Finset V) :
    recurrenceValue A S = f S := by
  let P : BooleanLatticeHittingRecurrence A := {
    expectedFrom := f
    absorbing_zero := hzero
    recurrence := by
      intro T hT
      have hproper : T.card < Fintype.card V := by
        have hle := Finset.card_le_univ (s := T)
        by_contra hnlt
        have heq : T = Finset.univ := Finset.eq_univ_of_card T (by omega)
        exact hT (heq.symm ▸ hfull)
      exact (uniform_step_iff f T hproper).mpr (hstep T hT)
  }
  exact (P.expectedFrom_eq_recurrenceValue A S).symm

/-- A solution of the quotient first-step equations lifts to the unique
subset-chain hitting-time function. -/
theorem recurrenceValue_eq_of_lumped_step
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V))
    (q : Finset V → C) (counts : C → C → Nat)
    (hcounts : ∀ S c,
      ((Finset.univ : Finset V).filter
        (fun v => q (absorbingDraw A S v) = c)).card = counts (q S) c)
    (f : C → Rat) (hzero : ∀ S, A S → f (q S) = 0)
    (hstep : ∀ S, ¬ A S →
      (Fintype.card V : Rat) * f (q S) = (Fintype.card V : Rat) +
        ∑ c : C, (counts (q S) c : Rat) * f c)
    (S : Finset V) :
    recurrenceValue A S = f (q S) := by
  apply recurrenceValue_eq_of_uniform_step A hfull (fun T => f (q T)) hzero
  intro T hT
  have hn : (Fintype.card V : Rat) ≠ 0 := by
    have hproper : T.card < Fintype.card V := by
      have hle := Finset.card_le_univ (s := T)
      by_contra hnlt
      have heq : T = Finset.univ := Finset.eq_univ_of_card T (by omega)
      exact hT (heq.symm ▸ hfull)
    exact_mod_cast (Nat.ne_zero_of_lt hproper)
  have hsum := sum_eq_class_counts (fun v => q (absorbingDraw A T v)) f
  simp_rw [hcounts] at hsum
  simp only [absorbingDraw, if_neg hT] at hsum
  rw [hsum]
  have heq := hstep T hT
  field_simp [hn]
  nlinarith [heq]

open MeasureTheory

/-- Verification by first-step equations also establishes the expectation
of the actual hitting time on the infinite i.i.d. sample space. -/
theorem integral_hittingTime_eq_of_uniform_step
    [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (f : Finset V → Rat)
    (hzero : ∀ S, A S → f S = 0)
    (hstep : ∀ S, ¬ A S →
      f S = 1 + (∑ v : V, f (insert v S)) / (Fintype.card V : Rat))
    (S : Finset V) :
    (∫ ω, (unboundedHittingTime A S ω).toReal ∂iidDrawMeasure V) = (f S : Real) := by
  rw [integral_unboundedHittingTime A hfull S,
    recurrenceValue_eq_of_uniform_step A hfull f hzero hstep S]

/-- The infinite-stream probability of a lumped class is a reduced matrix
entry, so the quotient matrices describe the operational sampling process. -/
theorem iidDrawMeasure_real_lumped_frozenStreamState
    [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (A : Finset V → Prop) [DecidablePred A]
    (q : Finset V → C) (counts : C → C → Nat)
    (hcounts : ∀ S c,
      ((Finset.univ : Finset V).filter
        (fun v => q (absorbingDraw A S v) = c)).card = counts (q S) c)
    (t : Nat) (S : Finset V) (c : C) :
    (iidDrawMeasure V).real {ω | q (frozenStreamState A t S ω) = c} =
      (lumpedMatrix (V := V) counts ^ t) (q S) c := by
  classical
  have hmeas : MeasurableSet {ω : Nat → V | q (frozenStreamState A t S ω) = c} := by
    have hm : MeasurableSet {draws : Fin t → V | q (frozenState A t S draws) = c} :=
      (Set.toFinite _).measurableSet
    exact (measurable_streamPrefix t) hm
  rw [← integral_indicator_one hmeas]
  have h := integral_frozenStreamState A t S
    (fun T => if q T = c then (1 : Real) else 0)
  rw [markingMatrix_pow_lumped_mulVec A q counts hcounts t
    (fun d => if d = c then (1 : Real) else 0)] at h
  simpa [Set.indicator, Matrix.mulVec, dotProduct] using h

end ProbMetricDimProof
