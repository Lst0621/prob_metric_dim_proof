import ProbMetricDimProof.PDim.FiniteSampling
import ProbMetricDimProof.PDim.InfiniteSampling

/-!
# Tail sums over words

With replacement, the marked set after `t` uniform draws is the letter set of
a uniform word in `V^t`.  The expected stopping time is therefore the tail sum
`∑ₜ F(t) / nᵗ`, where `F(t)` counts the words of length `t` whose letter set is
not yet absorbing.  The finite partial sums are the uniform finite-horizon
means of `FiniteSampling`, which converge to `pdimClosedForm`.  On the infinite
i.i.d. sample space, `F(t) / nᵗ` is the probability that the marked set after `t`
draws is not absorbing, so `pdim` is the sum of these tail probabilities.
-/

namespace ProbMetricDimProof

open scoped BigOperators
open Filter Topology MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of letters occurring in a word. -/
def letterSet {t : Nat} (w : Fin t → V) : Finset V :=
  Finset.univ.image w

omit [Fintype V] in
@[simp]
theorem mem_letterSet {t : Nat} (w : Fin t → V) (v : V) :
    v ∈ letterSet w ↔ ∃ i, w i = v := by
  simp [letterSet]

omit [Fintype V] in
theorem letterSet_zero (w : Fin 0 → V) : letterSet w = ∅ := by
  ext v
  simp

omit [Fintype V] in
theorem letterSet_cons {t : Nat} (v : V) (w : Fin t → V) :
    letterSet (Fin.cons v w : Fin (t + 1) → V) = insert v (letterSet w) := by
  ext x
  simp only [mem_letterSet, Finset.mem_insert, Fin.exists_fin_succ, Fin.cons_zero,
    Fin.cons_succ]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h

omit [Fintype V] in
theorem letterSet_nonempty {t : Nat} (ht : 1 ≤ t) (w : Fin t → V) :
    (letterSet w).Nonempty :=
  ⟨w ⟨0, ht⟩, (mem_letterSet w _).mpr ⟨_, rfl⟩⟩

/-- `F(t)`: the number of words of length `t` whose letter set is not absorbing. -/
noncomputable def nonAbsorbedWordCount (V : Type*) [Fintype V] [DecidableEq V]
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) : Nat :=
  (Finset.univ.filter fun w : Fin t → V => ¬ A (letterSet w)).card

theorem nonAbsorbedWordCount_zero (A : Finset V → Prop) [DecidablePred A]
    (hempty : ¬ A ∅) : nonAbsorbedWordCount V A 0 = 1 := by
  unfold nonAbsorbedWordCount
  rw [Finset.filter_true_of_mem (fun w _ => by rwa [letterSet_zero])]
  simp

omit [DecidableEq V] in
theorem sum_words_succ {R : Type*} [AddCommMonoid R] (t : Nat) (f : (Fin (t + 1) → V) → R) :
    (∑ w, f w) = ∑ v : V, ∑ w : Fin t → V, f (Fin.cons v w) := by
  calc
    (∑ w, f w) = ∑ p : V × (Fin t → V), f (Fin.cons p.1 p.2) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t + 1) => V)).symm
        _ _ (fun w => congrArg f
          ((Fin.consEquiv (fun _ : Fin (t + 1) => V)).apply_symm_apply w).symm)
    _ = _ := Fintype.sum_prod_type _

/-- Number of non-absorbed length-`i` continuations of the marked set `S`, as a rational. -/
noncomputable def continuationMass (A : Finset V → Prop) [DecidablePred A]
    (S : Finset V) (i : Nat) : Rat :=
  ∑ w : Fin i → V, if A (S ∪ letterSet w) then 0 else 1

/-- The first `t` terms of the tail sum, started from the marked set `S`. -/
noncomputable def wordTailPartial (A : Finset V → Prop) [DecidablePred A]
    (S : Finset V) (t : Nat) : Rat :=
  ∑ i ∈ Finset.range t, continuationMass A S i / (Fintype.card V : Rat) ^ i

theorem continuationMass_zero (A : Finset V → Prop) [DecidablePred A] (S : Finset V) :
    continuationMass A S 0 = if A S then 0 else 1 := by
  simp [continuationMass, letterSet_zero]

theorem continuationMass_succ (A : Finset V → Prop) [DecidablePred A]
    (S : Finset V) (i : Nat) :
    continuationMass A S (i + 1) = ∑ v : V, continuationMass A (insert v S) i := by
  unfold continuationMass
  rw [sum_words_succ]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  rw [letterSet_cons, Finset.union_insert, Finset.insert_union]

theorem continuationMass_absorbing (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (S : Finset V) (hS : A S) (i : Nat) :
    continuationMass A S i = 0 := by
  unfold continuationMass
  apply Finset.sum_eq_zero
  intro w _
  simp [hA Finset.subset_union_left hS]

theorem continuationMass_empty (A : Finset V → Prop) [DecidablePred A] (i : Nat) :
    continuationMass A ∅ i = (nonAbsorbedWordCount V A i : Rat) := by
  unfold continuationMass nonAbsorbedWordCount
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.empty_union]
  split_ifs <;> simp

/-- The finite-horizon mean of the marking algorithm is the partial tail sum over words. -/
theorem truncatedMean_eq_wordTailPartial (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (t : Nat) (S : Finset V) :
    truncatedMean A t S = wordTailPartial A S t := by
  induction t generalizing S with
  | zero => simp [truncatedMean, wordTailPartial]
  | succ t ih =>
    by_cases hS : A S
    · rw [truncatedMean_absorbing A _ S hS]
      unfold wordTailPartial
      symm
      apply Finset.sum_eq_zero
      intro i _
      rw [continuationMass_absorbing A hA S hS, zero_div]
    · simp only [truncatedMean, hS, ↓reduceIte]
      unfold wordTailPartial
      rw [Finset.sum_range_succ', continuationMass_zero]
      simp only [hS, ↓reduceIte]
      simp_rw [continuationMass_succ, pow_succ, ← div_div, Finset.sum_div]
      rw [Finset.sum_comm, ← Finset.sum_div]
      simp_rw [← Finset.sum_div]
      simp only [pow_zero, div_one]
      rw [add_comm]
      congr 2
      apply Finset.sum_congr rfl
      intro v _
      rw [ih (insert v S), wordTailPartial]

/-- The partial tail sums of word counts. -/
theorem truncatedMean_empty_eq_sum_wordCount (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (t : Nat) :
    truncatedMean A t ∅ = ∑ i ∈ Finset.range t,
      (nonAbsorbedWordCount V A i : Rat) / (Fintype.card V : Rat) ^ i := by
  rw [truncatedMean_eq_wordTailPartial A hA, wordTailPartial]
  simp_rw [continuationMass_empty]

/-- Tail-sum formula: `pdim = ∑ₜ F(t) / nᵗ`, where `F(t)` counts the words of length
`t` whose letter set is not absorbing. -/
theorem hasSum_nonAbsorbedWordCount (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (hfull : A (Finset.univ : Finset V)) :
    HasSum (fun t => ((nonAbsorbedWordCount V A t : Rat) : Real) /
        (Fintype.card V : Real) ^ t) (pdimClosedForm V A : Real) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun t => by positivity)]
  have h := tendsto_truncatedMean_pdimClosedForm A hA hfull
  refine h.congr (fun t => ?_)
  rw [truncatedMean_empty_eq_sum_wordCount A hA]
  push_cast
  rfl

omit [Fintype V] [DecidableEq V] in
theorem streamPrefix_succ (t : Nat) (ω : Nat → V) :
    streamPrefix (t + 1) ω = Fin.cons (ω 0) (streamPrefix t (fun i => ω (i + 1))) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

omit [Fintype V] in
/-- After `t` draws the marked set is the starting set together with the letters drawn. -/
theorem markingState_eq_union_letterSet (t : Nat) (S : Finset V) (ω : Nat → V) :
    markingState t S ω = S ∪ letterSet (streamPrefix t ω) := by
  induction t generalizing S ω with
  | zero => simp [markingState, letterSet_zero]
  | succ t ih =>
    rw [markingState, ih, streamPrefix_succ, letterSet_cons, Finset.union_insert,
      Finset.insert_union]

/-- `F(t) / nᵗ` is the probability that the marked set after `t` i.i.d. uniform draws
is not absorbing. -/
theorem iidDrawMeasure_not_absorbed [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (A : Finset V → Prop) [DecidablePred A] (t : Nat) :
    (iidDrawMeasure V {ω | ¬ A (markingState t ∅ ω)}).toReal =
      (nonAbsorbedWordCount V A t : Real) / (Fintype.card V : Real) ^ t := by
  let W := Finset.univ.filter fun w : Fin t → V => ¬ A (letterSet w)
  have hset : {ω : Nat → V | ¬ A (markingState t ∅ ω)} = streamPrefix t ⁻¹' (W : Set _) := by
    ext ω
    simp [W, markingState_eq_union_letterSet]
  rw [hset, ← Measure.map_apply (measurable_streamPrefix t) W.measurableSet,
    iidDrawMeasure_map_prefix, PMF.toMeasure_apply_finset]
  simp_rw [uniformDrawPMF_apply]
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow]
  simp [nonAbsorbedWordCount, W, div_eq_mul_inv]

/-- Tail-probability formula: `pdim = ∑ₜ P(the marked set after t draws is not absorbing)`. -/
theorem hasSum_prob_not_absorbed [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (hfull : A (Finset.univ : Finset V)) :
    HasSum (fun t => (iidDrawMeasure V {ω | ¬ A (markingState t ∅ ω)}).toReal)
      (pdimClosedForm V A : Real) := by
  simp_rw [iidDrawMeasure_not_absorbed]
  simpa only [Rat.cast_natCast] using hasSum_nonAbsorbedWordCount A hA hfull

end ProbMetricDimProof
