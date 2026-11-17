import ProbMetricDimProof.PDim.InfiniteSampling
import ProbMetricDimProof.PDim.PolynomialFormula
import Mathlib.Probability.Moments.Variance

/-!
# Second moments of the marking time

The squared hitting-time recurrence is solved on the subset lattice. Summing
by subset cardinality gives the second-moment profile formula.
-/

namespace ProbMetricDimProof

open scoped BigOperators
open Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Level sum of a function vanishing on absorbing subsets. -/
noncomputable def absorbingLevelSum (A : Finset V → Prop) [DecidablePred A]
    (f : Finset V → Rat) (k : Nat) : Rat :=
  ∑ S ∈ nonResolvingSubsets V A k, f S

theorem absorbingSuccessorSum
    (A : Finset V → Prop) [DecidablePred A] (f : Finset V → Rat)
    (hf : ∀ S, A S → f S = 0) (hA : UpwardClosed A) {k : Nat} :
    (Finset.sum (nonResolvingSubsets V A k) fun S =>
        Finset.sum ((Finset.univ : Finset V).filter fun v : V => v ∉ S) fun v =>
          f (insert v S)) =
      (((k + 1 : Nat) : Rat) * absorbingLevelSum A f (k + 1)) := by
  classical
  let L : Finset (Sigma fun _ : Finset V => V) :=
    (nonResolvingSubsets V A k).sigma fun S =>
      (Finset.univ : Finset V).filter fun v : V => v ∉ S
  let Lgood : Finset (Sigma fun _ : Finset V => V) :=
    L.filter fun x => ¬ A (insert x.2 x.1)
  let R : Finset (Sigma fun _ : Finset V => V) :=
    (nonResolvingSubsets V A (k + 1)).sigma fun T => T
  have hleft :
      (Finset.sum (nonResolvingSubsets V A k) fun S =>
          Finset.sum ((Finset.univ : Finset V).filter fun v : V => v ∉ S) fun v =>
            f (insert v S)) =
        Finset.sum L fun x => f (insert x.2 x.1) := by
    dsimp [L]
    rw [Finset.sum_sigma']
  have hdiscard :
      Finset.sum Lgood (fun x => f (insert x.2 x.1)) =
        Finset.sum L fun x => f (insert x.2 x.1) := by
    dsimp [Lgood]
    apply Finset.sum_filter_of_ne
    intro x hxL hxne
    by_contra hxA
    exact hxne (hf (insert x.2 x.1) hxA)
  have hbij :
      Finset.sum Lgood (fun x => f (insert x.2 x.1)) =
        Finset.sum R fun y => f y.1 := by
    refine Finset.sum_bij'
      (fun x _hx => ⟨insert x.2 x.1, x.2⟩)
      (fun y _hy => ⟨y.1.erase y.2, y.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxL, hxgood⟩
      rcases Finset.mem_sigma.mp hxL with ⟨hxS, hxv⟩
      have hxSprops : x.1.card = k ∧ ¬ A x.1 := by
        simpa [nonResolvingSubsets] using hxS
      have hcardS : x.1.card = k := by
        exact hxSprops.1
      have hxvnot : x.2 ∉ x.1 := by
        simpa using (Finset.mem_filter.mp hxv).2
      have hcard : (insert x.2 x.1).card = k + 1 := by
        rw [Finset.card_insert_of_notMem hxvnot, hcardS]
      dsimp [R]
      rw [Finset.mem_sigma]
      constructor
      · simp [nonResolvingSubsets, hcard, hxgood]
      · simp
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨hyT, hyv⟩
      have hyTprops : y.1.card = k + 1 ∧ ¬ A y.1 := by
        simpa [nonResolvingSubsets] using hyT
      have hcardT : y.1.card = k + 1 := by
        exact hyTprops.1
      have hnAT : ¬ A y.1 := by
        exact hyTprops.2
      have hcardErase : (y.1.erase y.2).card = k := by
        rw [Finset.card_erase_of_mem hyv, hcardT]
        simp
      have hnAErase : ¬ A (y.1.erase y.2) := by
        intro h
        exact hnAT (hA (Finset.erase_subset _ _) h)
      dsimp [Lgood, L]
      rw [Finset.mem_filter, Finset.mem_sigma]
      constructor
      · constructor
        · simp [nonResolvingSubsets, hcardErase, hnAErase]
        · simp
      · simpa [Finset.insert_erase hyv] using hnAT
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxL, _hxgood⟩
      rcases Finset.mem_sigma.mp hxL with ⟨_hxS, hxv⟩
      have hxvnot : x.2 ∉ x.1 := by
        simpa using (Finset.mem_filter.mp hxv).2
      cases x with
      | mk S v =>
          simp [Finset.erase_insert hxvnot]
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨_hyT, hyv⟩
      cases y with
      | mk T v =>
          simpa using Finset.insert_erase hyv
    · intro x hx
      rfl
  have hright :
      Finset.sum R (fun y => f y.1) =
        (((k + 1 : Nat) : Rat) * absorbingLevelSum A f (k + 1)) := by
    calc
      Finset.sum R (fun y => f y.1)
          = Finset.sum (nonResolvingSubsets V A (k + 1)) fun T =>
              Finset.sum T fun _v => f T := by
              dsimp [R]
              rw [Finset.sum_sigma]
      _ = Finset.sum (nonResolvingSubsets V A (k + 1)) fun T =>
              (((k + 1 : Nat) : Rat) * f T) := by
              apply Finset.sum_congr rfl
              intro T hT
              have hTprops : T.card = k + 1 ∧ ¬ A T := by
                simpa [nonResolvingSubsets] using hT
              have hcardT : T.card = k + 1 := by
                exact hTprops.1
              simp [hcardT, nsmul_eq_mul]
      _ = (((k + 1 : Nat) : Rat) * absorbingLevelSum A f (k + 1)) := by
              rw [← Finset.mul_sum]
              rfl
  rw [hleft, ← hdiscard, hbij, hright]


/-- Rational solution of the squared hitting-time recurrence. -/
noncomputable def secondMomentValue (A : Finset V → Prop) [DecidablePred A]
    (S : Finset V) : Rat :=
  if A S then 0 else
    couponWeight (Fintype.card V) S.card * (2 * recurrenceValue A S - 1) +
      (∑ v : {v : V // v ∉ S}, secondMomentValue A (insert v.val S)) /
        ((Fintype.card V - S.card : Nat) : Rat)
termination_by Fintype.card V - S.card
decreasing_by
  have hcard := Finset.card_le_univ (s := insert v.val S)
  rw [Finset.card_insert_of_notMem v.property] at hcard
  rw [Finset.card_insert_of_notMem v.property]
  omega

theorem secondMomentValue_absorbing
    (A : Finset V → Prop) [DecidablePred A] (S : Finset V) (h : A S) :
    secondMomentValue A S = 0 := by
  rw [secondMomentValue, if_pos h]

theorem secondMomentValue_step
    (A : Finset V → Prop) [DecidablePred A] (S : Finset V) (h : ¬ A S) :
    secondMomentValue A S =
      couponWeight (Fintype.card V) S.card * (2 * recurrenceValue A S - 1) +
        (∑ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ S),
          secondMomentValue A (insert v S)) / ((Fintype.card V - S.card : Nat) : Rat) := by
  rw [secondMomentValue, if_neg h]
  congr 2
  exact (Finset.sum_subtype ((Finset.univ : Finset V).filter (fun v => v ∉ S))
    (fun v => by simp) (fun v => secondMomentValue A (insert v S))).symm

omit [DecidableEq V] in
private theorem secondMoment_card_lt
    (A : Finset V → Prop) (hfull : A (Finset.univ : Finset V))
    (S : Finset V) (h : ¬ A S) : S.card < Fintype.card V := by
  have hle := Finset.card_le_univ (s := S)
  by_contra hnlt
  have hS : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
  exact h (hS.symm ▸ hfull)

theorem secondMomentValue_uniform_step
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) (h : ¬ A S) :
    secondMomentValue A S = 2 * recurrenceValue A S - 1 +
      (∑ v : V, secondMomentValue A (insert v S)) / (Fintype.card V : Rat) := by
  have hproper := secondMoment_card_lt A hfull S h
  have hn : (Fintype.card V : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_zero_of_lt hproper)
  have hd : ((Fintype.card V - S.card : Nat) : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.sub_pos_of_lt hproper))
  have hrec := secondMomentValue_step A S h
  rw [sum_insert_partition]
  unfold couponWeight at hrec
  rw [Nat.cast_sub (Nat.le_of_lt hproper)] at hd hrec
  field_simp [hn, hd] at hrec ⊢
  nlinarith [hrec]

theorem secondMomentValue_uniform_step_positive
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) (h : ¬ A S) :
    secondMomentValue A S = 1 +
      2 * (∑ v : V, recurrenceValue A (insert v S)) / (Fintype.card V : Rat) +
      (∑ v : V, secondMomentValue A (insert v S)) / (Fintype.card V : Rat) := by
  have hfirst := (canonicalHittingRecurrence A).expectedFrom_uniform_step A hfull S h
  dsimp only [canonicalHittingRecurrence] at hfirst
  rw [secondMomentValue_uniform_step A hfull S h, hfirst]
  ring

theorem secondMomentValue_nonneg
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) :
    0 ≤ secondMomentValue A S := by
  induction hcard : Fintype.card V - S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    by_cases hAS : A S
    · rw [secondMomentValue_absorbing A S hAS]
    · have hproper := secondMoment_card_lt A hfull S hAS
      have hfirst := (canonicalHittingRecurrence A).expectedFrom_uniform_step A hfull S hAS
      change recurrenceValue A S = _ at hfirst
      have hf : 1 ≤ recurrenceValue A S := by
        rw [hfirst]
        exact le_add_of_nonneg_right (div_nonneg
          (Finset.sum_nonneg (fun v _ => recurrenceValue_nonneg A (insert v S)))
          (Nat.cast_nonneg _))
      rw [secondMomentValue_step A S hAS]
      apply add_nonneg
      · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith)
      · apply div_nonneg _ (Nat.cast_nonneg _)
        apply Finset.sum_nonneg
        intro v hv
        have hvnot := (Finset.mem_filter.mp hv).2
        apply ih _ _ (insert v S) rfl
        have hle := Finset.card_le_univ (s := insert v S)
        rw [Finset.card_insert_of_notMem hvnot] at hle ⊢
        omega

theorem absorbingLevelSum_zero (A : Finset V → Prop) [DecidablePred A]
    (f : Finset V → Rat) (hempty : ¬ A (∅ : Finset V)) :
    absorbingLevelSum A f 0 = f ∅ := by
  simp [absorbingLevelSum, nonResolvingSubsets, Finset.filter_singleton, hempty]

theorem absorbingLevelSum_card (A : Finset V → Prop) [DecidablePred A]
    (f : Finset V → Rat) (hfull : A (Finset.univ : Finset V)) :
    absorbingLevelSum A f (Fintype.card V) = 0 := by
  simp [absorbingLevelSum, nonResolvingSubsets, ← Finset.card_univ,
    Finset.filter_singleton, hfull]

theorem secondMomentValue_level_step
    (A : Finset V → Prop) [DecidablePred A] (hA : UpwardClosed A) (k : Nat) :
    absorbingLevelSum A (secondMomentValue A) k =
      couponWeight (Fintype.card V) k *
        (2 * absorbingLevelSum A (recurrenceValue A) k - (nonResolvingCount V A k : Rat)) +
      ((k + 1 : Nat) : Rat) / ((Fintype.card V - k : Nat) : Rat) *
        absorbingLevelSum A (secondMomentValue A) (k + 1) := by
  have hpoint (S : Finset V) (hS : S ∈ nonResolvingSubsets V A k) :
      secondMomentValue A S = couponWeight (Fintype.card V) k * (2 * recurrenceValue A S - 1) +
        (∑ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ S),
          secondMomentValue A (insert v S)) / ((Fintype.card V - k : Nat) : Rat) := by
    have hprops : S.card = k ∧ ¬ A S := by simpa [nonResolvingSubsets] using hS
    simpa [hprops.1] using secondMomentValue_step A S hprops.2
  unfold absorbingLevelSum
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.sum_div]
  rw [absorbingSuccessorSum A (secondMomentValue A) (secondMomentValue_absorbing A) hA]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  unfold absorbingLevelSum nonResolvingCount
  ring

/-- Expected elapsed draws before entering cardinality level `k`. -/
noncomputable def secondMomentElapsed (n k : Nat) : Rat :=
  ∑ i ∈ Finset.range k, couponWeight n i

theorem secondMomentElapsed_succ (n k : Nat) :
    secondMomentElapsed n (k + 1) = secondMomentElapsed n k + couponWeight n k := by
  exact Finset.sum_range_succ _ _

theorem secondMomentElapsed_eq_harmonic {n k : Nat} (hk : k ≤ n) :
    secondMomentElapsed n k = (n : Rat) * (harmonic n - harmonic (n - k)) := by
  induction k with
  | zero => simp [secondMomentElapsed]
  | succ k ih =>
    have hkn : k < n := by omega
    have hrec : harmonic (n - k) =
        harmonic (n - (k + 1)) + (((n - k : Nat) : Rat))⁻¹ := by
      have hnk : n - k = n - (k + 1) + 1 := by omega
      rw [hnk, harmonic_succ]
    rw [secondMomentElapsed_succ, ih (by omega), couponWeight, hrec]
    ring

/-- The coefficient multiplying the non-resolving proportion in Proposition 3.5. -/
noncomputable def secondMomentWeight (n k : Nat) : Rat :=
  (n : Rat) * (n + k : Nat) / ((n - k : Nat) : Rat) ^ 2 +
    2 * (n : Rat) ^ 2 / ((n - k : Nat) : Rat) * (harmonic n - harmonic (n - k))

theorem secondMomentWeight_eq {n k : Nat} (hk : k < n) :
    secondMomentWeight n k =
      couponWeight n k * (2 * secondMomentElapsed n k + 2 * couponWeight n k - 1) := by
  have hd : ((n - k : Nat) : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.sub_pos_of_lt hk))
  rw [secondMomentElapsed_eq_harmonic (Nat.le_of_lt hk)]
  unfold secondMomentWeight couponWeight
  rw [Nat.cast_sub (Nat.le_of_lt hk)] at hd ⊢
  push_cast
  field_simp [hd]
  ring

/-- The paper's second-moment profile sum. -/
noncomputable def secondMomentClosedForm (V : Type*) [Fintype V] [DecidableEq V]
    (A : Finset V → Prop) [DecidablePred A] : Rat :=
  ∑ k ∈ Finset.range (Fintype.card V),
    (nonResolvingCount V A k : Rat) / (Nat.choose (Fintype.card V) k : Rat) *
      secondMomentWeight (Fintype.card V) k

private theorem normalizeMomentLevelStep {n k : Nat} (hk : k < n) (x y c : Rat)
    (h : x = c + ((k + 1 : Nat) : Rat) / ((n - k : Nat) : Rat) * y) :
    x / (Nat.choose n k : Rat) =
      c / (Nat.choose n k : Rat) + y / (Nat.choose n (k + 1) : Rat) := by
  rw [h, add_div]
  congr 1
  calc
    (((k + 1 : Nat) : Rat) / ((n - k : Nat) : Rat) * y) / (Nat.choose n k : Rat) =
        y * ((((k + 1 : Nat) : Rat) / ((n - k : Nat) : Rat)) /
          (Nat.choose n k : Rat)) := by ring
    _ = y * (1 / (Nat.choose n (k + 1) : Rat)) := by rw [choose_ratio hk]
    _ = _ := by ring

/-- The squared hitting-time recurrence has exactly the profile value in the
paper.  This statement is algebraic; a separate theorem below identifies it
with the actual squared stopping-time integral. -/
theorem secondMomentValue_empty_eq_closedForm
    (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (hfull : A (Finset.univ : Finset V)) :
    secondMomentValue A ∅ = secondMomentClosedForm V A := by
  by_cases hempty : A (∅ : Finset V)
  · rw [secondMomentValue_absorbing A ∅ hempty]
    have hall : ∀ S : Finset V, A S := fun S => hA (Finset.empty_subset S) hempty
    simp [secondMomentClosedForm, nonResolvingCount, nonResolvingSubsets, hall]
  · let n := Fintype.card V
    let C : Nat → Rat := fun k => (Nat.choose n k : Rat)
    let F : Nat → Rat := absorbingLevelSum A (recurrenceValue A)
    let G : Nat → Rat := absorbingLevelSum A (secondMomentValue A)
    let a : Nat → Rat := fun k => (nonResolvingCount V A k : Rat) / C k
    let Y : Nat → Rat := fun k => G k / C k + 2 * secondMomentElapsed n k * (F k / C k)
    have hF (k : Nat) (hk : k < n) :
        F k / C k = couponWeight n k * a k + F (k + 1) / C (k + 1) := by
      have hrec := (canonicalHittingRecurrence A).levelSum_recurrence A hA hfull hk
      change F k = couponWeight n k * (nonResolvingCount V A k : Rat) +
        ((k + 1 : Nat) : Rat) / ((n - k : Nat) : Rat) * F (k + 1) at hrec
      have hnorm := normalizeMomentLevelStep hk _ _ _ hrec
      dsimp only [a, C]
      convert hnorm using 1
      ring
    have hG (k : Nat) (hk : k < n) :
        G k / C k = couponWeight n k * (2 * (F k / C k) - a k) +
          G (k + 1) / C (k + 1) := by
      have hrec := secondMomentValue_level_step A hA k
      change G k = couponWeight n k * (2 * F k - (nonResolvingCount V A k : Rat)) +
        ((k + 1 : Nat) : Rat) / ((n - k : Nat) : Rat) * G (k + 1) at hrec
      have hnorm := normalizeMomentLevelStep hk _ _ _ hrec
      dsimp only [a, C]
      convert hnorm using 1
      ring
    have hstep (k : Nat) (hk : k < n) :
        Y k = a k * secondMomentWeight n k + Y (k + 1) := by
      dsimp only [Y]
      rw [hG k hk, hF k hk, secondMomentElapsed_succ, secondMomentWeight_eq hk]
      ring
    have hend : Y n = 0 := by
      dsimp only [Y, G, F]
      rw [absorbingLevelSum_card A _ hfull, absorbingLevelSum_card A _ hfull]
      simp
    have ht := finite_telescope n Y (fun k => a k * secondMomentWeight n k) hstep hend
    dsimp only [Y, G, F, C, a, n] at ht
    rw [absorbingLevelSum_zero A _ hempty] at ht
    simpa [secondMomentClosedForm, secondMomentElapsed] using ht

/-- The uniform finite-horizon second moment. -/
noncomputable def truncatedSecondMean (A : Finset V → Prop) [DecidablePred A] :
    Nat → Finset V → Rat
  | 0, _ => 0
  | t + 1, S => if A S then 0 else
      1 + 2 * (∑ v : V, truncatedMean A t (insert v S)) / (Fintype.card V : Rat) +
        (∑ v : V, truncatedSecondMean A t (insert v S)) / (Fintype.card V : Rat)

theorem truncatedSecondMean_absorbing (A : Finset V → Prop) [DecidablePred A]
    (t : Nat) (S : Finset V) (h : A S) : truncatedSecondMean A t S = 0 := by
  cases t <;> simp [truncatedSecondMean, h]

omit [DecidableEq V] in
private theorem second_sum_draws_succ (t : Nat) (f : (Fin (t + 1) → V) → Rat) :
    (∑ draws, f draws) = ∑ v : V, ∑ tail : Fin t → V, f (Fin.cons v tail) := by
  calc
    (∑ draws, f draws) =
        ∑ p : V × (Fin t → V), f (Fin.cons p.1 p.2) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t + 1) => V)).symm
        _ _ (fun draws => congrArg f
          ((Fin.consEquiv (fun _ : Fin (t + 1) => V)).apply_symm_apply draws).symm)
    _ = _ := Fintype.sum_prod_type _

/-- The second-moment recursion is the actual average of squared operational
marking times over all uniformly sampled draw strings. -/
theorem truncatedSecondMean_eq_uniform_average [Nonempty V]
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S : Finset V) :
    truncatedSecondMean A t S =
      (∑ draws : Fin t → V, (truncatedTime A t S draws : Rat) ^ 2) /
        (Fintype.card V : Rat) ^ t := by
  have hn : (Fintype.card V : Rat) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  induction t generalizing S with
  | zero => simp [truncatedSecondMean, truncatedTime]
  | succ t ih =>
    rw [second_sum_draws_succ]
    by_cases hAS : A S
    · simp [truncatedSecondMean, truncatedTime, hAS]
    · simp only [truncatedSecondMean, hAS, if_false, truncatedTime, Fin.cons_zero,
        Fin.cons_succ, Nat.cast_add, Nat.cast_one]
      have hsq (r : Rat) : (1 + r) ^ 2 = 1 + 2 * r + r ^ 2 := by ring
      simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        truncatedMean_eq_uniform_average, ih]
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_one]
      simp_rw [← Finset.sum_div]
      rw [pow_succ]
      field_simp [hn]

theorem truncatedSecondMean_nonneg (A : Finset V → Prop) [DecidablePred A]
    (t : Nat) (S : Finset V) : 0 ≤ truncatedSecondMean A t S := by
  induction t generalizing S with
  | zero => exact le_rfl
  | succ t ih =>
    rw [truncatedSecondMean]
    split_ifs
    · exact le_rfl
    · apply add_nonneg
      · exact add_nonneg (by norm_num) (div_nonneg
          (mul_nonneg (by norm_num)
            (Finset.sum_nonneg (fun v _ => truncatedMean_nonneg A t (insert v S))))
          (Nat.cast_nonneg _))
      · exact div_nonneg (Finset.sum_nonneg (fun v _ => ih (insert v S))) (Nat.cast_nonneg _)

theorem truncatedSecondMean_mono (A : Finset V → Prop) [DecidablePred A] (S : Finset V) :
    Monotone (fun t => truncatedSecondMean A t S) := by
  apply monotone_nat_of_le_succ
  intro t
  induction t generalizing S with
  | zero => exact truncatedSecondMean_nonneg A 1 S
  | succ t ih =>
    rw [truncatedSecondMean, truncatedSecondMean]
    split_ifs
    · exact le_rfl
    · apply add_le_add
      · apply add_le_add le_rfl
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum (fun v _ => truncatedMean_mono A (insert v S) (Nat.le_succ t))
      · exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum (fun v _ => ih (insert v S))) (Nat.cast_nonneg _)

theorem truncatedSecondMean_le_secondMomentValue
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (t : Nat) (S : Finset V) :
    truncatedSecondMean A t S ≤ secondMomentValue A S := by
  induction t generalizing S with
  | zero => exact secondMomentValue_nonneg A hfull S
  | succ t ih =>
    rw [truncatedSecondMean]
    split_ifs with hAS
    · exact le_of_eq (secondMomentValue_absorbing A S hAS).symm
    · rw [secondMomentValue_uniform_step_positive A hfull S hAS]
      apply add_le_add
      · apply add_le_add le_rfl
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum (fun v _ => truncatedMean_le_recurrenceValue A hfull t (insert v S))
      · exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum (fun v _ => ih (insert v S))) (Nat.cast_nonneg _)

/-- Increasing limit of the uniformly averaged squared capped times. -/
noncomputable def samplingSecondLimit (A : Finset V → Prop) [DecidablePred A]
    (S : Finset V) : Real :=
  ⨆ t : Nat, (truncatedSecondMean A t S : Real)

theorem tendsto_truncatedSecondMean
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) :
    Tendsto (fun t => (truncatedSecondMean A t S : Real)) atTop (𝓝 (samplingSecondLimit A S)) := by
  apply tendsto_atTop_ciSup
  · intro i j hij
    change (truncatedSecondMean A i S : Real) ≤ (truncatedSecondMean A j S : Real)
    exact_mod_cast truncatedSecondMean_mono A S hij
  · refine ⟨(secondMomentValue A S : Real), ?_⟩
    rintro _ ⟨t, rfl⟩
    change (truncatedSecondMean A t S : Real) ≤ (secondMomentValue A S : Real)
    exact_mod_cast truncatedSecondMean_le_secondMomentValue A hfull t S

theorem samplingSecondLimit_absorbing (A : Finset V → Prop) [DecidablePred A]
    (S : Finset V) (hAS : A S) : samplingSecondLimit A S = 0 := by
  simp [samplingSecondLimit, truncatedSecondMean_absorbing A _ S hAS]

theorem samplingSecondLimit_uniform_step
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) (hAS : ¬ A S) :
    samplingSecondLimit A S = 1 +
      2 * (∑ v : V, (recurrenceValue A (insert v S) : Real)) / (Fintype.card V : Real) +
      (∑ v : V, samplingSecondLimit A (insert v S)) / (Fintype.card V : Real) := by
  have hshift := (tendsto_truncatedSecondMean A hfull S).comp (tendsto_add_atTop_nat 1)
  have hsumFirst := tendsto_finsetSum (Finset.univ : Finset V)
    (fun v _ => tendsto_truncatedMean A hfull (insert v S))
  simp_rw [samplingLimit_eq_recurrenceValue A hfull] at hsumFirst
  have hsumSecond := tendsto_finsetSum (Finset.univ : Finset V)
    (fun v _ => tendsto_truncatedSecondMean A hfull (insert v S))
  have hnext := ((tendsto_const_nhds (x := (1 : Real))).add
    ((tendsto_const_nhds (x := (2 : Real))).mul hsumFirst |>.div_const (Fintype.card V : Real))).add
      (hsumSecond.div_const (Fintype.card V : Real))
  apply tendsto_nhds_unique hshift
  convert hnext using 1
  ext t
  simp [truncatedSecondMean, hAS]

/-- The finite second moments converge to the constructed squared-time recurrence. -/
theorem samplingSecondLimit_eq_secondMomentValue
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) :
    samplingSecondLimit A S = (secondMomentValue A S : Real) := by
  induction h : Fintype.card V - S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    by_cases hAS : A S
    · rw [samplingSecondLimit_absorbing A S hAS, secondMomentValue_absorbing A S hAS]
      simp
    · have hproper := secondMoment_card_lt A hfull S hAS
      have hsum :
          (∑ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ S),
            samplingSecondLimit A (insert v S)) =
          ∑ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ S),
            (secondMomentValue A (insert v S) : Real) := by
        apply Finset.sum_congr rfl
        intro v hv
        have hvnot := (Finset.mem_filter.mp hv).2
        have hlt : Fintype.card V - (insert v S).card < m := by
          have hle := Finset.card_le_univ (s := insert v S)
          rw [Finset.card_insert_of_notMem hvnot] at hle ⊢
          omega
        exact ih _ hlt (insert v S) rfl
      have hL := samplingSecondLimit_uniform_step A hfull S hAS
      have hQ := congrArg (fun q : Rat => (q : Real))
        (secondMomentValue_uniform_step_positive A hfull S hAS)
      simp only [Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_sum, Rat.cast_natCast] at hQ
      rw [sum_insert_partition, hsum] at hL
      rw [sum_insert_partition (fun T => (secondMomentValue A T : Real)) S] at hQ
      have hn : (Fintype.card V : Real) ≠ 0 := by
        exact_mod_cast (Nat.ne_zero_of_lt hproper)
      have hpos : (S.card : Real) < Fintype.card V := by exact_mod_cast hproper
      field_simp [hn] at hL hQ
      nlinarith

open MeasureTheory
open scoped ENNReal

variable [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]

theorem integral_truncatedTime_sq
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S : Finset V) :
    (∫ draws, (truncatedTime A t S draws : Real) ^ 2 ∂(uniformDrawPMF V t).toMeasure) =
      (truncatedSecondMean A t S : Real) := by
  rw [uniformDrawPMF, integral_uniformFinitePMF]
  have h := congrArg (fun q : Rat => (q : Real))
    (truncatedSecondMean_eq_uniform_average A t S)
  simpa [Fintype.card_fun] using h.symm

theorem integral_cappedTime_sq
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S : Finset V) :
    (∫ ω, (cappedTime A t S ω : Real) ^ 2 ∂iidDrawMeasure V) =
      (truncatedSecondMean A t S : Real) := by
  rw [← integral_truncatedTime_sq A t S, ← iidDrawMeasure_map_prefix t]
  exact (integral_map (measurable_streamPrefix t).aemeasurable
    (measurable_of_finite
      (fun draws => (truncatedTime A t S draws : Real) ^ 2)).aestronglyMeasurable).symm

theorem integrable_cappedTime_sq
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S : Finset V) :
    Integrable (fun ω : Nat → V => (cappedTime A t S ω : Real) ^ 2) (iidDrawMeasure V) := by
  have hm : Measurable (fun ω : Nat → V => (cappedTime A t S ω : Real)) :=
    (measurable_of_countable (fun n : Nat => (n : Real))).comp (measurable_cappedTime A t S)
  apply Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable ((t : Real) ^ 2)
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have ht : (cappedTime A t S ω : Real) ≤ t := by
    exact_mod_cast cappedTime_le_horizon A t S ω
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2

theorem lintegral_cappedTime_sq
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S : Finset V) :
    (∫⁻ ω, (cappedTime A t S ω : ENNReal) ^ 2 ∂iidDrawMeasure V) =
      ENNReal.ofReal (truncatedSecondMean A t S : Real) := by
  have h := ofReal_integral_eq_lintegral_ofReal (integrable_cappedTime_sq A t S)
    (ae_of_all _ (fun ω => sq_nonneg (cappedTime A t S ω : Real)))
  rw [integral_cappedTime_sq] at h
  simpa only [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using h.symm

omit [Fintype V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem unboundedHittingTime_sq_eq_iSup
    (A : Finset V → Prop) [DecidablePred A] (S : Finset V) (ω : Nat → V) :
    unboundedHittingTime A S ω ^ 2 = ⨆ t : Nat, (cappedTime A t S ω : ENNReal) ^ 2 := by
  have hmono : Monotone (fun t : Nat => (cappedTime A t S ω : ENNReal)) := by
    intro i j hij
    change (cappedTime A i S ω : ENNReal) ≤ (cappedTime A j S ω : ENNReal)
    exact_mod_cast cappedTime_mono A S ω hij
  have hmonoSq : Monotone (fun t : Nat => (cappedTime A t S ω : ENNReal) ^ 2) := by
    intro i j hij
    exact pow_le_pow_left' (hmono hij) 2
  have hlim := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp (tendsto_atTop_iSup hmono)
  exact tendsto_nhds_unique hlim (tendsto_atTop_iSup hmonoSq)

/-- The actual unbounded squared hitting time has finite integral equal to the
constructed second-moment recurrence. -/
theorem lintegral_unboundedHittingTime_sq
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) :
    (∫⁻ ω, unboundedHittingTime A S ω ^ 2 ∂iidDrawMeasure V) =
      ENNReal.ofReal (secondMomentValue A S : Real) := by
  have hmono : Monotone
      (fun t : Nat => fun ω : Nat → V => (cappedTime A t S ω : ENNReal) ^ 2) := by
    intro i j hij ω
    apply pow_le_pow_left'
    exact_mod_cast cappedTime_mono A S ω hij
  simp_rw [unboundedHittingTime_sq_eq_iSup]
  rw [lintegral_iSup (fun t => (measurable_cappedTime_ennreal A t S).pow_const 2) hmono]
  simp_rw [lintegral_cappedTime_sq]
  have hlimit := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_truncatedSecondMean A hfull S)
  have hmono' : Monotone (fun t => ENNReal.ofReal (truncatedSecondMean A t S : Real)) := by
    intro i j hij
    apply ENNReal.ofReal_le_ofReal
    exact_mod_cast truncatedSecondMean_mono A S hij
  have heq := tendsto_nhds_unique (tendsto_atTop_iSup hmono') hlimit
  rwa [samplingSecondLimit_eq_secondMomentValue A hfull S] at heq

theorem integrable_unboundedHittingTime_sq
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) :
    Integrable (fun ω => (unboundedHittingTime A S ω).toReal ^ 2) (iidDrawMeasure V) := by
  have h := integrable_toReal_of_lintegral_ne_top
    ((measurable_unboundedHittingTime A S).pow_const 2).aemeasurable
    (by rw [lintegral_unboundedHittingTime_sq A hfull S]; exact ENNReal.ofReal_ne_top)
  simpa only [ENNReal.toReal_pow] using h

theorem integral_unboundedHittingTime_sq
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) :
    (∫ ω, (unboundedHittingTime A S ω).toReal ^ 2 ∂iidDrawMeasure V) =
      (secondMomentValue A S : Real) := by
  have hfinite : ∀ᵐ ω ∂iidDrawMeasure V, unboundedHittingTime A S ω ^ 2 < ⊤ := by
    filter_upwards [unboundedHittingTime_ae_finite A hfull S] with ω hω
    exact ENNReal.pow_lt_top hω
  have h := integral_toReal ((measurable_unboundedHittingTime A S).pow_const 2).aemeasurable hfinite
  simp only [ENNReal.toReal_pow] at h
  rw [h, lintegral_unboundedHittingTime_sq A hfull S,
    ENNReal.toReal_ofReal (by exact_mod_cast secondMomentValue_nonneg A hfull S)]

/-- Proposition 3.5, the second-moment formula for the actual first hitting
time of the infinite independent uniform marking process. -/
theorem integral_hittingTime_sq_eq_secondMomentClosedForm
    (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (hfull : A (Finset.univ : Finset V)) :
    (∫ ω, (unboundedHittingTime A ∅ ω).toReal ^ 2 ∂iidDrawMeasure V) =
      (secondMomentClosedForm V A : Real) := by
  rw [integral_unboundedHittingTime_sq A hfull ∅,
    secondMomentValue_empty_eq_closedForm A hA hfull]

theorem hittingTime_memLp_two
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) :
    MemLp (fun ω => (unboundedHittingTime A S ω).toReal) 2 (iidDrawMeasure V) :=
  (memLp_two_iff_integrable_sq
    (integrable_unboundedHittingTime A hfull S).aestronglyMeasurable).mpr
      (integrable_unboundedHittingTime_sq A hfull S)

/-- The variance identity of Proposition 3.5, with the genuine probability-space
variance and both moments evaluated by non-resolving profiles. -/
theorem variance_hittingTime_eq_profile
    (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (hfull : A (Finset.univ : Finset V)) :
    ProbabilityTheory.variance (fun ω => (unboundedHittingTime A ∅ ω).toReal) (iidDrawMeasure V) =
      (secondMomentClosedForm V A : Real) - (pdimClosedForm V A : Real) ^ 2 := by
  rw [ProbabilityTheory.variance_eq_sub (hittingTime_memLp_two A hfull ∅)]
  change (∫ ω, (unboundedHittingTime A ∅ ω).toReal ^ 2 ∂iidDrawMeasure V) -
      (∫ ω, (unboundedHittingTime A ∅ ω).toReal ∂iidDrawMeasure V) ^ 2 = _
  rw [integral_hittingTime_sq_eq_secondMomentClosedForm A hA hfull,
    integral_hittingTime_eq_pdimClosedForm A hA hfull]

end ProbMetricDimProof
