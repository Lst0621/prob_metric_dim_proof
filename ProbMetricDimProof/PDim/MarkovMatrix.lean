import ProbMetricDimProof.PDim.InfiniteSampling
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Topology.Instances.Matrix

/-!
# Matrix limits for the subset marking chain

The state space consists of subsets of vertices. Resolving subsets are
absorbing. The transient matrix is indexed by non-resolving subsets, so draws
that resolve the graph leave this matrix. Its powers tend to zero, and the
row sums of its finite geometric series are the truncated hitting-time means.
The full transition matrix converges to a stochastic matrix supported on
absorbing columns. The fundamental matrix is a two-sided inverse of `I-Q`.
-/

namespace ProbMetricDimProof

open scoped BigOperators
open Filter Topology Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One draw, with the chain held fixed after absorption. -/
def absorbingDraw (A : Finset V → Prop) [DecidablePred A] (S : Finset V) (v : V) : Finset V :=
  if A S then S else insert v S

/-- The full absorbing Markov matrix, indexed by the Boolean lattice of subsets. -/
noncomputable def markingMatrix (A : Finset V → Prop) [DecidablePred A] :
    Matrix (Finset V) (Finset V) Real :=
  fun S T => (∑ v : V, if absorbingDraw A S v = T then (1 : Real) else 0) /
    (Fintype.card V : Real)

theorem markingMatrix_mulVec (A : Finset V → Prop) [DecidablePred A]
    (f : Finset V → Real) (S : Finset V) :
    (markingMatrix A *ᵥ f) S =
      (∑ v : V, f (absorbingDraw A S v)) / (Fintype.card V : Real) := by
  classical
  simp only [Matrix.mulVec, dotProduct, markingMatrix, div_mul_eq_mul_div,
    ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  simp

/-- The full matrix has nonnegative entries and each row sums to one. -/
theorem markingMatrix_rowStochastic [Nonempty V]
    (A : Finset V → Prop) [DecidablePred A] :
    markingMatrix A ∈ Matrix.rowStochastic Real (Finset V) := by
  classical
  rw [Matrix.mem_rowStochastic]
  constructor
  · intro S T
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
      (Nat.cast_nonneg _)
  · funext S
    rw [markingMatrix_mulVec]
    simp [Fintype.card_ne_zero]

theorem markingMatrix_absorbing [Nonempty V]
    (A : Finset V → Prop) [DecidablePred A] (S T : Finset V) (hAS : A S) :
    markingMatrix A S T = if S = T then 1 else 0 := by
  classical
  by_cases hST : S = T
  · subst T
    simp [markingMatrix, absorbingDraw, hAS, Fintype.card_ne_zero]
  · simp [markingMatrix, absorbingDraw, hAS, hST]

theorem markingMatrix_diagonal (A : Finset V → Prop) [DecidablePred A]
    (S : Finset V) (hAS : ¬ A S) :
    markingMatrix A S S = (S.card : Real) / (Fintype.card V : Real) := by
  classical
  simp [markingMatrix, absorbingDraw, hAS, Finset.insert_eq_self]

theorem markingMatrix_insert (A : Finset V → Prop) [DecidablePred A]
    (S : Finset V) (hAS : ¬ A S) (v : V) (hv : v ∉ S) :
    markingMatrix A S (insert v S) = 1 / (Fintype.card V : Real) := by
  classical
  have heq (w : V) : (insert w S = insert v S) ↔ w = v := by
    constructor
    · intro h
      have hm : v ∈ insert w S := h.symm ▸ Finset.mem_insert_self v S
      exact ((Finset.mem_insert.mp hm).resolve_right hv).symm
    · rintro rfl
      rfl
  simp [markingMatrix, absorbingDraw, hAS, heq]

/-- All nonzero moves go upward in the subset lattice. -/
theorem markingMatrix_eq_zero_of_not_subset
    (A : Finset V → Prop) [DecidablePred A] (S T : Finset V) (hST : ¬ S ⊆ T) :
    markingMatrix A S T = 0 := by
  have hne (v : V) : absorbingDraw A S v ≠ T := by
    intro heq
    apply hST
    rw [← heq]
    unfold absorbingDraw
    split_ifs
    · exact Finset.Subset.refl S
    · exact Finset.subset_insert v S
  simp [markingMatrix, hne]

theorem markingMatrix_pow_absorbing [Nonempty V]
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S T : Finset V) (hAS : A S) :
    (markingMatrix A ^ t) S T = if S = T then 1 else 0 := by
  classical
  induction t with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [markingMatrix_absorbing A S _ hAS, ite_mul, one_mul, zero_mul]
    simpa using ih

/-- The transient states are precisely the subsets outside the absorbing family. -/
abbrev TransientState (A : Finset V → Prop) := {S : Finset V // ¬ A S}

/-- Uniform sampling with replacement, restricted to transient states. -/
noncomputable def transientMatrix (A : Finset V → Prop) [DecidablePred A] :
    Matrix (TransientState A) (TransientState A) Real :=
  fun S T => (∑ v : V, if insert v S.val = T.val then (1 : Real) else 0) /
    (Fintype.card V : Real)

/-- `Q` is exactly the submatrix of the full chain on non-absorbing states. -/
theorem transientMatrix_eq_submatrix
    (A : Finset V → Prop) [DecidablePred A] :
    transientMatrix A = (markingMatrix A).submatrix Subtype.val Subtype.val := by
  funext S T
  simp [transientMatrix, markingMatrix, absorbingDraw, S.property, Matrix.submatrix]

theorem transientMatrix_diagonal
    (A : Finset V → Prop) [DecidablePred A] (S : TransientState A) :
    transientMatrix A S S = (S.val.card : Real) / (Fintype.card V : Real) := by
  rw [transientMatrix_eq_submatrix]
  exact markingMatrix_diagonal A S.val S.property

/-- Every transient diagonal entry is strictly less than one. -/
theorem transientMatrix_diagonal_lt_one
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : TransientState A) :
    transientMatrix A S S < 1 := by
  have hcard : S.val.card < Fintype.card V := by
    have hle := Finset.card_le_univ (s := S.val)
    by_contra h
    exact S.property ((Finset.eq_univ_of_card S.val (by omega)).symm ▸ hfull)
  rw [transientMatrix_diagonal, div_lt_one (by exact_mod_cast (by omega : 0 < Fintype.card V))]
  exact_mod_cast hcard

theorem transientMatrix_nonneg (A : Finset V → Prop) [DecidablePred A]
    (S T : TransientState A) : 0 ≤ transientMatrix A S T := by
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
    (Nat.cast_nonneg _)

/-- Multiplication by the transient matrix is conditioning on the next draw;
an absorbing destination contributes zero. -/
theorem transientMatrix_mulVec (A : Finset V → Prop) [DecidablePred A]
    (f : TransientState A → Real) (S : TransientState A) :
    (transientMatrix A *ᵥ f) S =
      (∑ v : V, if h : A (insert v S.val) then 0 else f ⟨insert v S.val, h⟩) /
        (Fintype.card V : Real) := by
  classical
  simp only [Matrix.mulVec, dotProduct, transientMatrix, div_mul_eq_mul_div,
    ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : A (insert v S.val)
  · have hne (T : TransientState A) : insert v S.val ≠ T.val := by
      intro heq
      exact T.property (heq ▸ h)
    simp [h, hne]
  · have heq (T : TransientState A) :
        (insert v S.val = T.val) ↔ ((⟨insert v S.val, h⟩ : TransientState A) = T) :=
      by
        rcases T with ⟨T, hT⟩
        constructor
        · intro hST
          cases hST
          rfl
        · intro hST
          exact congrArg Subtype.val hST
    simp_rw [heq]
    simp [h]

/-- A row sum of `Q^t` is the extra expected draw contributed by horizon `t+1`. -/
theorem transientMatrix_pow_row_sum
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S : TransientState A) :
    (transientMatrix A ^ t *ᵥ (1 : TransientState A → Real)) S =
      (truncatedMean A (t + 1) S.val : Real) - (truncatedMean A t S.val : Real) := by
  classical
  induction t generalizing S with
  | zero => simp [truncatedMean, S.property]
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hfun : (transientMatrix A ^ t *ᵥ (1 : TransientState A → Real)) =
        fun T => (truncatedMean A (t + 1) T.val : Real) -
          (truncatedMean A t T.val : Real) := funext ih
    rw [hfun, transientMatrix_mulVec]
    simp only [truncatedMean, S.property, if_false, Rat.cast_add, Rat.cast_one,
      Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
    rw [add_sub_add_left_eq_sub, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    split_ifs with h
    · simp [truncatedMean_absorbing A _ _ h]
    · rfl

theorem transientMatrix_pow_nonneg
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S T : TransientState A) :
    0 ≤ (transientMatrix A ^ t) S T := by
  classical
  induction t generalizing S T with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun U _ => mul_nonneg (ih S U) (transientMatrix_nonneg A U T))

/-- Every power of the transient block is the transient block of the full power. -/
theorem markingMatrix_pow_transient [Nonempty V]
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S T : TransientState A) :
    (markingMatrix A ^ t) S.val T.val = (transientMatrix A ^ t) S T := by
  classical
  induction t generalizing S T with
  | zero => simp [Matrix.one_apply, Subtype.ext_iff]
  | succ t ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    have hfilter :
        (∑ U ∈ (Finset.univ : Finset (Finset V)).filter (fun U => ¬ A U),
          markingMatrix A S.val U * (markingMatrix A ^ t) U T.val) =
        ∑ U : Finset V, markingMatrix A S.val U * (markingMatrix A ^ t) U T.val := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro U hU hnot
      have hAU : A U := by simpa using hnot
      have hne : U ≠ T.val := fun heq => T.property (heq ▸ hAU)
      rw [markingMatrix_pow_absorbing A t U T.val hAU, if_neg hne, mul_zero]
    rw [← hfilter, Finset.sum_subtype (p := fun U : Finset V => ¬ A U) _ (fun U => by simp)]
    apply Finset.sum_congr rfl
    intro U _
    rw [ih U T]
    have hentry := congrArg (fun M : Matrix (TransientState A) (TransientState A) Real => M S U)
      (transientMatrix_eq_submatrix A)
    exact congrArg (fun x => x * (transientMatrix A ^ t) U T) hentry.symm

theorem transientMatrix_pow_le_row_sum
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S T : TransientState A) :
    (transientMatrix A ^ t) S T ≤
      (transientMatrix A ^ t *ᵥ (1 : TransientState A → Real)) S := by
  classical
  change (transientMatrix A ^ t) S T ≤ ∑ U, (transientMatrix A ^ t) S U * 1
  simp only [mul_one]
  exact Finset.single_le_sum (fun U _ => transientMatrix_pow_nonneg A t S U)
    (Finset.mem_univ T)

/-- The transient matrix powers converge to zero, including when the absorbing
family contains every subset (the transient state space is then empty). -/
theorem tendsto_transientMatrix_pow_zero
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) :
    Tendsto (fun t : Nat => transientMatrix A ^ t) atTop (𝓝 0) := by
  classical
  apply tendsto_pi_nhds.mpr
  intro S
  apply tendsto_pi_nhds.mpr
  intro T
  have hmean := tendsto_truncatedMean A hfull S.val
  have hdelta := (hmean.comp (tendsto_add_atTop_nat 1)).sub hmean
  simp only [Function.comp_apply, sub_self] at hdelta
  apply squeeze_zero (fun t => transientMatrix_pow_nonneg A t S T) _ hdelta
  intro t
  rw [← transientMatrix_pow_row_sum A t S]
  exact transientMatrix_pow_le_row_sum A t S T

theorem tendsto_markingMatrix_transient_column [Nonempty V]
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) (T : TransientState A) :
    Tendsto (fun t : Nat => (markingMatrix A ^ t) S T.val) atTop (𝓝 0) := by
  classical
  by_cases hAS : A S
  · have hne : S ≠ T.val := fun heq => T.property (heq ▸ hAS)
    convert tendsto_const_nhds (x := (0 : Real)) using 1
    funext t
    rw [markingMatrix_pow_absorbing A t S T.val hAS, if_neg hne]
  · have hlimit := tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp (tendsto_transientMatrix_pow_zero A hfull) ⟨S, hAS⟩) T
    change Tendsto (fun t : Nat => (transientMatrix A ^ t) ⟨S, hAS⟩ T) atTop (𝓝 (0 : Real))
      at hlimit
    convert hlimit using 1
    funext t
    exact markingMatrix_pow_transient A t ⟨S, hAS⟩ T

/-- Once a particular absorbing state is reached, its accumulated mass can only increase. -/
theorem markingMatrix_pow_absorbing_column_mono [Nonempty V]
    (A : Finset V → Prop) [DecidablePred A] (S T : Finset V) (hAT : A T) :
    Monotone (fun t : Nat => (markingMatrix A ^ t) S T) := by
  classical
  apply monotone_nat_of_le_succ
  intro t
  have hP := markingMatrix_rowStochastic A
  have hpow := (Matrix.rowStochastic Real (Finset V)).pow_mem hP t
  rw [pow_succ, Matrix.mul_apply]
  calc
    (markingMatrix A ^ t) S T = (markingMatrix A ^ t) S T * markingMatrix A T T := by
      rw [markingMatrix_absorbing A T T hAT, if_pos rfl, mul_one]
    _ ≤ _ := Finset.single_le_sum
      (f := fun U => (markingMatrix A ^ t) S U * markingMatrix A U T)
      (fun U _ => mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hpow)
        (Matrix.nonneg_of_mem_rowStochastic hP)) (Finset.mem_univ T)

/-- The limit of the full matrix keeps the absorption probabilities in absorbing
columns, while every transient column vanishes. -/
noncomputable def markingMatrixLimit (A : Finset V → Prop) [DecidablePred A] :
    Matrix (Finset V) (Finset V) Real :=
  fun S T => if A T then ⨆ t : Nat, (markingMatrix A ^ t) S T else 0

/-- The full subset-lattice transition matrix has a limit as the power tends to infinity. -/
theorem tendsto_markingMatrix_pow [Nonempty V]
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) :
    Tendsto (fun t : Nat => markingMatrix A ^ t) atTop (𝓝 (markingMatrixLimit A)) := by
  classical
  apply tendsto_pi_nhds.mpr
  intro S
  apply tendsto_pi_nhds.mpr
  intro T
  by_cases hAT : A T
  · change Tendsto (fun t : Nat => (markingMatrix A ^ t) S T) _
      (𝓝 (if A T then ⨆ t : Nat, (markingMatrix A ^ t) S T else 0))
    rw [if_pos hAT]
    apply tendsto_atTop_ciSup (markingMatrix_pow_absorbing_column_mono A S T hAT)
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact Matrix.le_one_of_mem_rowStochastic
      ((Matrix.rowStochastic Real (Finset V)).pow_mem (markingMatrix_rowStochastic A) t)
  · change Tendsto (fun t : Nat => (markingMatrix A ^ t) S T) _
      (𝓝 (if A T then ⨆ t : Nat, (markingMatrix A ^ t) S T else 0))
    rw [if_neg hAT]
    exact tendsto_markingMatrix_transient_column A hfull S ⟨T, hAT⟩

theorem markingMatrixLimit_rowStochastic [Nonempty V]
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) :
    markingMatrixLimit A ∈ Matrix.rowStochastic Real (Finset V) := by
  classical
  have hentry (S T : Finset V) := tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp (tendsto_markingMatrix_pow A hfull) S) T
  have hpow (t : Nat) :=
    (Matrix.rowStochastic Real (Finset V)).pow_mem (markingMatrix_rowStochastic A) t
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro S T
    exact ge_of_tendsto (hentry S T)
      (Eventually.of_forall (fun t => Matrix.nonneg_of_mem_rowStochastic (hpow t)))
  · intro S
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Finset V))
      (fun T _ => hentry S T)
    simp_rw [Matrix.sum_row_of_mem_rowStochastic (hpow _) S] at hsum
    exact tendsto_nhds_unique hsum tendsto_const_nhds

/-- Finite geometric row sums are the actual finite-sampling expectations. -/
theorem transientMatrix_geometric_row_sum
    (A : Finset V → Prop) [DecidablePred A] (m : Nat) (S : TransientState A) :
    (∑ t ∈ Finset.range m, (transientMatrix A ^ t *ᵥ (1 : TransientState A → Real)) S) =
      (truncatedMean A m S.val : Real) := by
  simp_rw [transientMatrix_pow_row_sum]
  rw [Finset.sum_range_sub (fun t => (truncatedMean A t S.val : Real)) m]
  simp [truncatedMean]

/-- The sum of all transient survival probabilities is the expected hitting time. -/
theorem hasSum_transientMatrix_row_sum
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : TransientState A) :
    HasSum (fun t : Nat => (transientMatrix A ^ t *ᵥ (1 : TransientState A → Real)) S)
      (recurrenceValue A S.val : Real) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun t => ?_) _).mpr
  · simp_rw [transientMatrix_geometric_row_sum]
    simpa only [samplingLimit_eq_recurrenceValue A hfull S.val] using
      tendsto_truncatedMean A hfull S.val
  · change 0 ≤ ∑ T, (transientMatrix A ^ t) S T * 1
    exact Finset.sum_nonneg (fun T _ => mul_nonneg (transientMatrix_pow_nonneg A t S T) zero_le_one)

/-- The matrix geometric series converges, not just its individual terms. -/
theorem summable_transientMatrix_pow
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) :
    Summable (fun t : Nat => transientMatrix A ^ t) := by
  classical
  apply Pi.summable.mpr
  intro S
  apply Pi.summable.mpr
  intro T
  exact Summable.of_nonneg_of_le (fun t => transientMatrix_pow_nonneg A t S T)
    (fun t => transientMatrix_pow_le_row_sum A t S T)
    (hasSum_transientMatrix_row_sum A hfull S).summable

/-- The fundamental matrix `N = I + Q + Q² + ⋯` of the absorbing chain. -/
noncomputable def fundamentalMatrix (A : Finset V → Prop) [DecidablePred A] :
    Matrix (TransientState A) (TransientState A) Real :=
  ∑' t : Nat, transientMatrix A ^ t

theorem fundamentalMatrix_mul_one_sub
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) :
    fundamentalMatrix A * (1 - transientMatrix A) = 1 :=
  (summable_transientMatrix_pow A hfull).tsum_pow_mul_one_sub

theorem one_sub_mul_fundamentalMatrix
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) :
    (1 - transientMatrix A) * fundamentalMatrix A = 1 :=
  (summable_transientMatrix_pow A hfull).one_sub_mul_tsum_pow

/-- The first-step hitting-time recurrence is the matrix equation `(I-Q)h = 1`. -/
theorem recurrenceValue_matrix_equation
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) :
    (1 - transientMatrix A) *ᵥ (fun S : TransientState A => (recurrenceValue A S.val : Real)) = 1 := by
  classical
  funext S
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  change (recurrenceValue A S.val : Real) -
    (transientMatrix A *ᵥ (fun T : TransientState A => (recurrenceValue A T.val : Real))) S = 1
  rw [transientMatrix_mulVec]
  have hstep := congrArg (fun q : Rat => (q : Real))
    ((canonicalHittingRecurrence A).expectedFrom_uniform_step A hfull S.val S.property)
  change (recurrenceValue A S.val : Real) = _ at hstep
  simp only [canonicalHittingRecurrence, Rat.cast_add, Rat.cast_one, Rat.cast_div,
    Rat.cast_sum, Rat.cast_natCast] at hstep
  have hsum : (∑ v : V, if h : A (insert v S.val) then (0 : Real) else
      (recurrenceValue A (insert v S.val) : Real)) =
      ∑ v : V, (recurrenceValue A (insert v S.val) : Real) := by
    apply Finset.sum_congr rfl
    intro v _
    split_ifs with h
    · simp [recurrenceValue_of_absorbing A _ h]
    · rfl
  rw [hsum]
  linarith

/-- Multiplying the fundamental matrix by the ones vector gives the hitting-time
expectation, with no assumed recurrence or matrix invertibility hypothesis. -/
theorem fundamentalMatrix_row_sum
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) :
    fundamentalMatrix A *ᵥ (1 : TransientState A → Real) =
      fun S : TransientState A => (recurrenceValue A S.val : Real) := by
  rw [← recurrenceValue_matrix_equation A hfull, Matrix.mulVec_mulVec,
    fundamentalMatrix_mul_one_sub A hfull, Matrix.one_mulVec]

/-- The transient hitting-time matrix equation has a unique solution. -/
theorem recurrenceValue_matrix_unique
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (f : TransientState A → Real)
    (hf : (1 - transientMatrix A) *ᵥ f = 1) :
    f = fun S : TransientState A => (recurrenceValue A S.val : Real) := by
  have h := congrArg (fun v => fundamentalMatrix A *ᵥ v) hf
  rw [Matrix.mulVec_mulVec, fundamentalMatrix_mul_one_sub A hfull,
    Matrix.one_mulVec, fundamentalMatrix_row_sum A hfull] at h
  exact h

theorem fundamentalMatrix_empty_row_sum
    (A : Finset V → Prop) [DecidablePred A] (hA : UpwardClosed A)
    (hfull : A (Finset.univ : Finset V)) (hempty : ¬ A ∅) :
    (fundamentalMatrix A *ᵥ (1 : TransientState A → Real)) ⟨∅, hempty⟩ =
      (pdimClosedForm V A : Real) := by
  rw [fundamentalMatrix_row_sum A hfull]
  change (recurrenceValue A ∅ : Real) = (pdimClosedForm V A : Real)
  rw [recurrenceValue_empty_eq_pdimClosedForm A hA hfull]

/-- The matrix row-sum formula is also the integral of the actual first hitting
time on the infinite i.i.d. sampling space. -/
theorem integral_hittingTime_eq_fundamentalMatrix [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (S : TransientState A) :
    (∫ ω, (unboundedHittingTime A S.val ω).toReal ∂iidDrawMeasure V) =
      (fundamentalMatrix A *ᵥ (1 : TransientState A → Real)) S := by
  rw [integral_unboundedHittingTime A hfull, fundamentalMatrix_row_sum A hfull]

end ProbMetricDimProof
