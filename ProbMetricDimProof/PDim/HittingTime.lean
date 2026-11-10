import ProbMetricDimProof.PDim.SamplingProbability

/-!
# The unbounded marking time on infinite draw sequences

The stopping time is the supremum of the capped operational marking times.
It is the first absorption index when absorption occurs, and infinity when it
never occurs. These are pathwise statements and assume no probability law.
-/

namespace ProbMetricDimProof

variable {V : Type*} [DecidableEq V]

def streamPrefix (t : Nat) (ω : Nat → V) : Fin t → V := fun i => ω i.val

def cappedTime (A : Finset V → Prop) [DecidablePred A]
    (t : Nat) (S : Finset V) (ω : Nat → V) : Nat :=
  truncatedTime A t S (streamPrefix t ω)

theorem cappedTime_succ (A : Finset V → Prop) [DecidablePred A]
    (t : Nat) (S : Finset V) (ω : Nat → V) :
    cappedTime A (t + 1) S ω = if A S then 0 else
      1 + cappedTime A t (insert (ω 0) S) (fun i => ω (i + 1)) := rfl

theorem cappedTime_le_horizon (A : Finset V → Prop) [DecidablePred A]
    (t : Nat) (S : Finset V) (ω : Nat → V) : cappedTime A t S ω ≤ t := by
  induction t generalizing S ω with
  | zero => exact le_rfl
  | succ t ih =>
    rw [cappedTime_succ]
    split_ifs
    · exact Nat.zero_le _
    · have h := ih (insert (ω 0) S) (fun i => ω (i + 1))
      omega

theorem cappedTime_mono (A : Finset V → Prop) [DecidablePred A]
    (S : Finset V) (ω : Nat → V) : Monotone (fun t => cappedTime A t S ω) := by
  apply monotone_nat_of_le_succ
  intro t
  induction t generalizing S ω with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [cappedTime_succ, cappedTime_succ]
    split_ifs
    · exact le_rfl
    · exact Nat.add_le_add_left (ih (insert (ω 0) S) (fun i => ω (i + 1))) 1

/-- The marked state after consuming the first `t` entries of the stream. -/
def markingState : Nat → Finset V → (Nat → V) → Finset V
  | 0, S, _ => S
  | t + 1, S, ω => markingState t (insert (ω 0) S) (fun i => ω (i + 1))

theorem cappedTime_eq_min_of_first_hit
    (A : Finset V → Prop) [DecidablePred A] (k : Nat) (S : Finset V) (ω : Nat → V)
    (hhit : A (markingState k S ω))
    (hbefore : ∀ j, j < k → ¬ A (markingState j S ω)) (t : Nat) :
    cappedTime A t S ω = min t k := by
  induction k generalizing S ω t with
  | zero =>
    have hAS : A S := hhit
    cases t <;> simp [cappedTime, truncatedTime, hAS]
  | succ k ih =>
    have hnot : ¬ A S := hbefore 0 (Nat.zero_lt_succ k)
    cases t with
    | zero => rfl
    | succ t =>
      rw [cappedTime_succ, if_neg hnot]
      have htail : cappedTime A t (insert (ω 0) S) (fun i => ω (i + 1)) = min t k :=
        ih (insert (ω 0) S) (fun i => ω (i + 1)) hhit
          (fun j hj => hbefore (j + 1) (Nat.succ_lt_succ hj)) t
      rw [htail]
      omega

theorem cappedTime_eq_horizon_of_no_hit
    (A : Finset V → Prop) [DecidablePred A] (t : Nat) (S : Finset V) (ω : Nat → V)
    (hno : ∀ j, ¬ A (markingState j S ω)) : cappedTime A t S ω = t := by
  induction t generalizing S ω with
  | zero => rfl
  | succ t ih =>
    have hnot : ¬ A S := hno 0
    rw [cappedTime_succ, if_neg hnot]
    rw [ih (insert (ω 0) S) (fun i => ω (i + 1)) (fun j => hno (j + 1))]
    omega

/-- The first absorption time, with value infinity for a stream that never absorbs. -/
noncomputable def unboundedHittingTime (A : Finset V → Prop) [DecidablePred A]
    (S : Finset V) (ω : Nat → V) : ENNReal :=
  ⨆ t : Nat, (cappedTime A t S ω : ENNReal)

theorem unboundedHittingTime_eq_of_first_hit
    (A : Finset V → Prop) [DecidablePred A] (k : Nat) (S : Finset V) (ω : Nat → V)
    (hhit : A (markingState k S ω))
    (hbefore : ∀ j, j < k → ¬ A (markingState j S ω)) :
    unboundedHittingTime A S ω = k := by
  apply le_antisymm
  · apply iSup_le
    intro t
    rw [cappedTime_eq_min_of_first_hit A k S ω hhit hbefore]
    exact_mod_cast Nat.min_le_right t k
  · calc
      (k : ENNReal) = (cappedTime A k S ω : ENNReal) := by
        rw [cappedTime_eq_min_of_first_hit A k S ω hhit hbefore, min_self]
      _ ≤ unboundedHittingTime A S ω := le_iSup_of_le k le_rfl

theorem unboundedHittingTime_eq_find
    (A : Finset V → Prop) [DecidablePred A] (S : Finset V) (ω : Nat → V)
    (h : ∃ t, A (markingState t S ω)) :
    unboundedHittingTime A S ω = Nat.find h :=
  unboundedHittingTime_eq_of_first_hit A (Nat.find h) S ω (Nat.find_spec h)
    (fun _j hj => Nat.find_min h hj)

theorem unboundedHittingTime_eq_top_of_no_hit
    (A : Finset V → Prop) [DecidablePred A] (S : Finset V) (ω : Nat → V)
    (hno : ∀ j, ¬ A (markingState j S ω)) : unboundedHittingTime A S ω = ⊤ := by
  unfold unboundedHittingTime
  simp only [cappedTime_eq_horizon_of_no_hit A _ S ω hno]
  exact ENNReal.iSup_natCast

end ProbMetricDimProof
