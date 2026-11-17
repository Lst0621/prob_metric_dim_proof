import ProbMetricDimProof.PDim.GeneralClosedFormula
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Existence and uniqueness of the Boolean-lattice recurrence solution

Recursion on the number of unmarked vertices constructs the rational solution.
This removes the existence assumption from the algebraic layer; identifying
this solution with a probability-space expectation is a separate step.
-/

namespace ProbMetricDimProof

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The recurrence solution, constructed by recursion on unmarked vertices. -/
noncomputable def recurrenceValue (A : Finset V → Prop) [DecidablePred A]
    (S : Finset V) : Rat :=
  if A S then 0 else
    couponWeight (Fintype.card V) S.card +
      (∑ v : {v : V // v ∉ S}, recurrenceValue A (insert v.val S)) /
        ((Fintype.card V - S.card : Nat) : Rat)
termination_by Fintype.card V - S.card
decreasing_by
  have hcard := Finset.card_le_univ (s := insert v.val S)
  rw [Finset.card_insert_of_notMem v.property] at hcard
  rw [Finset.card_insert_of_notMem v.property]
  omega

theorem recurrenceValue_of_absorbing
    (A : Finset V → Prop) [DecidablePred A] (S : Finset V) (h : A S) :
    recurrenceValue A S = 0 := by
  rw [recurrenceValue, if_pos h]

theorem recurrenceValue_step
    (A : Finset V → Prop) [DecidablePred A] (S : Finset V) (h : ¬ A S) :
    recurrenceValue A S = couponWeight (Fintype.card V) S.card +
      (∑ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ S),
        recurrenceValue A (insert v S)) / ((Fintype.card V - S.card : Nat) : Rat) := by
  rw [recurrenceValue, if_neg h]
  congr 2
  exact (Finset.sum_subtype ((Finset.univ : Finset V).filter (fun v => v ∉ S))
    (fun v => by simp) (fun v => recurrenceValue A (insert v S))).symm

/-- Every decidable absorbing family has a constructed rational recurrence. -/
noncomputable def canonicalHittingRecurrence
    (A : Finset V → Prop) [DecidablePred A] : BooleanLatticeHittingRecurrence A where
  expectedFrom := recurrenceValue A
  absorbing_zero := recurrenceValue_of_absorbing A
  recurrence := recurrenceValue_step A

/-- Split a uniform draw into repetitions and previously unmarked vertices. -/
theorem sum_insert_partition {R : Type*} [Semiring R] (f : Finset V → R) (S : Finset V) :
    (∑ v : V, f (insert v S)) = (S.card : R) * f S +
      ∑ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ S), f (insert v S) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset V) (fun v => v ∈ S) (fun v => f (insert v S))
  have hfilter : (Finset.univ : Finset V).filter (fun v => v ∈ S) = S := by
    ext v
    simp
  rw [hfilter] at hsplit
  have hmarked : (∑ v ∈ S, f (insert v S)) = (S.card : R) * f S := by
    calc
      (∑ v ∈ S, f (insert v S)) = ∑ _v ∈ S, f S := by
        exact Finset.sum_congr rfl (fun v hv => by rw [Finset.insert_eq_of_mem hv])
      _ = _ := by simp
  rw [hmarked] at hsplit
  exact hsplit.symm

/-- Equivalence with the one-step equation before repetitions are rearranged. -/
theorem uniform_step_iff (f : Finset V → Rat) (S : Finset V)
    (hS : S.card < Fintype.card V) :
    (f S = couponWeight (Fintype.card V) S.card +
      (∑ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ S), f (insert v S)) /
        ((Fintype.card V - S.card : Nat) : Rat)) ↔
    (f S = 1 + (∑ v : V, f (insert v S)) / (Fintype.card V : Rat)) := by
  rw [sum_insert_partition]
  have hn : (Fintype.card V : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hS)
  have hd : ((Fintype.card V - S.card : Nat) : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.sub_pos_of_lt hS))
  unfold couponWeight
  rw [Nat.cast_sub (Nat.le_of_lt hS)] at hd ⊢
  constructor <;> intro h <;> field_simp [hn, hd] at h ⊢ <;> nlinarith [h]

namespace BooleanLatticeHittingRecurrence

theorem expectedFrom_uniform_step
    (A : Finset V → Prop) [DecidablePred A]
    (P : BooleanLatticeHittingRecurrence A)
    (hfull : A (Finset.univ : Finset V)) (S : Finset V) (hAS : ¬ A S) :
    P.expectedFrom S = 1 + (∑ v : V, P.expectedFrom (insert v S)) /
      (Fintype.card V : Rat) := by
  have hproper : S.card < Fintype.card V := by
    have hle := Finset.card_le_univ (s := S)
    by_contra h
    have hS : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
    exact hAS (hS.symm ▸ hfull)
  exact (uniform_step_iff P.expectedFrom S hproper).mp (P.recurrence S hAS)

/-- The rearranged Boolean-lattice recurrence has a unique rational solution. -/
theorem expectedFrom_unique
    (A : Finset V → Prop) [DecidablePred A]
    (P Q : BooleanLatticeHittingRecurrence A) (S : Finset V) :
    P.expectedFrom S = Q.expectedFrom S := by
  induction h : Fintype.card V - S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    by_cases hAS : A S
    · rw [P.absorbing_zero S hAS, Q.absorbing_zero S hAS]
    · rw [P.recurrence S hAS, Q.recurrence S hAS]
      congr 2
      apply Finset.sum_congr rfl
      intro v hv
      have hvnot : v ∉ S := (Finset.mem_filter.mp hv).2
      have hlt : Fintype.card V - (insert v S).card < m := by
        have hle := Finset.card_le_univ (s := insert v S)
        rw [Finset.card_insert_of_notMem hvnot] at hle ⊢
        omega
      exact ih _ hlt (insert v S) rfl

/-- The previously excluded case where the empty set is already absorbing. -/
theorem expected_empty_eq_pdimClosedForm_all
    (A : Finset V → Prop) [DecidablePred A]
    (P : BooleanLatticeHittingRecurrence A)
    (hA : UpwardClosed A) (hfull : A (Finset.univ : Finset V)) :
    P.expectedFrom ∅ = pdimClosedForm V A := by
  by_cases hempty : A (∅ : Finset V)
  · rw [P.absorbing_zero ∅ hempty]
    unfold pdimClosedForm nonResolvingCount nonResolvingSubsets
    have hall : ∀ S : Finset V, A S := fun S => hA (Finset.empty_subset S) hempty
    simp [hall]
  · exact P.expected_empty_eq_pdimClosedForm A hA hfull hempty

theorem expectedFrom_eq_recurrenceValue
    (A : Finset V → Prop) [DecidablePred A]
    (P : BooleanLatticeHittingRecurrence A) (S : Finset V) :
    P.expectedFrom S = recurrenceValue A S :=
  expectedFrom_unique A P (canonicalHittingRecurrence A) S

end BooleanLatticeHittingRecurrence

theorem recurrenceValue_nonneg (A : Finset V → Prop) [DecidablePred A] (S : Finset V) :
    0 ≤ recurrenceValue A S := by
  induction h : Fintype.card V - S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    rw [recurrenceValue]
    split_ifs
    · exact le_rfl
    · apply add_nonneg
      · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · apply div_nonneg _ (Nat.cast_nonneg _)
        apply Finset.sum_nonneg
        intro v _
        have hlt : Fintype.card V - (insert v.val S).card < m := by
          have hle := Finset.card_le_univ (s := insert v.val S)
          rw [Finset.card_insert_of_notMem v.property] at hle ⊢
          omega
        exact ih _ hlt (insert v.val S) rfl

theorem recurrenceValue_empty_eq_pdimClosedForm
    (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (hfull : A (Finset.univ : Finset V)) :
    recurrenceValue A ∅ = pdimClosedForm V A :=
  (canonicalHittingRecurrence A).expected_empty_eq_pdimClosedForm_all A hA hfull

end ProbMetricDimProof
