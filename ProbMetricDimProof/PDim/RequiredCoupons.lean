import ProbMetricDimProof.PDim.RecurrenceSolution
import ProbMetricDimProof.PDim.PolynomialFormula

/-!
# Collecting a prescribed subset of coupons

The absorbing family consists of all supersets of a fixed set `L`.  Its
recurrence value is `n * harmonic |L|`, including `L = ∅`.  This is the
coupon-collector ingredient in the mixed-tree and mixed-path formulas.
-/

namespace ProbMetricDimProof

open scoped BigOperators
open Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem missing_after_insert (L S : Finset V) (v : V) :
    L \ insert v S = (L \ S).erase v := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  tauto

/-- Remaining recurrence value for collecting all prescribed coupons. -/
noncomputable def requiredCouponValue (L S : Finset V) : Rat :=
  (Fintype.card V : Rat) * harmonic (L \ S).card

theorem requiredCouponValue_of_subset (L S : Finset V) (h : L ⊆ S) :
    requiredCouponValue L S = 0 := by
  simp [requiredCouponValue, Finset.sdiff_eq_empty_iff_subset.mpr h]

theorem sum_requiredCouponValue_insert (L S : Finset V) :
    (∑ v : V, requiredCouponValue L (insert v S)) =
      ((L \ S).card : Rat) * ((Fintype.card V : Rat) * harmonic ((L \ S).card - 1)) +
      ((Fintype.card V - (L \ S).card : Nat) : Rat) * requiredCouponValue L S := by
  have hterm (v : V) : requiredCouponValue L (insert v S) =
      if v ∈ L \ S then (Fintype.card V : Rat) * harmonic ((L \ S).card - 1)
      else requiredCouponValue L S := by
    unfold requiredCouponValue
    rw [missing_after_insert]
    by_cases hv : v ∈ L \ S
    · simp [hv, Finset.card_erase_of_mem hv]
    · simp [hv]
  simp_rw [hterm]
  rw [Finset.sum_ite]
  have hyes : (Finset.univ : Finset V).filter (fun v => v ∈ L \ S) = L \ S := by
    ext v
    simp
  have hno : (Finset.univ : Finset V).filter (fun v => v ∉ L \ S) =
      (Finset.univ : Finset V) \ (L \ S) := by
    ext v
    simp
  rw [hyes, hno]
  simp [Finset.card_sdiff_of_subset (Finset.subset_univ (L \ S))]

theorem requiredCouponValue_uniform_step (L S : Finset V) (h : ¬ L ⊆ S) :
    requiredCouponValue L S =
      1 + (∑ v : V, requiredCouponValue L (insert v S)) / (Fintype.card V : Rat) := by
  have hm : 0 < (L \ S).card := by
    exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      (fun he => h (Finset.sdiff_eq_empty_iff_subset.mp he)))
  have hle := Finset.card_le_univ (s := L \ S)
  have hn : (Fintype.card V : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le hm hle))
  have hmRat : ((L \ S).card : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hrec : harmonic (L \ S).card = harmonic ((L \ S).card - 1) +
      (((L \ S).card : Rat))⁻¹ := by
    simpa [Nat.sub_add_cancel hm] using harmonic_succ ((L \ S).card - 1)
  rw [sum_requiredCouponValue_insert]
  unfold requiredCouponValue
  rw [Nat.cast_sub hle, hrec]
  field_simp [hn, hmRat]
  ring

/-- The prescribed-coupon formula gives a complete recurrence solution. -/
noncomputable def requiredCouponRecurrence (L : Finset V) :
    BooleanLatticeHittingRecurrence (fun S => L ⊆ S) where
  expectedFrom := requiredCouponValue L
  absorbing_zero := requiredCouponValue_of_subset L
  recurrence := by
    intro S h
    have hproper : S.card < Fintype.card V := by
      have hle := Finset.card_le_univ (s := S)
      by_contra hnlt
      have hS : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
      exact h (by simp [hS])
    exact (uniform_step_iff (requiredCouponValue L) S hproper).mpr
      (requiredCouponValue_uniform_step L S h)

/-- Coupon collector for `|L|` specified vertices among `n` uniformly sampled vertices. -/
theorem pdimClosedForm_contains_required (L : Finset V) :
    pdimClosedForm V (fun S => L ⊆ S) = (Fintype.card V : Rat) * harmonic L.card := by
  have hup : UpwardClosed (fun S : Finset V => L ⊆ S) := by
    intro S T hST hLS
    exact hLS.trans hST
  have h := (requiredCouponRecurrence L).expected_empty_eq_pdimClosedForm_all
    (fun S => L ⊆ S) hup (Finset.subset_univ L)
  simpa [requiredCouponRecurrence, requiredCouponValue] using h.symm

theorem resolvingCount_contains_required (L : Finset V) (k : Nat) :
    resolvingCount V (fun S => L ⊆ S) k =
      if L.card ≤ k then Nat.choose (Fintype.card V - L.card) (k - L.card) else 0 := by
  unfold resolvingCount
  split_ifs with hk
  · simpa using Finset.card_filter_powersetCard_subset L Finset.univ k
      (Finset.subset_univ L) hk
  · have hempty : ((Finset.univ : Finset V).powersetCard k).filter (fun S => L ⊆ S) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hcard, hLS⟩ := Finset.mem_filter.mp hS
      have hSk := (Finset.mem_powersetCard.mp hcard).2
      exact hk (hSk ▸ Finset.card_le_card hLS)
    simp [hempty]

/-- Generating polynomial of all supersets of a prescribed subset. -/
theorem resolvingPolynomial_contains_required (L : Finset V) :
    resolvingPolynomial V (fun S => L ⊆ S) =
      (X : Polynomial Int) ^ L.card * (1 + X) ^ (Fintype.card V - L.card) := by
  ext k
  rw [coeff_resolvingPolynomial, resolvingCount_contains_required,
    Polynomial.coeff_X_pow_mul']
  split_ifs <;> simp [Polynomial.coeff_one_add_X_pow]

end ProbMetricDimProof
