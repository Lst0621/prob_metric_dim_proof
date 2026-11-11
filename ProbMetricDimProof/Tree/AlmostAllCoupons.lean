import ProbMetricDimProof.PDim.RequiredCoupons

/-! # Stopping one coupon before completion -/

namespace ProbMetricDimProof
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Collect all but at most one prescribed coupon. -/
def AlmostAllCoupons (L S : Finset V) : Prop := (L \ S).card ≤ 1

noncomputable def almostAllCouponValue (L S : Finset V) : Rat :=
  if (L \ S).card = 0 then 0 else (Fintype.card V : Rat) * (harmonic (L \ S).card - 1)

theorem almostAllCouponValue_absorbing (L S : Finset V) (h : AlmostAllCoupons L S) :
    almostAllCouponValue L S = 0 := by
  unfold AlmostAllCoupons at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
  · simp [almostAllCouponValue, h]
  · simp [almostAllCouponValue, h, harmonic_succ]

theorem almostAllCouponValue_uniform_step (L S : Finset V) (h : ¬ AlmostAllCoupons L S) :
    almostAllCouponValue L S = 1 +
      (∑ v : V, almostAllCouponValue L (insert v S)) / (Fintype.card V : Rat) := by
  have hm : 1 < (L \ S).card := Nat.not_le.mp h
  have hle := Finset.card_le_univ (s := L \ S)
  have hn : (Fintype.card V : Rat) ≠ 0 := by exact_mod_cast (by omega : Fintype.card V ≠ 0)
  have hmRat : ((L \ S).card : Rat) ≠ 0 := by exact_mod_cast (by omega : (L \ S).card ≠ 0)
  have hterm (v : V) : almostAllCouponValue L (insert v S) =
      if v ∈ L \ S then (Fintype.card V : Rat) * (harmonic ((L \ S).card - 1) - 1)
      else almostAllCouponValue L S := by
    unfold almostAllCouponValue
    rw [missing_after_insert]
    by_cases hv : v ∈ L \ S
    · simp [hv, Finset.card_erase_of_mem hv, show (L \ S).card - 1 ≠ 0 by omega]
    · simp [hv]
  have hsum : (∑ v : V, almostAllCouponValue L (insert v S)) =
      ((L \ S).card : Rat) * ((Fintype.card V : Rat) * (harmonic ((L \ S).card - 1) - 1)) +
      ((Fintype.card V - (L \ S).card : Nat) : Rat) * almostAllCouponValue L S := by
    simp_rw [hterm]
    rw [Finset.sum_ite]
    have hyes : (Finset.univ : Finset V).filter (fun v => v ∈ L \ S) = L \ S := by ext v; simp
    have hno : (Finset.univ : Finset V).filter (fun v => v ∉ L \ S) =
        (Finset.univ : Finset V) \ (L \ S) := by ext v; simp
    rw [hyes, hno]
    simp [Finset.card_sdiff_of_subset (Finset.subset_univ (L \ S))]
  have hrec : harmonic (L \ S).card = harmonic ((L \ S).card - 1) +
      (((L \ S).card : Rat))⁻¹ := by
    simpa [Nat.sub_add_cancel (show 1 ≤ (L \ S).card by omega)] using
      harmonic_succ ((L \ S).card - 1)
  rw [hsum]
  simp only [almostAllCouponValue, if_neg (show (L \ S).card ≠ 0 by omega)]
  rw [Nat.cast_sub hle, hrec]
  field_simp [hn, hmRat]
  ring

noncomputable def almostAllCouponRecurrence (L : Finset V) :
    BooleanLatticeHittingRecurrence (AlmostAllCoupons L) where
  expectedFrom := almostAllCouponValue L
  absorbing_zero := almostAllCouponValue_absorbing L
  recurrence := by
    intro S h
    have hproper : S.card < Fintype.card V := by
      have hle := Finset.card_le_univ (s := S)
      by_contra hnlt
      have hS : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
      exact h (by simp [AlmostAllCoupons, hS, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ L)])
    exact (uniform_step_iff (almostAllCouponValue L) S hproper).mpr
      (almostAllCouponValue_uniform_step L S h)

/-- The collector stops after all but one of the `|L|` required coupons. -/
theorem pdimClosedForm_almostAllCoupons (L : Finset V) (hL : L.Nonempty) :
    pdimClosedForm V (AlmostAllCoupons L) =
      (Fintype.card V : Rat) * (harmonic L.card - 1) := by
  have hup : UpwardClosed (AlmostAllCoupons L) := by
    intro S T hST hLS
    apply (Finset.card_le_card (show L \ T ⊆ L \ S from ?_)).trans hLS
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
      fun h => (Finset.mem_sdiff.mp hx).2 (hST h)⟩
  have h := (almostAllCouponRecurrence L).expected_empty_eq_pdimClosedForm_all
    (AlmostAllCoupons L) hup (by simp [AlmostAllCoupons, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ L)])
  simpa [almostAllCouponRecurrence, almostAllCouponValue,
    ne_of_gt (Finset.card_pos.mpr hL)] using h.symm

/-- Complementation enumerates the co-two-subsets. -/
theorem nonResolvingCount_card_sub_two (A : Finset V → Prop) [DecidablePred A]
    (hn : 2 ≤ Fintype.card V) :
    nonResolvingCount V A (Fintype.card V - 2) =
      (((Finset.univ : Finset V).powersetCard 2).filter
        (fun p => ¬ A ((Finset.univ : Finset V) \ p))).card := by
  unfold nonResolvingCount
  apply Finset.card_bij (fun S _ => (Finset.univ : Finset V) \ S)
  · intro S hS
    obtain ⟨hcard, hbad⟩ := Finset.mem_filter.mp hS
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hcard
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨by simp, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard]
      omega
    · simpa using hbad
  · intro S _ T _ h
    have he := congrArg (fun p => (Finset.univ : Finset V) \ p) h
    simpa using he
  · intro p hp
    obtain ⟨hp, hbad⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hpcard⟩ := Finset.mem_powersetCard.mp hp
    refine ⟨(Finset.univ : Finset V) \ p, Finset.mem_filter.mpr ⟨?_, hbad⟩, by simp⟩
    apply Finset.mem_powersetCard.mpr
    exact ⟨by simp, by simp [Finset.card_sdiff_of_subset (Finset.subset_univ p), hpcard]⟩

theorem nonResolvingCount_almostAll_erase_low (c : V) {k : Nat}
    (hk : k < Fintype.card V - 2) :
    nonResolvingCount V (AlmostAllCoupons ((Finset.univ : Finset V).erase c)) k =
      Nat.choose (Fintype.card V) k := by
  unfold nonResolvingCount nonResolvingSubsets
  rw [Finset.filter_true_of_mem]
  · simp
  · intro S hS hAS
    have hcard := (Finset.mem_powersetCard.mp hS).2
    have hle := Finset.card_le_card_sdiff_add_card
      (s := (Finset.univ : Finset V).erase c) (t := S)
    have hLcard : ((Finset.univ : Finset V).erase c).card = Fintype.card V - 1 := by simp
    unfold AlmostAllCoupons at hAS
    omega

theorem nonResolvingCount_almostAll_erase_sub_two (c : V) (hn : 2 ≤ Fintype.card V) :
    nonResolvingCount V (AlmostAllCoupons ((Finset.univ : Finset V).erase c))
      (Fintype.card V - 2) = Nat.choose (Fintype.card V - 1) 2 := by
  rw [nonResolvingCount_card_sub_two _ hn]
  have hfilter : (((Finset.univ : Finset V).powersetCard 2).filter
      (fun p => ¬ AlmostAllCoupons ((Finset.univ : Finset V).erase c)
        ((Finset.univ : Finset V) \ p))) =
      ((Finset.univ : Finset V).erase c).powersetCard 2 := by
    ext p
    have hset : ((Finset.univ : Finset V).erase c) \ ((Finset.univ : Finset V) \ p) = p.erase c := by
      ext x
      simp
    simp only [Finset.mem_filter, Finset.mem_powersetCard, AlmostAllCoupons, hset]
    constructor
    · rintro ⟨⟨_, hp⟩, hbad⟩
      have hcp : c ∉ p := by
        intro hc
        rw [Finset.card_erase_of_mem hc, hp] at hbad
        omega
      refine ⟨?_, hp⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun he => hcp (he ▸ hx), by simp⟩
    · rintro ⟨hsub, hp⟩
      have hcp : c ∉ p := by intro hc; exact (Finset.mem_erase.mp (hsub hc)).1 rfl
      exact ⟨⟨by simp, hp⟩, by simp [Finset.erase_eq_of_notMem hcp, hp]⟩
  rw [hfilter, Finset.card_powersetCard]
  simp

theorem nonResolvingCount_almostAll_erase_sub_one (c : V) (hn : 1 ≤ Fintype.card V) :
    nonResolvingCount V (AlmostAllCoupons ((Finset.univ : Finset V).erase c))
      (Fintype.card V - 1) = 0 := by
  unfold nonResolvingCount nonResolvingSubsets
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS
  have hcard := (Finset.mem_powersetCard.mp hS).2
  have hsub : ((Finset.univ : Finset V).erase c) \ S ⊆ (Finset.univ : Finset V) \ S :=
    Finset.sdiff_subset_sdiff_left S (Finset.erase_subset _ _)
  have hle := Finset.card_le_card hsub
  have hcomp : ((Finset.univ : Finset V) \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard]
    omega
  exact not_not.mpr (show AlmostAllCoupons ((Finset.univ : Finset V).erase c) S from by
    unfold AlmostAllCoupons
    omega)

end ProbMetricDimProof
