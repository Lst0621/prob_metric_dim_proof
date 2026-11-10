import ProbMetricDimProof.PDim.PolynomialFormula

/-!
# The universal coupon-collector upper bound and its equality case

Any absorbing family has closed-form value at most `n H_n`.  For an upward
closed family containing the full set, equality holds exactly when the full
set is its only member.  This is the profile argument in Proposition 6.4.
-/

namespace ProbMetricDimProof

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem nonResolvingCount_le_choose
    (A : Finset V → Prop) [DecidablePred A] (k : Nat) :
    nonResolvingCount V A k ≤ Nat.choose (Fintype.card V) k := by
  have h := resolvingCount_add_nonResolvingCount A k
  omega

theorem resolvingCount_pos_of_mem
    (A : Finset V → Prop) [DecidablePred A] (S : Finset V) (hAS : A S) :
    0 < resolvingCount V A S.card := by
  apply Finset.card_pos.mpr
  refine ⟨S, Finset.mem_filter.mpr ⟨?_, hAS⟩⟩
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩

theorem nonResolvingCount_lt_choose_of_resolving
    (A : Finset V → Prop) [DecidablePred A] (S : Finset V) (hAS : A S) :
    nonResolvingCount V A S.card < Nat.choose (Fintype.card V) S.card := by
  have hpos := resolvingCount_pos_of_mem A S hAS
  have hsum := resolvingCount_add_nonResolvingCount A S.card
  omega

theorem couponSum_choose (n : Nat) :
    couponSum n (fun k => (Nat.choose n k : Rat)) = (n : Rat) * harmonic n := by
  calc
    couponSum n (fun k => (Nat.choose n k : Rat)) =
        ∑ k ∈ Finset.range n, couponWeight n k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact mul_div_cancel_right₀ _ (ne_of_gt (choose_cast_pos (Finset.mem_range.mp hk)))
    _ = _ := sum_couponWeight n

theorem pdimClosedForm_le_couponCollector
    (A : Finset V → Prop) [DecidablePred A] :
    pdimClosedForm V A ≤ (Fintype.card V : Rat) * harmonic (Fintype.card V) := by
  rw [pdimClosedForm_eq_couponSum, ← couponSum_choose]
  apply couponSum_mono
  intro k _
  exact_mod_cast nonResolvingCount_le_choose A k

theorem pdimClosedForm_lt_couponCollector_of_proper_resolving
    (A : Finset V → Prop) [DecidablePred A]
    (S : Finset V) (hAS : A S) (hproper : S.card < Fintype.card V) :
    pdimClosedForm V A < (Fintype.card V : Rat) * harmonic (Fintype.card V) := by
  rw [pdimClosedForm_eq_couponSum, ← couponSum_choose]
  apply couponSum_lt
  · intro k _
    exact_mod_cast nonResolvingCount_le_choose A k
  · exact ⟨S.card, hproper, by exact_mod_cast nonResolvingCount_lt_choose_of_resolving A S hAS⟩

/-- Equality in the universal upper bound forces every absorber to be the full set. -/
theorem pdimClosedForm_eq_couponCollector_iff
    (A : Finset V → Prop) [DecidablePred A] :
    pdimClosedForm V A = (Fintype.card V : Rat) * harmonic (Fintype.card V) ↔
      ∀ S, A S → S = Finset.univ := by
  constructor
  · intro heq S hAS
    have hle := Finset.card_le_univ (s := S)
    by_contra hne
    have hlt : S.card < Fintype.card V := by
      by_contra hnlt
      exact hne (Finset.eq_univ_of_card S (by omega))
    exact (ne_of_lt (pdimClosedForm_lt_couponCollector_of_proper_resolving A S hAS hlt)) heq
  · intro h
    rw [pdimClosedForm_eq_couponSum, ← couponSum_choose]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Finset.mem_range.mp hk
    have hall : ∀ S ∈ (Finset.univ : Finset V).powersetCard k, ¬ A S := by
      intro S hS hAS
      have hcard := (Finset.mem_powersetCard.mp hS).2
      have hSu := h S hAS
      have : S.card = Fintype.card V := by simp [hSu]
      omega
    have hcount : nonResolvingCount V A k = Nat.choose (Fintype.card V) k := by
      unfold nonResolvingCount nonResolvingSubsets
      rw [Finset.filter_true_of_mem hall]
      simp
    simp only [hcount]

end ProbMetricDimProof
