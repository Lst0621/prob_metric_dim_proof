import ProbMetricDimProof.PDim.PolynomialFormula
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.Polynomial.Roots

/-!
# A block of required coupons

The family `requireLeft m C` on `Fin m ⊕ Q` asks for all `m` left coupons and
for a `C`-set among the right coupons.  Its closed form is an explicit linear
functional of the profile of `C`.  Clearing the denominators turns this
functional, as a function of `m`, into a polynomial in rising-factorial form,
so `M = |Q|` consecutive values of `m` determine the profile below the top
level.
-/

namespace ProbMetricDimProof

open scoped BigOperators Nat
open Polynomial

section Profile

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- All `m` left coupons, and a `C`-set on the right. -/
def requireLeft (m : Nat) (C : Finset Q → Prop) (T : Finset (Fin m ⊕ Q)) : Prop :=
  (∀ i, Sum.inl i ∈ T) ∧ C T.toRight

instance (m : Nat) (C : Finset Q → Prop) [DecidablePred C] :
    DecidablePred (requireLeft m C) := fun T => by
  unfold requireLeft
  infer_instance

omit [Fintype Q] [DecidableEq Q] in
theorem requireLeft_upwardClosed (m : Nat) {C : Finset Q → Prop} (hC : UpwardClosed C) :
    UpwardClosed (requireLeft m C) := by
  intro S T hST hS
  exact ⟨fun i => hST (hS.1 i), hC (Finset.toRight_subset_toRight hST) hS.2⟩

omit [DecidableEq Q] in
theorem requireLeft_univ (m : Nat) {C : Finset Q → Prop} (hC : C Finset.univ) :
    requireLeft m C Finset.univ := by
  refine ⟨fun i => Finset.mem_univ _, ?_⟩
  have h : (Finset.univ : Finset (Fin m ⊕ Q)).toRight = Finset.univ := by
    ext q
    simp
  rw [h]
  exact hC

omit [Fintype Q] [DecidableEq Q] in
theorem toLeft_eq_univ_of_requireLeft {m : Nat} {C : Finset Q → Prop}
    {T : Finset (Fin m ⊕ Q)} (hT : requireLeft m C T) : T.toLeft = Finset.univ := by
  ext i
  simp [hT.1 i]

omit [Fintype Q] [DecidableEq Q] in
theorem card_eq_of_requireLeft {m : Nat} {C : Finset Q → Prop}
    {T : Finset (Fin m ⊕ Q)} (hT : requireLeft m C T) : T.card = m + T.toRight.card := by
  rw [← Finset.card_toLeft_add_card_toRight, toLeft_eq_univ_of_requireLeft hT]
  simp

theorem resolvingCount_requireLeft (m : Nat) (C : Finset Q → Prop) [DecidablePred C]
    (k : Nat) :
    resolvingCount (Fin m ⊕ Q) (requireLeft m C) k =
      if m ≤ k then resolvingCount Q C (k - m) else 0 := by
  unfold resolvingCount
  split_ifs with hk
  · apply Finset.card_nbij' (fun T => T.toRight)
      (fun U => (Finset.univ : Finset (Fin m)).disjSum U)
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT
      obtain ⟨⟨_, hcard⟩, hTC⟩ := hT
      have := card_eq_of_requireLeft hTC
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
      beta_reduce
      exact ⟨⟨Finset.subset_univ _, by omega⟩, hTC.2⟩
    · intro U hU
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hU
      obtain ⟨⟨_, hcard⟩, hUC⟩ := hU
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.card_disjSum,
        Finset.card_univ, Fintype.card_fin]
      refine ⟨⟨Finset.subset_univ _, by omega⟩, fun i => by simp, ?_⟩
      simpa using hUC
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_filter] at hT
      change (Finset.univ : Finset (Fin m)).disjSum T.toRight = T
      rw [← toLeft_eq_univ_of_requireLeft hT.2, Finset.toLeft_disjSum_toRight]
    · intro U _
      simp
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro T hT
    obtain ⟨hTk, hTC⟩ := Finset.mem_filter.mp hT
    have hcard := (Finset.mem_powersetCard.mp hTk).2
    have := card_eq_of_requireLeft hTC
    omega

/-- The closed form of `requireLeft m C` through the profile of `C`. -/
theorem pdimClosedForm_requireLeft (m : Nat) (C : Finset Q → Prop) [DecidablePred C]
    (hpos : 0 < m + Fintype.card Q) :
    pdimClosedForm (Fin m ⊕ Q) (requireLeft m C) =
      ((m + Fintype.card Q : Nat) : Rat) * harmonic (m + Fintype.card Q) -
        ∑ k ∈ Finset.range (Fintype.card Q),
          (resolvingCount Q C k : Rat) /
            (Nat.choose (m + Fintype.card Q - 1) (m + k) : Rat) := by
  have hcard : Fintype.card (Fin m ⊕ Q) = m + Fintype.card Q := by simp
  rw [pdimClosedForm_eq_harmonic_sub_coeff_sum _ (hcard ▸ hpos), hcard, Finset.sum_range_add]
  have hlow : (∑ x ∈ Finset.range m,
      (resolvingCount (Fin m ⊕ Q) (requireLeft m C) x : Rat) /
        (Nat.choose (m + Fintype.card Q - 1) x : Rat)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [resolvingCount_requireLeft, if_neg (by have := Finset.mem_range.mp hx; omega)]
    simp
  rw [hlow, zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [resolvingCount_requireLeft, if_pos (by omega), Nat.add_sub_cancel_left]

end Profile

section Determinacy

/-- The rising product `(x + 1)(x + 2) ⋯ (x + k)`. -/
noncomputable def risingFromOne (k : Nat) : Rat[X] :=
  ∏ i ∈ Finset.range k, (X + Polynomial.C ((i : Rat) + 1))

theorem risingFromOne_monic (k : Nat) : (risingFromOne k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _

theorem natDegree_risingFromOne (k : Nat) : (risingFromOne k).natDegree = k := by
  unfold risingFromOne
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]
  simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

theorem factorial_mul_eval_risingFromOne (m k : Nat) :
    (m ! : Rat) * (risingFromOne k).eval (m : Rat) = ((m + k)! : Rat) := by
  induction k with
  | zero => simp [risingFromOne]
  | succ k ih =>
    rw [risingFromOne, Finset.prod_range_succ, eval_mul, ← risingFromOne, ← mul_assoc, ih,
      show m + (k + 1) = (m + k) + 1 by omega, Nat.factorial_succ]
    simp only [eval_add, eval_X, eval_C]
    push_cast
    ring

/-- Coefficients against polynomials of exact degrees `0, 1, ..., M - 1` vanish. -/
theorem coeffs_eq_zero_of_sum_monic (p : Nat → Rat[X]) (hmonic : ∀ k, (p k).Monic)
    (hdeg : ∀ k, (p k).natDegree = k) :
    ∀ (M : Nat) (c : Nat → Rat),
      (∑ k ∈ Finset.range M, Polynomial.C (c k) * p k) = 0 → ∀ k < M, c k = 0 := by
  intro M
  induction M with
  | zero => intro c _ k hk; omega
  | succ M ih =>
    intro c hsum k hk
    rw [Finset.sum_range_succ] at hsum
    have htop : c M = 0 := by
      have hcoeff := congrArg (fun P : Rat[X] => P.coeff M) hsum
      simp only [coeff_add, finsetSum_coeff, coeff_C_mul, coeff_zero] at hcoeff
      have hlow : (∑ x ∈ Finset.range M, c x * (p x).coeff M) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg x]; exact Finset.mem_range.mp hx),
          mul_zero]
      have hlead : (p M).coeff M = 1 := by
        have := (hmonic M).coeff_natDegree
        rwa [hdeg M] at this
      rw [hlow, hlead, zero_add, mul_one] at hcoeff
      exact hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · rw [htop, Polynomial.C_0, zero_mul, add_zero] at hsum
      exact ih c hsum k hk
    · exact htop

/-- One term of the required-block functional, with denominators cleared. -/
theorem inv_choose_eq_rising {m M k : Nat} (hk : k < M) :
    (1 : Rat) / (Nat.choose (m + M - 1) (m + k) : Rat) =
      (m ! : Rat) / ((m + M - 1)! : Rat) *
        (((M - 1 - k)! : Rat) * (risingFromOne k).eval (m : Rat)) := by
  have hle : m + k ≤ m + M - 1 := by omega
  have hfac := Nat.choose_mul_factorial_mul_factorial hle
  rw [show m + M - 1 - (m + k) = M - 1 - k by omega] at hfac
  have hfacQ : (Nat.choose (m + M - 1) (m + k) : Rat) * ((m + k)! : Rat) *
      ((M - 1 - k)! : Rat) = ((m + M - 1)! : Rat) := by exact_mod_cast hfac
  have hc : (Nat.choose (m + M - 1) (m + k) : Rat) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hle
  have hf : ((m + M - 1)! : Rat) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hrise := factorial_mul_eval_risingFromOne m k
  have hev : (risingFromOne k).eval (m : Rat) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hrise
    exact Nat.factorial_ne_zero (m + k) (by exact_mod_cast hrise.symm)
  rw [← hfacQ, ← hrise]
  field_simp

/-- Any `M` distinct required-block sizes determine the first `M` profile entries. -/
theorem eq_of_requireLeft_sums_eq_points (M : Nat) (point : Fin M → Nat)
    (hpoint : Function.Injective point) (a b : Nat → Rat)
    (h : ∀ j : Fin M,
      (∑ k ∈ Finset.range M, a k / (Nat.choose (point j + M - 1) (point j + k) : Rat)) =
        ∑ k ∈ Finset.range M, b k / (Nat.choose (point j + M - 1) (point j + k) : Rat)) :
    ∀ k < M, a k = b k := by
  set P : Rat[X] := ∑ k ∈ Finset.range M,
    Polynomial.C ((a k - b k) * ((M - 1 - k)! : Rat)) * risingFromOne k with hP
  have heval : ∀ m : Nat, (m ! : Rat) / ((m + M - 1)! : Rat) * P.eval (m : Rat) =
      (∑ k ∈ Finset.range M, a k / (Nat.choose (m + M - 1) (m + k) : Rat)) -
        ∑ k ∈ Finset.range M, b k / (Nat.choose (m + M - 1) (m + k) : Rat) := by
    intro m
    rw [hP, eval_finsetSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [div_eq_mul_one_div (a k), div_eq_mul_one_div (b k), ← sub_mul,
      inv_choose_eq_rising (Finset.mem_range.mp hk)]
    simp only [eval_mul, eval_C]
    ring
  have hzero : ∀ j : Fin M, P.eval (point j : Rat) = 0 := by
    intro j
    have hj := heval (point j)
    rw [h j, sub_self] at hj
    have hne : ((point j)! : Rat) / ((point j + M - 1)! : Rat) ≠ 0 := by
      apply div_ne_zero <;> exact_mod_cast Nat.factorial_ne_zero _
    exact (mul_eq_zero.mp hj).resolve_left hne
  have hPzero : P = 0 := by
    rcases Nat.eq_zero_or_pos M with hM | hM
    · simp [hP, hM]
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (f := fun j : Fin M => (point j : Rat))
    · intro i j hij
      apply hpoint
      change (point i : Rat) = (point j : Rat) at hij
      exact_mod_cast hij
    · exact hzero
    · rw [Fintype.card_fin]
      have hle : P.natDegree ≤ M - 1 := by
        rw [hP]
        apply natDegree_sum_le_of_forall_le
        intro k hk
        refine (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_risingFromOne]
        have := Finset.mem_range.mp hk
        omega
      omega
  intro k hk
  have hc := coeffs_eq_zero_of_sum_monic risingFromOne risingFromOne_monic
    natDegree_risingFromOne M (fun k => (a k - b k) * ((M - 1 - k)! : Rat))
    (by rw [← hP, hPzero]) k hk
  have hf : ((M - 1 - k)! : Rat) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hf)

/-- The original consecutive-query interface is a specialization. -/
theorem eq_of_requireLeft_sums_eq (M m₀ : Nat) (a b : Nat → Rat)
    (h : ∀ j < M,
      (∑ k ∈ Finset.range M, a k / (Nat.choose (m₀ + j + M - 1) (m₀ + j + k) : Rat)) =
        ∑ k ∈ Finset.range M, b k / (Nat.choose (m₀ + j + M - 1) (m₀ + j + k) : Rat)) :
    ∀ k < M, a k = b k :=
  eq_of_requireLeft_sums_eq_points M (fun j => m₀ + j.val)
    (by
      intro i j hij
      change m₀ + i.val = m₀ + j.val at hij
      exact Fin.ext (Nat.add_left_cancel hij)) a b (fun j => h j j.isLt)

end Determinacy

end ProbMetricDimProof
