import ProbMetricDimProof.PDim.PolynomialFormula
import Mathlib.Data.Finset.Sum
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# A block of required coupons

The family `requireLeft m C` on `Fin m ⊕ Q` asks for all `m` left coupons and
for a `C`-set among the right coupons.  Its closed form is an explicit linear
functional of the profile of `C`. After scaling rows and columns, the query
matrix evaluates monic rising factorials of degrees `0, …, M - 1`. Its
Vandermonde determinant shows that any `M = |Q|` distinct values of `m`
determine the profile below the top level.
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

open scoped Matrix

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
  have h := congrArg (Nat.cast : Nat → Rat) (Nat.factorial_mul_ascFactorial m k)
  simpa [risingFromOne, eval_prod, Nat.ascFactorial_eq_prod_range, add_right_comm,
    add_assoc, add_comm] using h

/-- Coefficients against polynomials of exact degrees `0, 1, ..., M - 1` vanish. -/
theorem coeffs_eq_zero_of_sum_monic (p : Nat → Rat[X]) (hmonic : ∀ k, (p k).Monic)
    (hdeg : ∀ k, (p k).natDegree = k) :
    ∀ (M : Nat) (c : Nat → Rat),
      (∑ k ∈ Finset.range M, Polynomial.C (c k) * p k) = 0 → ∀ k < M, c k = 0 := by
  intro M c hsum k hk
  let A := Matrix.of (fun i j : Fin M => (p j).coeff i)
  have hdet : A.det = 1 := Matrix.det_matrixOfPolynomials (fun j : Fin M => p j)
    (fun j => hdeg j) (fun j => hmonic j)
  apply congrFun (Matrix.eq_zero_of_mulVec_eq_zero (M := A) (v := fun j => c j)
    (by rw [hdet]; exact one_ne_zero) ?_) (⟨k, hk⟩ : Fin M)
  funext i
  have hc := congrArg (fun q : Rat[X] => q.coeff i.val) hsum
  simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at hc
  rw [← Fin.sum_univ_eq_sum_range (fun k => c k * (p k).coeff i.val)] at hc
  simpa only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, mul_comm] using hc

/-- One term of the required-block functional, with denominators cleared. -/
theorem inv_choose_eq_rising {m M k : Nat} (hk : k < M) :
    (1 : Rat) / (Nat.choose (m + M - 1) (m + k) : Rat) =
      (m ! : Rat) / ((m + M - 1)! : Rat) *
        (((M - 1 - k)! : Rat) * (risingFromOne k).eval (m : Rat)) := by
  have hle : m + k ≤ m + M - 1 := by omega
  have hfac := Nat.choose_mul_factorial_mul_factorial hle
  rw [show m + M - 1 - (m + k) = M - 1 - k by omega] at hfac
  have hc : (Nat.choose (m + M - 1) (m + k) : Rat) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hle
  field_simp
  rw [show ((m + M - 1)! : Rat) = _ from (Nat.cast_inj (R := Rat)).mpr hfac.symm]
  push_cast
  rw [← factorial_mul_eval_risingFromOne m k]
  ring

/-- The matrix sending a profile to its reciprocal-binomial sums at the given block sizes. -/
def requiredMatrixAt {M : Nat} (point : Fin M → Nat) : Matrix (Fin M) (Fin M) Rat :=
  Matrix.of fun j k => 1 / (Nat.choose (point j + M - 1) (point j + k) : Rat)

/-- Row and column factorials scale a rising-factorial evaluation matrix. -/
theorem requiredMatrixAt_det_ne_zero {M : Nat} (point : Fin M → Nat)
    (hpoint : Function.Injective point) : (requiredMatrixAt point).det ≠ 0 := by
  let x (j : Fin M) : Rat := point j
  let E := Matrix.of (fun i j : Fin M => (risingFromOne j).eval (x i))
  let row (i : Fin M) : Rat := ((point i)! : Rat) / ((point i + M - 1)! : Rat)
  let col (j : Fin M) : Rat := (M - 1 - j.val)!
  have hscale : requiredMatrixAt point = Matrix.diagonal row * E * Matrix.diagonal col := by
    ext i j
    calc
      _ = row i * (col j * E i j) := inv_choose_eq_rising j.isLt
      _ = _ := by rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  rw [hscale, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x (fun j : Fin M => risingFromOne j)
        (fun j => natDegree_risingFromOne j) (fun j => risingFromOne_monic j)]
  have hx : Function.Injective x := Nat.cast_injective.comp hpoint
  simp [row, col, Matrix.det_vandermonde_ne_zero_iff.mpr hx, Finset.prod_eq_zero_iff,
    Nat.factorial_ne_zero]

theorem requiredMatrixAt_mulVec {M : Nat} (point : Fin M → Nat) (a : Nat → Rat) (j : Fin M) :
    (requiredMatrixAt point *ᵥ (fun k => a k.val)) j =
      ∑ k ∈ Finset.range M, a k / (Nat.choose (point j + M - 1) (point j + k) : Rat) := by
  simp only [requiredMatrixAt, Matrix.mulVec, dotProduct, Matrix.of_apply, one_div_mul_eq_div]
  exact Fin.sum_univ_eq_sum_range
    (fun k : Nat => a k / (Nat.choose (point j + M - 1) (point j + k) : Rat)) M

/-- Any `M` distinct required-block sizes determine the first `M` profile entries. -/
theorem eq_of_requireLeft_sums_eq_points (M : Nat) (point : Fin M → Nat)
    (hpoint : Function.Injective point) (a b : Nat → Rat)
    (h : ∀ j : Fin M,
      (∑ k ∈ Finset.range M, a k / (Nat.choose (point j + M - 1) (point j + k) : Rat)) =
        ∑ k ∈ Finset.range M, b k / (Nat.choose (point j + M - 1) (point j + k) : Rat)) :
    ∀ k < M, a k = b k := by
  have heq := Matrix.mulVec_injective_of_det_ne_zero (requiredMatrixAt_det_ne_zero point hpoint)
    (a₁ := fun k => a k.val) (a₂ := fun k => b k.val) (by
      funext j
      simpa only [requiredMatrixAt_mulVec] using h j)
  exact fun k hk => congrFun heq ⟨k, hk⟩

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
