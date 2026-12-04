import ProbMetricDimProof.Complexity.BinomialFunctional
import ProbMetricDimProof.Complexity.SingleChoiceFamily
import Mathlib.Algebra.Polynomial.Inductions

set_option backward.isDefEq.respectTransparency false

/-! Section 7.5 in polynomial form. No integration is needed to extract
the normalized answer of each query. -/

namespace ProbMetricDimProof.Hardness.Unified

open Polynomial ProbMetricDimProof.Counting
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def selectionPolynomial (C : Finset V → Prop) : ℚ[X] :=
  subsetWeight C (1 - X) X

omit [DecidableEq V] in
private theorem subset_card_lt (C : Finset V → Prop) (hC : C Finset.univ)
    (S : Finset V) (hS : ¬ C S) : S.card < Fintype.card V := by
  have he : S ≠ Finset.univ := fun h => hS (h ▸ hC)
  simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, he⟩)

omit [DecidableEq V] in
theorem selectionPolynomial_degree (C : Finset V → Prop) :
    (selectionPolynomial C).natDegree ≤ Fintype.card V := by
  unfold selectionPolynomial subsetWeight
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro S _
  by_cases hS : C S
  · rw [ite_eq_left hS]
    have hb : (1 - (X : ℚ[X])).natDegree ≤ 1 := by compute_degree
    refine (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hb)) (le_of_eq (natDegree_X_pow _)))).trans ?_
    have h := Finset.card_le_univ S
    simp
    omega
  · simp [hS]

omit [DecidableEq V] in
private theorem selectionPolynomial_at_zero (C : Finset V → Prop) (hC : C Finset.univ) :
    (selectionPolynomial C).eval 0 = 1 := by
  unfold selectionPolynomial
  change evalRingHom 0 (subsetWeight C (1 - X) X) = 1
  rw [subsetWeight_hom]
  simp only [map_sub, map_one, coe_evalRingHom, eval_X, sub_zero]
  unfold subsetWeight
  rw [Finset.sum_eq_single Finset.univ]
  · simp [hC]
  · intro S _ hne
    have h : S.card < Fintype.card V := by
      simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hne⟩)
    have hn : Fintype.card V - S.card ≠ 0 := by omega
    simp [zero_pow hn]
  · simp

noncomputable def failureQuotient (C : Finset V → Prop) : ℚ[X] :=
  (1 - selectionPolynomial C).divX

omit [DecidableEq V] in
theorem X_mul_failureQuotient (C : Finset V → Prop) (hC : C Finset.univ) :
    X * failureQuotient C = 1 - selectionPolynomial C := by
  have h := X_mul_divX_add (1 - selectionPolynomial C)
  have h0 : (1 - selectionPolynomial C).coeff 0 = 0 := by
    simp [coeff_zero_eq_eval_zero, selectionPolynomial_at_zero C hC]
  rw [h0, C_0, add_zero] at h
  exact h

omit [DecidableEq V] in
theorem failureQuotient_degree (C : Finset V → Prop) :
    (failureQuotient C).natDegree ≤ Fintype.card V - 1 := by
  rw [failureQuotient, natDegree_divX_eq_natDegree_tsub_one]
  apply Nat.sub_le_sub_right
  exact (natDegree_sub_le _ _).trans (max_le (by simp) (selectionPolynomial_degree C))

private noncomputable def failedSubsets (C : Finset V → Prop) : Finset (Finset V) :=
  Finset.univ.filter fun S => ¬ C S

theorem coefficientAverage_failureQuotient (C : Finset V → Prop) (hC : C Finset.univ)
    (hn : 0 < Fintype.card V) :
    coefficientAverage (failureQuotient C) = pdimClosedForm V C / Fintype.card V := by
  let n := Fintype.card V
  let f (S : Finset V) : ℚ[X] := (1 - X) ^ S.card * X ^ (n - S.card - 1)
  let F := failedSubsets C
  have hlt (S : Finset V) (hS : S ∈ F) : S.card < n :=
    subset_card_lt C hC S (Finset.mem_filter.mp hS).2
  have hprod : X * (∑ S ∈ F, f S) = 1 - selectionPolynomial C := by
    have h := subsetWeight_compl C (1 - (X : ℚ[X])) X
    simp only [sub_add_cancel, one_pow] at h
    change _ = 1 - subsetWeight C (1 - X) X
    rw [← eq_sub_of_add_eq h, Finset.mul_sum]
    calc
      _ = ∑ S ∈ F, (1 - (X : ℚ[X])) ^ S.card * X ^ (n - S.card) := by
        apply Finset.sum_congr rfl
        intro S hS
        have hs := hlt S hS
        dsimp only [f]
        rw [mul_left_comm, ← pow_succ' (X : ℚ[X]) (n - S.card - 1),
          show n - S.card - 1 + 1 = n - S.card by omega]
      _ = _ := by
        unfold F failedSubsets
        rw [Finset.sum_filter]
        simp only [subsetWeight, n]
        apply Finset.sum_congr rfl
        intro S _
        by_cases hs : C S <;> simp [hs]
  have hsum : failureQuotient C = ∑ S ∈ F, f S :=
    mul_left_cancel₀ X_ne_zero ((X_mul_failureQuotient C hC).trans hprod.symm)
  rw [hsum, map_sum]
  have hlevels (k : ℕ) :
      F.filter (fun S => S.card = k) = nonResolvingSubsets V C k := by
    ext S
    simp [F, failedSubsets, nonResolvingSubsets, Finset.mem_powersetCard, and_comm]
  let w (k : ℕ) : ℚ := 1 / ((n : ℚ) * (n - 1).choose k)
  have hweights (S : Finset V) (hS : S ∈ F) :
      coefficientAverage (f S) = w S.card := coefficientAverage_bernstein n S.card (hlt S hS)
  rw [Finset.sum_congr rfl hweights]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range n) (fun S hS => Finset.mem_range.mpr (hlt S hS))]
  unfold pdimClosedForm
  dsimp only
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  rw [show (∑ i ∈ F.filter (fun S => S.card = k), w i.card) =
      ∑ _ ∈ F.filter (fun S => S.card = k), w k by
    apply Finset.sum_congr rfl
    intro S hS
    rw [(Finset.mem_filter.mp hS).2]]
  rw [Finset.sum_const, nsmul_eq_mul, hlevels]
  change (nonResolvingCount V C k : ℚ) * w k = _
  rw [show couponWeight n k * (nonResolvingCount V C k : ℚ) / (n.choose k : ℚ) =
      (nonResolvingCount V C k : ℚ) * (couponWeight n k / (n.choose k : ℚ)) by ring,
    coupon_choose_reduce hn hkn]
  simp [w, n, div_eq_mul_inv]
  ring

theorem selectionPolynomial_half (C : Finset V → Prop) :
    (selectionPolynomial C).eval (1 / 2) * (2 : ℚ) ^ Fintype.card V =
      (resolvingSetTotal V C : ℚ) := by
  unfold selectionPolynomial
  change evalRingHom (1 / 2) (subsetWeight C (1 - X) X) * _ = _
  rw [subsetWeight_hom]
  simp only [map_sub, map_one, coe_evalRingHom, eval_X]
  norm_num only [show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num]
  rw [← subsetWeight_one]
  unfold subsetWeight
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S _
  have hS := Finset.card_le_univ S
  by_cases hs : C S
  · simp only [hs, ite_true, ← pow_add, Nat.add_sub_of_le hS, ← mul_pow, one_pow, mul_one]
    norm_num
  · simp [hs]

noncomputable def leafProbability (notion : PdimNotion) : ℚ[X] :=
  if notion = .mixed then (1 - X) ^ 2 else 1 - X ^ 2

theorem leafProbability_zero (notion : PdimNotion) :
    (leafProbability notion).eval 0 = 1 := by
  cases notion <;> simp [leafProbability]

section Graph

variable {α ε : Type*} [Fintype α] [Fintype ε] [DecidableEq α] [DecidableEq ε] {m : ℕ}

omit [DecidableEq α] in
theorem testCondition_univ (D : EdgeList α ε) : testCondition D Finset.univ := by
  intro g
  exact Or.inr (Or.inl (by simp))

set_option maxHeartbeats 700000 in
theorem single_selectionPolynomial (notion : PdimNotion) (D : EdgeList α ε) :
    selectionPolynomial (V := Vertex α ε m) (resolves notion (Source.ofEdgeList D)) =
      leafProbability notion ^ Fintype.card (Centre α ε m) *
        selectionPolynomial (testCondition D) := by
  unfold selectionPolynomial
  rw [subsetWeight_single]
  simp only [sub_add_cancel, one_pow, one_mul, leafProbability]
  rw [show (if notion = .mixed then (1 - (X : ℚ[X])) ^ 2 else
      2 * (1 - X) * X + (1 - X) ^ 2) =
      (if notion = .mixed then (1 - (X : ℚ[X])) ^ 2 else 1 - X ^ 2) by
    split_ifs <;> ring]

private theorem single_full (notion : PdimNotion) (D : EdgeList α ε) :
    resolves (m := m) notion (Source.ofEdgeList D) Finset.univ := by
  rw [single_resolves_iff]
  have hl : (Finset.univ : Finset (Vertex α ε m)).map singleLayout.toEmbedding = Finset.univ := by
    ext x
    simp
  rw [hl]
  have hu : cloneSupport (Finset.univ : Finset (Centre α ε m × Bool)) = Finset.univ := by
    ext c
    simp [mem_cloneSupport_pair]
  simpa [singleCondition, leafCondition, hu] using testCondition_univ D

theorem single_normalized (notion : PdimNotion) (D : EdgeList α ε) :
    let a := leafProbability notion ^ Fintype.card (Centre α ε m)
    pdimClosedForm (Vertex α ε m) (resolves notion (Source.ofEdgeList D)) /
      Fintype.card (Vertex α ε m) -
        coefficientAverage ((1 - a).divX) =
      coefficientAverage (a * failureQuotient (testCondition D)) := by
  dsimp only
  let a := leafProbability notion ^ Fintype.card (Centre α ε m)
  have h0 : (1 - a).coeff 0 = 0 := by simp [coeff_zero_eq_eval_zero, a, leafProbability_zero]
  have hleaf : X * (1 - a).divX = 1 - a := by
    have h := X_mul_divX_add (1 - a)
    rw [h0, C_0, add_zero] at h
    exact h
  let C := resolves (m := m) notion (Source.ofEdgeList D)
  have he : failureQuotient C = (1 - a).divX + a * failureQuotient (testCondition D) := by
    apply mul_left_cancel₀ X_ne_zero
    rw [X_mul_failureQuotient _ (single_full notion D), mul_add, hleaf,
      mul_left_comm, X_mul_failureQuotient _ (testCondition_univ D)]
    change 1 - selectionPolynomial C = _
    rw [single_selectionPolynomial]
    change 1 - a * selectionPolynomial (testCondition D) = _
    ring
  have hpos : 0 < Fintype.card (Vertex α ε m) := by rw [card_vertex]; omega
  rw [← coefficientAverage_failureQuotient C (single_full notion D) hpos, he, map_add, add_sub_cancel_left]

end Graph

end ProbMetricDimProof.Hardness.Unified
