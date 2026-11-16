import ProbMetricDimProof.Graph.ExtendedResolving
import ProbMetricDimProof.PDim.PolynomialFormula
import ProbMetricDimProof.PDim.PolynomialIntegral
import ProbMetricDimProof.PDim.WithoutReplacement
import ProbMetricDimProof.PDim.InfiniteSampling
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace ProbMetricDimProof
attribute [local instance] Classical.propDecidable
open scoped BigOperators

@[simp] theorem disjointUnion_toLeft_empty {V W : Type*} :
    (∅ : Finset (V ⊕ W)).toLeft = ∅ := by ext x; simp

@[simp] theorem disjointUnion_toRight_empty {V W : Type*} :
    (∅ : Finset (V ⊕ W)).toRight = ∅ := by ext x; simp

namespace ExtendedResolverSystem
variable {V W O P : Type*}

/-- Disjoint observations: a landmark sees objects of the other side at infinity. -/
def sum (M : ExtendedResolverSystem V O) (N : ExtendedResolverSystem W P) :
    ExtendedResolverSystem (V ⊕ W) (O ⊕ P) where
  dist s x := match s, x with
    | .inl s, .inl x => M.dist s x
    | .inr s, .inr x => N.dist s x
    | _, _ => ⊤

/-- The exact two-part rule, including the all-infinity collision qualification. -/
theorem sum_resolving_iff (M : ExtendedResolverSystem V O)
    (N : ExtendedResolverSystem W P) (S : Finset V) (T : Finset W) :
    (M.sum N).Resolving (S.disjSum T) ↔
      M.Resolving S ∧ N.Resolving T ∧ (M.AllSeen S ∨ N.AllSeen T) := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨s, hs, hd⟩ := h (.inl x) (.inl y) (by simpa)
      cases s with
      | inl s => exact ⟨s, by simpa using hs, hd⟩
      | inr s => exact False.elim (hd rfl)
    · intro x y hxy
      obtain ⟨s, hs, hd⟩ := h (.inr x) (.inr y) (by simpa)
      cases s with
      | inl s => exact False.elim (hd rfl)
      | inr s => exact ⟨s, by simpa using hs, hd⟩
    · by_contra hseen
      push Not at hseen
      obtain ⟨x, hx⟩ : ∃ x, ∀ s ∈ S, M.dist s x = ⊤ := by
        simpa [AllSeen] using hseen.1
      obtain ⟨y, hy⟩ : ∃ y, ∀ s ∈ T, N.dist s y = ⊤ := by
        simpa [AllSeen] using hseen.2
      obtain ⟨s, hs, hd⟩ := h (.inl x) (.inr y) (by simp)
      cases s with
      | inl s => exact hd (hx s (by simpa using hs))
      | inr s => exact hd (hy s (by simpa using hs)).symm
  · rintro ⟨hM, hN, hseen⟩ (x | x) (y | y) hxy
    · obtain ⟨s, hs, hd⟩ := hM x y (by simpa using hxy)
      exact ⟨.inl s, by simpa using hs, hd⟩
    · rcases hseen with hMseen | hNseen
      · obtain ⟨s, hs, hd⟩ := hMseen x
        exact ⟨.inl s, by simpa using hs, hd⟩
      · obtain ⟨s, hs, hd⟩ := hNseen y
        exact ⟨.inr s, by simpa using hs, hd.symm⟩
    · rcases hseen with hMseen | hNseen
      · obtain ⟨s, hs, hd⟩ := hMseen y
        exact ⟨.inl s, by simpa using hs, hd.symm⟩
      · obtain ⟨s, hs, hd⟩ := hNseen x
        exact ⟨.inr s, by simpa using hs, hd⟩
    · obtain ⟨s, hs, hd⟩ := hN x y (by simpa using hxy)
      exact ⟨.inr s, by simpa using hs, hd⟩

/-- Proposition 5.2 at the resolving-family level. -/
theorem sum_resolving_iff_of_no_trivial {I J : Type*}
    (M : ExtendedResolverSystem V O) (N : ExtendedResolverSystem W P)
    (v : V → I) (o : O → I) (w : W → J) (p : P → J)
    (hM : ∀ s x, M.dist s x ≠ ⊤ ↔ v s = o x)
    (hN : ∀ s x, N.dist s x ≠ ⊤ ↔ w s = p x)
    (htriv : (∀ i, ¬ TrivialBlock o i) ∨ (∀ j, ¬ TrivialBlock p j))
    (S : Finset (V ⊕ W)) :
    (M.sum N).Resolving S ↔ M.Resolving S.toLeft ∧ N.Resolving S.toRight := by
  rw [← (Finset.toLeft_disjSum_toRight (u := S)), sum_resolving_iff]
  simp only [Finset.toLeft_disjSum, Finset.toRight_disjSum]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hS, hT⟩
    refine ⟨hS, hT, ?_⟩
    rcases htriv with h | h
    · exact Or.inl (allSeen_of_resolving_no_trivial M v o hM h hS)
    · exact Or.inr (allSeen_of_resolving_no_trivial N w p hN h hT)

/-- Changing the object labels preserves exactly the resolving subsets. -/
theorem resolving_iff_object_equiv (M : ExtendedResolverSystem V O)
    (N : ExtendedResolverSystem V P) (e : O ≃ P)
    (hd : ∀ s x, M.dist s x = N.dist s (e x)) (S : Finset V) :
    M.Resolving S ↔ N.Resolving S := by
  constructor
  · intro h x y hxy
    obtain ⟨s, hs, hdxy⟩ := h (e.symm x) (e.symm y)
      (fun he => hxy (e.symm.injective he))
    refine ⟨s, hs, ?_⟩
    simpa only [hd, e.apply_symm_apply] using hdxy
  · intro h x y hxy
    obtain ⟨s, hs, hdxy⟩ := h (e x) (e y) (fun he => hxy (e.injective he))
    exact ⟨s, hs, by simpa only [hd] using hdxy⟩

/-- Removing exactly one trivial component leaves a resolving set. -/
theorem resolving_omit_trivial [Fintype V] {I : Type*}
    (M : ExtendedResolverSystem V O) (v : V → I) (o : O → I)
    (hfinite : ∀ s x, M.dist s x ≠ ⊤ ↔ v s = o x)
    (hsupport : ∀ x, ∃ s, v s = o x) (hfull : M.Resolving Finset.univ)
    {i : I} (hi : TrivialBlock o i) :
    M.Resolving (Finset.univ.filter (fun s => v s ≠ i)) ∧
      ¬ M.AllSeen (Finset.univ.filter (fun s => v s ≠ i)) := by
  classical
  obtain ⟨z, hz, huniq⟩ := hi
  constructor
  · intro x y hxy
    by_cases hx : o x = i
    · have hy : o y ≠ i := by
        intro hy
        exact hxy ((huniq x hx).trans (huniq y hy).symm)
      obtain ⟨s, hs⟩ := hsupport y
      refine ⟨s, by simpa [hs] using hy, ?_⟩
      intro hd
      have hsy := (hfinite s y).mpr hs
      have hsx : M.dist s x = ⊤ := by
        by_contra h
        exact hy (hs.symm.trans ((hfinite s x).mp h) |>.trans hx)
      exact hsy (hd.symm.trans hsx)
    · by_cases hy : o y = i
      · obtain ⟨s, hs⟩ := hsupport x
        refine ⟨s, by simpa [hs] using hx, ?_⟩
        intro hd
        have hsx := (hfinite s x).mpr hs
        have hsy : M.dist s y = ⊤ := by
          by_contra h
          exact hx (hs.symm.trans ((hfinite s y).mp h) |>.trans hy)
        exact hsx (hd.trans hsy)
      · obtain ⟨s, _, hd⟩ := hfull x y hxy
        refine ⟨s, ?_, hd⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hsi
        have hsx : M.dist s x = ⊤ := by
          by_contra h
          exact hx (((hfinite s x).mp h).symm.trans hsi)
        have hsy : M.dist s y = ⊤ := by
          by_contra h
          exact hy (((hfinite s y).mp h).symm.trans hsi)
        exact hd (hsx.trans hsy.symm)
  · intro hseen
    obtain ⟨s, hs, hd⟩ := hseen z
    exact (Finset.mem_filter.mp hs).2 (((hfinite s z).mp hd).trans hz)


end ExtendedResolverSystem

/-- Polynomial factorization for an arbitrary separated pair of finite families. -/
theorem disjointUnion_resolvingPolynomial_product
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : Finset V → Prop) (B : Finset W → Prop)
    (C : Finset (V ⊕ W) → Prop) [DecidablePred A] [DecidablePred B] [DecidablePred C]
    (h : ∀ S, C S ↔ A S.toLeft ∧ B S.toRight) :
    resolvingPolynomial (V ⊕ W) C = resolvingPolynomial V A * resolvingPolynomial W B := by
  classical
  unfold resolvingPolynomial
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij'
    (fun S _ => (S.toLeft, S.toRight))
    (fun T _ => T.1.disjSum T.2) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and]
    exact (h S).mp (Finset.mem_filter.mp hS).2
  · intro T hT
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and] at hT ⊢
    exact (h _).mpr (by simpa using hT)
  · intro S _
    exact (Finset.toLeft_disjSum_toRight (u := S))
  · intro T _
    simp
  · intro S _
    rw [← (Finset.card_toLeft_add_card_toRight (u := S)), pow_add]


namespace ExtendedResolverSystem
/-- The missing-trivial-components qualification is necessary, not only sufficient. -/
theorem sum_polynomial_ne_product_of_unseen
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (M : ExtendedResolverSystem V O) (N : ExtendedResolverSystem W P)
    {S : Finset V} {T : Finset W}
    (hS : M.Resolving S) (hT : N.Resolving T)
    (hMS : ¬ M.AllSeen S) (hNT : ¬ N.AllSeen T) :
    resolvingPolynomial (V ⊕ W) (M.sum N).Resolving ≠
      resolvingPolynomial V M.Resolving * resolvingPolynomial W N.Resolving := by
  classical
  let C : Finset (V ⊕ W) → Prop :=
    fun U => M.Resolving U.toLeft ∧ N.Resolving U.toRight
  have hpoly := disjointUnion_resolvingPolynomial_product M.Resolving N.Resolving C
    (fun _ => Iff.rfl)
  have hsubset : ((Finset.univ : Finset (V ⊕ W)).powerset.filter (M.sum N).Resolving) ⊂
      ((Finset.univ : Finset (V ⊕ W)).powerset.filter C) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro U hU
      obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hU
      have hh := (sum_resolving_iff M N U.toLeft U.toRight).mp
        (by simpa only [Finset.toLeft_disjSum_toRight] using hr)
      exact Finset.mem_filter.mpr ⟨hp, hh.1, hh.2.1⟩
    · intro heq
      have hgood : S.disjSum T ∈ (Finset.univ : Finset (V ⊕ W)).powerset.filter C := by
        simp [C, hS, hT]
      rw [← heq] at hgood
      have hbad := (sum_resolving_iff M N S T).mp (Finset.mem_filter.mp hgood).2
      exact hbad.2.2.elim hMS hNT
  intro heq
  rw [← hpoly] at heq
  have heval := congrArg (Polynomial.eval (1 : Int)) heq
  have hcard := Finset.card_lt_card hsubset
  simp [resolvingPolynomial, Polynomial.eval_finsetSum] at heval
  exact (ne_of_lt hcard) (by exact_mod_cast heval)

end ExtendedResolverSystem

/-- Ignoring the second summand slows any finite absorbing process by the
reciprocal probability of drawing a vertex in the first summand. -/
theorem disjointUnion_pdim_left_scaling
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Nonempty V] (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (hfull : A Finset.univ) :
    pdimClosedForm (V ⊕ W) (fun S => A S.toLeft) =
      ((Fintype.card V + Fintype.card W : Nat) : Rat) / Fintype.card V *
        pdimClosedForm V A := by
  classical
  let f : Finset (V ⊕ W) → Rat := fun S =>
    ((Fintype.card V + Fintype.card W : Nat) : Rat) / Fintype.card V *
      recurrenceValue A S.toLeft
  have hlift : UpwardClosed (fun S : Finset (V ⊕ W) => A S.toLeft) := by
    intro S T hST hS
    exact hA (Finset.toLeft_subset_toLeft hST) hS
  have hfull' : A (Finset.univ : Finset (V ⊕ W)).toLeft := by simpa using hfull
  have hnV : (Fintype.card V : Rat) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn : ((Fintype.card V + Fintype.card W : Nat) : Rat) ≠ 0 := by
    exact_mod_cast (show Fintype.card V + Fintype.card W ≠ 0 by
      have := Fintype.card_pos (α := V); omega)
  let P : BooleanLatticeHittingRecurrence (fun S : Finset (V ⊕ W) => A S.toLeft) := {
    expectedFrom := f
    absorbing_zero := by
      intro S hS
      simp [f, recurrenceValue_of_absorbing A S.toLeft hS]
    recurrence := by
      intro S hS
      have hproper : S.card < Fintype.card (V ⊕ W) := by
        by_contra h
        have heq := Finset.eq_univ_of_card S (by
          have := Finset.card_le_univ (s := S); omega)
        exact hS (heq.symm ▸ hfull')
      apply (uniform_step_iff f S hproper).mpr
      have hlocal := (canonicalHittingRecurrence A).expectedFrom_uniform_step A hfull
        S.toLeft hS
      change recurrenceValue A S.toLeft =
        1 + (∑ v : V, recurrenceValue A (insert v S.toLeft)) / Fintype.card V at hlocal
      simp only [f, Fintype.sum_sum_type, Finset.toLeft_insert_inl,
        Finset.toLeft_insert_inr, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_sum]
      field_simp [hnV, hn] at hlocal ⊢
      simp only [Nat.cast_add] at *
      nlinarith }
  rw [← P.expected_empty_eq_pdimClosedForm_all _ hlift hfull']
  change f ∅ = _
  simp [f, Finset.toLeft, recurrenceValue_empty_eq_pdimClosedForm A hA hfull]

/-- The symmetric slowing formula for the second summand. -/
theorem disjointUnion_pdim_right_scaling
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Nonempty W] (B : Finset W → Prop) [DecidablePred B]
    (hB : UpwardClosed B) (hfull : B Finset.univ) :
    pdimClosedForm (V ⊕ W) (fun S => B S.toRight) =
      ((Fintype.card V + Fintype.card W : Nat) : Rat) / Fintype.card W *
        pdimClosedForm W B := by
  classical
  let f : Finset (V ⊕ W) → Rat := fun S =>
    ((Fintype.card V + Fintype.card W : Nat) : Rat) / Fintype.card W *
      recurrenceValue B S.toRight
  have hlift : UpwardClosed (fun S : Finset (V ⊕ W) => B S.toRight) := by
    intro S T hST hS
    exact hB (Finset.toRight_subset_toRight hST) hS
  have hfull' : B (Finset.univ : Finset (V ⊕ W)).toRight := by simpa using hfull
  have hnW : (Fintype.card W : Rat) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn : ((Fintype.card V + Fintype.card W : Nat) : Rat) ≠ 0 := by
    exact_mod_cast (show Fintype.card V + Fintype.card W ≠ 0 by
      have := Fintype.card_pos (α := W); omega)
  let P : BooleanLatticeHittingRecurrence (fun S : Finset (V ⊕ W) => B S.toRight) := {
    expectedFrom := f
    absorbing_zero := by
      intro S hS
      simp [f, recurrenceValue_of_absorbing B S.toRight hS]
    recurrence := by
      intro S hS
      have hproper : S.card < Fintype.card (V ⊕ W) := by
        by_contra h
        have heq := Finset.eq_univ_of_card S (by
          have := Finset.card_le_univ (s := S); omega)
        exact hS (heq.symm ▸ hfull')
      apply (uniform_step_iff f S hproper).mpr
      have hlocal := (canonicalHittingRecurrence B).expectedFrom_uniform_step B hfull
        S.toRight hS
      change recurrenceValue B S.toRight =
        1 + (∑ v : W, recurrenceValue B (insert v S.toRight)) / Fintype.card W at hlocal
      simp only [f, Fintype.sum_sum_type, Finset.toRight_insert_inl,
        Finset.toRight_insert_inr, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_sum]
      field_simp [hnW, hn] at hlocal ⊢
      simp only [Nat.cast_add] at *
      nlinarith }
  rw [← P.expected_empty_eq_pdimClosedForm_all _ hlift hfull']
  change f ∅ = _
  simp [f, Finset.toRight, recurrenceValue_empty_eq_pdimClosedForm B hB hfull]

/-- Non-resolving sets for a conjunction are the union of the two failures. -/
theorem disjointUnion_nonResolvingCount_conjunction_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Finset V → Prop) [DecidablePred A] [DecidablePred B] (k : Nat) :
    nonResolvingCount V (fun S => A S ∧ B S) k ≤
      nonResolvingCount V A k + nonResolvingCount V B k := by
  classical
  have hsets : nonResolvingSubsets V (fun S => A S ∧ B S) k =
      nonResolvingSubsets V A k ∪ nonResolvingSubsets V B k := by
    ext S
    simp only [nonResolvingSubsets, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_union]
    tauto
  change (nonResolvingSubsets _ _ _).card ≤ _
  rw [hsets]
  exact Finset.card_union_le _ _

/-- The finite-profile proof of the upper bound avoids any independence assumptions. -/
theorem disjointUnion_pdim_conjunction_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Finset V → Prop) [DecidablePred A] [DecidablePred B] :
    pdimClosedForm V (fun S => A S ∧ B S) ≤ pdimClosedForm V A + pdimClosedForm V B := by
  classical
  unfold pdimClosedForm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  have hcount : (nonResolvingCount V (fun S => A S ∧ B S) k : Rat) ≤
      (nonResolvingCount V A k : Rat) + nonResolvingCount V B k := by
    exact_mod_cast disjointUnion_nonResolvingCount_conjunction_le A B k
  have hw := le_of_lt (couponWeight_pos (Finset.mem_range.mp hk))
  have hd := le_of_lt (choose_cast_pos (Finset.mem_range.mp hk))
  convert div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcount hw) hd using 1 <;> ring

/-- Theorem 5.5 for arbitrary upward closed families on two finite parts. -/
theorem disjointUnion_pdim_bounds
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Nonempty V] [Nonempty W]
    (A : Finset V → Prop) (B : Finset W → Prop) [DecidablePred A] [DecidablePred B]
    (hA : UpwardClosed A) (hB : UpwardClosed B)
    (hfullA : A Finset.univ) (hfullB : B Finset.univ) :
    let n := Fintype.card V + Fintype.card W
    let a := (n : Rat) / Fintype.card V * pdimClosedForm V A
    let b := (n : Rat) / Fintype.card W * pdimClosedForm W B
    max a b ≤ pdimClosedForm (V ⊕ W) (fun S => A S.toLeft ∧ B S.toRight) ∧
      pdimClosedForm (V ⊕ W) (fun S => A S.toLeft ∧ B S.toRight) ≤ a + b := by
  classical
  have hleft := disjointUnion_pdim_left_scaling (W := W) A hA hfullA
  have hright := disjointUnion_pdim_right_scaling (V := V) B hB hfullB
  constructor
  · apply max_le
    · rw [← hleft]
      exact pdimClosedForm_antitone (fun S hS => hS.1)
    · rw [← hright]
      exact pdimClosedForm_antitone (fun S hS => hS.2)
  · rw [← hleft, ← hright]
    exact disjointUnion_pdim_conjunction_le _ _

/-- A single extra absorbing subset below the full level gives a strict decrease. -/
theorem disjointUnion_pdim_strict_of_witness
    {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Finset V → Prop} [DecidablePred A] [DecidablePred B]
    (hAB : ∀ U, A U → B U) {S : Finset V}
    (hcard : S.card < Fintype.card V) (hB : B S) (hA : ¬ A S) :
    pdimClosedForm V B < pdimClosedForm V A := by
  classical
  apply pdimClosedForm_lt_of_nonResolvingCount_lt
    (fun k _ => nonResolvingCount_antitone hAB k)
  refine ⟨S.card, hcard, ?_⟩
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro U hU
    obtain ⟨hp, hnot⟩ := Finset.mem_filter.mp hU
    exact Finset.mem_filter.mpr ⟨hp, fun h => hnot (hAB U h)⟩
  · intro heq
    have hmem : S ∈ nonResolvingSubsets V A S.card := by
      simp [nonResolvingSubsets, hA]
    rw [← heq] at hmem
    exact (Finset.mem_filter.mp hmem).2 hB

/-- If neither process starts absorbed, the upper conjunction bound is strict. -/
theorem disjointUnion_pdim_conjunction_lt
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A B : Finset V → Prop) [DecidablePred A] [DecidablePred B]
    (hA : ¬ A ∅) (hB : ¬ B ∅) :
    pdimClosedForm V (fun S => A S ∧ B S) < pdimClosedForm V A + pdimClosedForm V B := by
  classical
  have hsum : pdimClosedForm V A + pdimClosedForm V B =
      couponSum (Fintype.card V) (fun k =>
        (nonResolvingCount V A k : Rat) + nonResolvingCount V B k) := by
    simp only [pdimClosedForm, couponSum, mul_add, add_div, Finset.sum_add_distrib]
  rw [hsum, pdimClosedForm_eq_couponSum]
  apply couponSum_lt
  · intro k _
    exact_mod_cast disjointUnion_nonResolvingCount_conjunction_le A B k
  · refine ⟨0, Fintype.card_pos, ?_⟩
    simp [nonResolvingCount, nonResolvingSubsets, Finset.filter_singleton, hA, hB]

/-- The strictness assertion in Theorem 5.5. -/
theorem disjointUnion_pdim_strict_bounds
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Nonempty V] [Nonempty W]
    (A : Finset V → Prop) (B : Finset W → Prop) [DecidablePred A] [DecidablePred B]
    (hA : UpwardClosed A) (hB : UpwardClosed B)
    (hfullA : A Finset.univ) (hfullB : B Finset.univ)
    (hemptyA : ¬ A ∅) (hemptyB : ¬ B ∅) :
    let n := Fintype.card V + Fintype.card W
    let a := (n : Rat) / Fintype.card V * pdimClosedForm V A
    let b := (n : Rat) / Fintype.card W * pdimClosedForm W B
    max a b < pdimClosedForm (V ⊕ W) (fun S => A S.toLeft ∧ B S.toRight) ∧
      pdimClosedForm (V ⊕ W) (fun S => A S.toLeft ∧ B S.toRight) < a + b := by
  classical
  have hleft := disjointUnion_pdim_left_scaling (W := W) A hA hfullA
  have hright := disjointUnion_pdim_right_scaling (V := V) B hB hfullB
  constructor
  · apply max_lt
    · rw [← hleft]
      apply disjointUnion_pdim_strict_of_witness (fun S hS => hS.1)
        (S := (Finset.univ : Finset V).disjSum (∅ : Finset W))
      · simp only [Finset.card_disjSum, Finset.card_univ, Finset.card_empty, add_zero,
          Fintype.card_sum]
        have := Fintype.card_pos (α := W)
        omega
      · simpa only [Finset.toLeft_disjSum] using hfullA
      · intro h
        exact hemptyB (by simpa only [Finset.toRight_disjSum] using h.2)
    · rw [← hright]
      apply disjointUnion_pdim_strict_of_witness (fun S hS => hS.2)
        (S := (∅ : Finset V).disjSum (Finset.univ : Finset W))
      · simp only [Finset.card_disjSum, Finset.card_univ, Finset.card_empty, zero_add,
          Fintype.card_sum]
        have := Fintype.card_pos (α := V)
        omega
      · simpa only [Finset.toRight_disjSum] using hfullB
      · intro h
        exact hemptyA (by simpa only [Finset.toLeft_disjSum] using h.1)
  · rw [← hleft, ← hright]
    exact disjointUnion_pdim_conjunction_lt _ _ (by simpa using hemptyA)
      (by simpa using hemptyB)

/-- An initially absorbed second part contributes only the slowing factor. -/
theorem disjointUnion_pdim_absorbed_right
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty V]
    (A : Finset V → Prop) (B : Finset W → Prop) [DecidablePred A] [DecidablePred B]
    (hA : UpwardClosed A) (hB : UpwardClosed B)
    (hfullA : A Finset.univ) (hemptyB : B ∅) :
    pdimClosedForm (V ⊕ W) (fun S => A S.toLeft ∧ B S.toRight) =
      ((Fintype.card V + Fintype.card W : Nat) : Rat) / Fintype.card V *
        pdimClosedForm V A := by
  classical
  have hall : ∀ U, B U := fun U => hB (Finset.empty_subset U) hemptyB
  rw [pdimClosedForm_congr (B := fun S => A S.toLeft)
    (fun S => by simp only [hall S.toRight, and_true])]
  exact disjointUnion_pdim_left_scaling A hA hfullA

/-- The without-replacement profile functional is the next coupon functional
when the top coefficient vanishes. -/
theorem disjointUnion_without_functional_eq_coupon (n : Nat) (P : Polynomial Int)
    (htop : P.coeff n = 0) :
    withoutReplacementSum n (fun k => (P.coeff k : Rat)) =
      couponPolynomialFunctional (n + 1) P := by
  unfold couponPolynomialFunctional
  rw [couponSum_eq_sum_div_choose_pred (by omega)]
  simp only [Nat.add_sub_cancel, Finset.sum_range_succ, htop, Int.cast_zero, zero_div, add_zero]
  rfl

/-- The no-constraint family contributes the full subset polynomial. -/
theorem disjointUnion_true_polynomial {U : Type*} [Fintype U] [DecidableEq U] :
    resolvingPolynomial U (fun _ => True) =
      (1 + Polynomial.X : Polynomial Int) ^ Fintype.card U := by
  have h := resolvingPolynomial_add_nonResolvingPolynomial (V := U) (fun _ => True)
  simpa [nonResolvingPolynomial, resolvingPolynomial] using h

/-- Failure in the first part, with the second part unrestricted. -/
theorem disjointUnion_nonResolvingPolynomial_left
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : Finset V → Prop) [DecidablePred A] :
    nonResolvingPolynomial (V ⊕ W) (fun S => A S.toLeft) =
      nonResolvingPolynomial V A * (1 + Polynomial.X : Polynomial Int) ^ Fintype.card W := by
  unfold nonResolvingPolynomial
  rw [disjointUnion_resolvingPolynomial_product (fun S => ¬ A S) (fun _ => True)
    _ (fun _ => by simp), disjointUnion_true_polynomial]

/-- Failure in the second part, with the first part unrestricted. -/
theorem disjointUnion_nonResolvingPolynomial_right
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (B : Finset W → Prop) [DecidablePred B] :
    nonResolvingPolynomial (V ⊕ W) (fun S => B S.toRight) =
      (1 + Polynomial.X : Polynomial Int) ^ Fintype.card V * nonResolvingPolynomial W B := by
  unfold nonResolvingPolynomial
  rw [disjointUnion_resolvingPolynomial_product (fun _ => True) (fun S => ¬ B S)
    _ (fun _ => by simp), disjointUnion_true_polynomial]

noncomputable def disjointUnion_withoutValue (U : Type*) [Fintype U] [DecidableEq U]
    (A : Finset U → Prop) [DecidablePred A] : Rat :=
  withoutReplacementSum (Fintype.card U) (fun k => (nonResolvingCount U A k : Rat))

/-- The expected permutation hitting time has the coefficient functional form. -/
theorem disjointUnion_withoutValue_eq_functional
    {U : Type*} [Fintype U] [DecidableEq U] (A : Finset U → Prop) [DecidablePred A]
    (hfull : A Finset.univ) :
    disjointUnion_withoutValue U A =
      couponPolynomialFunctional (Fintype.card U + 1) (nonResolvingPolynomial U A) := by
  unfold disjointUnion_withoutValue
  simpa only [coeff_nonResolvingPolynomial, Int.cast_natCast] using
    disjointUnion_without_functional_eq_coupon _ (nonResolvingPolynomial U A)
      (coeff_nonResolvingPolynomial_eq_zero_of_card_le A hfull le_rfl)

/-- Positivity of the without-replacement profile weights gives monotonicity. -/
theorem disjointUnion_withoutValue_antitone
    {U : Type*} [Fintype U] [DecidableEq U]
    {A B : Finset U → Prop} [DecidablePred A] [DecidablePred B]
    (hAB : ∀ S, A S → B S) :
    disjointUnion_withoutValue U B ≤ disjointUnion_withoutValue U A := by
  apply withoutReplacementSum_mono
  intro k _
  exact_mod_cast nonResolvingCount_antitone hAB k

/-- The without-replacement upper union bound before slowing factors are evaluated. -/
theorem disjointUnion_withoutValue_conjunction_le
    {U : Type*} [Fintype U] [DecidableEq U]
    (A B : Finset U → Prop) [DecidablePred A] [DecidablePred B] :
    disjointUnion_withoutValue U (fun S => A S ∧ B S) ≤
      disjointUnion_withoutValue U A + disjointUnion_withoutValue U B := by
  unfold disjointUnion_withoutValue
  have hsum : withoutReplacementSum (Fintype.card U) (fun k => (nonResolvingCount U A k : Rat)) +
      withoutReplacementSum (Fintype.card U) (fun k => (nonResolvingCount U B k : Rat)) =
      withoutReplacementSum (Fintype.card U) (fun k =>
        (nonResolvingCount U A k : Rat) + nonResolvingCount U B k) := by
    simp only [withoutReplacementSum, add_div, Finset.sum_add_distrib]
  rw [hsum]
  apply withoutReplacementSum_mono
  intro k _
  exact_mod_cast disjointUnion_nonResolvingCount_conjunction_le A B k

namespace Graph
open SimpleGraph
variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-- A walk of a disjoint union cannot leave its left summand. -/
def disjointWalkLeft : {u v : V} → (G ⊕g H).Walk (.inl u) (.inl v) → G.Walk u v
  | _, _, .nil => .nil
  | _, _, @SimpleGraph.Walk.cons _ _ _ (.inl _) _ h p =>
      .cons h (disjointWalkLeft p)
  | _, _, @SimpleGraph.Walk.cons _ _ _ (.inr _) _ h _ => False.elim (by simpa using h)

@[simp] theorem disjointWalkLeft_length : {u v : V} →
    (p : (G ⊕g H).Walk (.inl u) (.inl v)) →
    (disjointWalkLeft G H p).length = p.length
  | _, _, .nil => by simp [disjointWalkLeft] 
  | _, _, @SimpleGraph.Walk.cons _ _ _ (.inl _) _ h p => by
      simp only [disjointWalkLeft, Walk.length_cons]
      rw [disjointWalkLeft_length p]
  | _, _, @SimpleGraph.Walk.cons _ _ _ (.inr _) _ h _ => False.elim (by simpa using h)

 theorem disjointUnion_edist_inl (u v : V) :
    (G ⊕g H).edist (.inl u) (.inl v) = G.edist u v := by
  apply le_antisymm
  · unfold SimpleGraph.edist
    apply le_iInf
    intro p
    exact iInf_le_of_le (p.map (Embedding.sumInl : G ↪g G ⊕g H).toHom)
      (le_of_eq (congrArg (Nat.cast : Nat → ℕ∞) (Walk.length_map _ p)))
  · unfold SimpleGraph.edist
    apply le_iInf
    intro p
    exact iInf_le_of_le (disjointWalkLeft G H p) (by simp)

 theorem disjointUnion_edist_inl_inr (u : V) (v : W) :
    (G ⊕g H).edist (.inl u) (.inr v) = ⊤ :=
  edist_eq_top_of_not_reachable (not_reachable_sum_inl_inr u v)

/-- A walk of a disjoint union cannot leave its right summand. -/
def disjointWalkRight : {u v : W} → (G ⊕g H).Walk (.inr u) (.inr v) → H.Walk u v
  | _, _, .nil => .nil
  | _, _, @SimpleGraph.Walk.cons _ _ _ (.inr _) _ h p =>
      .cons h (disjointWalkRight p)
  | _, _, @SimpleGraph.Walk.cons _ _ _ (.inl _) _ h _ => False.elim (by simpa using h)

@[simp] theorem disjointWalkRight_length : {u v : W} →
    (p : (G ⊕g H).Walk (.inr u) (.inr v)) →
    (disjointWalkRight G H p).length = p.length
  | _, _, .nil => by simp [disjointWalkRight]
  | _, _, @SimpleGraph.Walk.cons _ _ _ (.inr _) _ h p => by
      simp only [disjointWalkRight, Walk.length_cons]
      rw [disjointWalkRight_length p]
  | _, _, @SimpleGraph.Walk.cons _ _ _ (.inl _) _ h _ => False.elim (by simpa using h)

 theorem disjointUnion_edist_inr (u v : W) :
    (G ⊕g H).edist (.inr u) (.inr v) = H.edist u v := by
  apply le_antisymm
  · unfold SimpleGraph.edist
    apply le_iInf
    intro p
    exact iInf_le_of_le (p.map (Embedding.sumInr : H ↪g G ⊕g H).toHom)
      (le_of_eq (congrArg (Nat.cast : Nat → ℕ∞) (Walk.length_map _ p)))
  · unfold SimpleGraph.edist
    apply le_iInf
    intro p
    exact iInf_le_of_le (disjointWalkRight G H p) (by simp)

 theorem disjointUnion_extendedVertexSystem :
    extendedVertexSystem (G ⊕g H) = (extendedVertexSystem G).sum (extendedVertexSystem H) := by
  ext s x
  cases s <;> cases x
  · exact disjointUnion_edist_inl G H _ _
  · exact disjointUnion_edist_inl_inr G H _ _
  · change (G ⊕g H).edist _ _ = ⊤
    rw [edist_comm]
    exact disjointUnion_edist_inl_inr G H _ _
  · exact disjointUnion_edist_inr G H _ _

/-- Actual extended edge distances under the canonical edge equivalence. -/
theorem disjointUnion_extendedEdge_observation (s : V ⊕ W) (e : (G ⊕g H).edgeSet) :
    extendedEdgeDist (G ⊕g H) s e =
      ((extendedEdgeSystem G).sum (extendedEdgeSystem H)).dist s
        (edgeSetSumEquiv e) := by
  obtain ⟨a, b, hab, rfl⟩ := exists_edge_endpoints (G ⊕g H) e
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      cases s with
      | inl s =>
        change min ((G ⊕g H).edist (.inl s) (.inl a))
          ((G ⊕g H).edist (.inl s) (.inl b)) = min (G.edist s a) (G.edist s b)
        rw [disjointUnion_edist_inl, disjointUnion_edist_inl]
      | inr s =>
        change min ((G ⊕g H).edist (.inr s) (.inl a))
          ((G ⊕g H).edist (.inr s) (.inl b)) = ⊤
        rw [edist_comm, disjointUnion_edist_inl_inr, edist_comm,
          disjointUnion_edist_inl_inr, min_self]
    | inr b => exact False.elim (by simpa using hab)
  | inr a =>
    cases b with
    | inl b => exact False.elim (by simpa using hab)
    | inr b =>
      cases s with
      | inl s =>
        change min ((G ⊕g H).edist (.inl s) (.inr a))
          ((G ⊕g H).edist (.inl s) (.inr b)) = ⊤
        rw [disjointUnion_edist_inl_inr, disjointUnion_edist_inl_inr, min_self]
      | inr s =>
        change min ((G ⊕g H).edist (.inr s) (.inr a))
          ((G ⊕g H).edist (.inr s) (.inr b)) = min (H.edist s a) (H.edist s b)
        rw [disjointUnion_edist_inr, disjointUnion_edist_inr]

/-- Canonical object labeling for mixed objects of an actual disjoint union. -/
def disjointUnion_mixedObjectEquiv :
    MixedObject (G ⊕g H) ≃ MixedObject G ⊕ MixedObject H where
  toFun
    | .vertex (.inl v) => .inl (.vertex v)
    | .vertex (.inr w) => .inr (.vertex w)
    | .edge e => match edgeSetSumEquiv e with
      | .inl e => .inl (.edge e)
      | .inr e => .inr (.edge e)
  invFun
    | .inl (.vertex v) => .vertex (.inl v)
    | .inr (.vertex w) => .vertex (.inr w)
    | .inl (.edge e) => .edge (edgeSetSumEquiv.symm (.inl e))
    | .inr (.edge e) => .edge (edgeSetSumEquiv.symm (.inr e))
  left_inv := by
    intro x
    cases x with
    | vertex v => cases v <;> rfl
    | edge e =>
      dsimp only
      cases he : edgeSetSumEquiv e <;> simp only [he]
      all_goals
        apply congrArg ResolverSystem.MixedObj.edge
        rw [← he, Equiv.symm_apply_apply]
  right_inv := by
    rintro (x | x) <;> cases x <;>
      simp [Equiv.apply_symm_apply]

 theorem disjointUnion_extendedMixed_observation (s : V ⊕ W) (x : MixedObject (G ⊕g H)) :
    (extendedMixedSystem (G ⊕g H)).dist s x =
      ((extendedMixedSystem G).sum (extendedMixedSystem H)).dist s
        (disjointUnion_mixedObjectEquiv G H x) := by
  cases x with
  | vertex v =>
    cases s <;> cases v
    · exact disjointUnion_edist_inl G H _ _
    · exact disjointUnion_edist_inl_inr G H _ _
    · change (G ⊕g H).edist _ _ = ⊤
      rw [edist_comm]
      exact disjointUnion_edist_inl_inr G H _ _
    · exact disjointUnion_edist_inr G H _ _
  | edge e =>
    have hd := disjointUnion_extendedEdge_observation G H s e
    cases s <;> cases he : edgeSetSumEquiv e <;>
      simpa [extendedMixedSystem, disjointUnion_mixedObjectEquiv,
        ExtendedResolverSystem.sum, he, extendedEdgeSystem] using hd

 theorem disjointUnion_extendedEdge_resolving_iff (S : Finset (V ⊕ W)) :
    (extendedEdgeSystem (G ⊕g H)).Resolving S ↔
      ((extendedEdgeSystem G).sum (extendedEdgeSystem H)).Resolving S :=
  ExtendedResolverSystem.resolving_iff_object_equiv _ _ edgeSetSumEquiv
    (disjointUnion_extendedEdge_observation G H) S

 theorem disjointUnion_extendedMixed_resolving_iff (S : Finset (V ⊕ W)) :
    (extendedMixedSystem (G ⊕g H)).Resolving S ↔
      ((extendedMixedSystem G).sum (extendedMixedSystem H)).Resolving S :=
  ExtendedResolverSystem.resolving_iff_object_equiv _ _ (disjointUnion_mixedObjectEquiv G H)
    (disjointUnion_extendedMixed_observation G H) S

/-- The three notions share one extended-distance disjoint-union theorem. -/
inductive UnionNotion where
  | standard | edge | mixed

def UnionNotion.Objects (q : UnionNotion) {V : Type*} (G : SimpleGraph V) : Type _ :=
  match q with
  | .standard => V
  | .edge => G.edgeSet
  | .mixed => MixedObject G

noncomputable def UnionNotion.system (q : UnionNotion) {V : Type*} (G : SimpleGraph V) :
    ExtendedResolverSystem V (q.Objects G) :=
  match q with
  | .standard => extendedVertexSystem G
  | .edge => extendedEdgeSystem G
  | .mixed => extendedMixedSystem G

noncomputable def UnionNotion.component (q : UnionNotion) {V : Type*} (G : SimpleGraph V) :
    q.Objects G → G.ConnectedComponent :=
  match q with
  | .standard => G.connectedComponentMk
  | .edge => edgeComponent G
  | .mixed => mixedComponent G

theorem UnionNotion.finite_iff (q : UnionNotion) {V : Type*} (G : SimpleGraph V)
    (s : V) (x : q.Objects G) :
    (q.system G).dist s x ≠ ⊤ ↔ G.connectedComponentMk s = q.component G x := by
  cases q with
  | standard => exact extendedVertex_finite_iff G s x
  | edge => exact extendedEdge_finite_iff G s x
  | mixed => exact extendedMixed_finite_iff G s x

/-- Exactly the manuscript's condition that there is no component with one object. -/
def UnionNotion.NoTrivial (q : UnionNotion) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ c, ¬ ExtendedResolverSystem.TrivialBlock (q.component G) c

theorem UnionNotion.full_resolving (q : UnionNotion) {V : Type*} [Fintype V]
    (G : SimpleGraph V) : (q.system G).Resolving Finset.univ := by
  cases q with
  | standard => exact full_extendedVertex_resolving G
  | edge => exact full_extendedEdge_resolving G
  | mixed => exact full_extendedMixed_resolving G

/-- Lemma 5.1 simultaneously for standard, edge and mixed graph resolution. -/
theorem UnionNotion.resolving_iff_blockwise (q : UnionNotion) {V : Type*}
    (G : SimpleGraph V) (S : Finset V) :
    (q.system G).Resolving S ↔
      (∀ c, (q.system G).BlockResolving G.connectedComponentMk (q.component G) S c) ∧
        ExtendedResolverSystem.AtMostOneMissedTrivial G.connectedComponentMk
          (q.component G) S :=
  ExtendedResolverSystem.resolving_iff_blockwise _ _ _ (q.finite_iff G) S

/-- Proposition 5.2: the qualified graph union rule for all three notions. -/
theorem UnionNotion.disjointUnion_resolving_iff (q : UnionNotion)
    (htriv : q.NoTrivial G ∨ q.NoTrivial H) (S : Finset (V ⊕ W)) :
    (q.system (G ⊕g H)).Resolving S ↔
      (q.system G).Resolving S.toLeft ∧ (q.system H).Resolving S.toRight := by
  have hgeneric := ExtendedResolverSystem.sum_resolving_iff_of_no_trivial
    (q.system G) (q.system H) G.connectedComponentMk (q.component G)
    H.connectedComponentMk (q.component H) (q.finite_iff G) (q.finite_iff H) htriv S
  cases q with
  | standard =>
    rw [show UnionNotion.system .standard (G ⊕g H) =
      (extendedVertexSystem G).sum (extendedVertexSystem H) from
      disjointUnion_extendedVertexSystem G H]
    exact hgeneric
  | edge => exact (disjointUnion_extendedEdge_resolving_iff G H S).trans hgeneric
  | mixed => exact (disjointUnion_extendedMixed_resolving_iff G H S).trans hgeneric

noncomputable def UnionNotion.polynomial (q : UnionNotion) {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Polynomial Int := by
  classical
  exact resolvingPolynomial V (q.system G).Resolving

noncomputable def UnionNotion.pdim (q : UnionNotion) {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Rat := by
  classical
  exact pdimClosedForm V (q.system G).Resolving

/-- The natural-distance system that `q.system G` agrees with on a connected graph. -/
noncomputable def UnionNotion.connectedSystem (q : UnionNotion) {V : Type*}
    (G : SimpleGraph V) : ResolverSystem V (q.Objects G) :=
  match q with
  | .standard => vertexSystem G
  | .edge => edgeSystem G
  | .mixed => mixedSystem G

theorem UnionNotion.resolving_iff_connectedSystem (q : UnionNotion) (hc : G.Connected)
    (S : Finset V) : (q.system G).Resolving S ↔ (q.connectedSystem G).Resolving S := by
  cases q with
  | standard => exact extendedVertex_resolving_iff_connected G hc S
  | edge => exact extendedEdge_resolving_iff_connected G hc S
  | mixed => exact extendedMixed_resolving_iff_connected G hc S

theorem UnionNotion.polynomial_eq_connectedSystem [Fintype V] [DecidableEq V]
    (q : UnionNotion) (hc : G.Connected) :
    q.polynomial G = resolvingPolynomial V (q.connectedSystem G).Resolving :=
  resolvingPolynomial_congr (q.resolving_iff_connectedSystem G hc)

/-- On a connected graph, the extended-distance value used for unions equals the
natural-distance closed form used for connected graphs. -/
theorem UnionNotion.pdim_eq_connectedSystem [Fintype V] [DecidableEq V]
    (q : UnionNotion) (hc : G.Connected) :
    q.pdim G = pdimClosedForm V (q.connectedSystem G).Resolving :=
  pdimClosedForm_congr (q.resolving_iff_connectedSystem G hc)

theorem UnionNotion.standard_pdim_eq_connected [Fintype V] [DecidableEq V]
    (hc : G.Connected) :
    UnionNotion.standard.pdim G = pdimClosedForm V (vertexSystem G).Resolving :=
  UnionNotion.standard.pdim_eq_connectedSystem G hc

theorem UnionNotion.edge_pdim_eq_connected [Fintype V] [DecidableEq V]
    (hc : G.Connected) :
    UnionNotion.edge.pdim G = pdimClosedForm V (edgeSystem G).Resolving :=
  UnionNotion.edge.pdim_eq_connectedSystem G hc

theorem UnionNotion.mixed_pdim_eq_connected [Fintype V] [DecidableEq V]
    (hc : G.Connected) :
    UnionNotion.mixed.pdim G = mixedPDimClosedForm G :=
  pdimClosedForm_congr (UnionNotion.mixed.resolving_iff_connectedSystem G hc)

/-- Proposition 5.2, for actual graphs and their resolving polynomials. -/
theorem UnionNotion.disjointUnion_polynomial [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (q : UnionNotion)
    (htriv : q.NoTrivial G ∨ q.NoTrivial H) :
    q.polynomial (G ⊕g H) = q.polynomial G * q.polynomial H := by
  classical
  exact disjointUnion_resolvingPolynomial_product _ _ _
    (q.disjointUnion_resolving_iff G H htriv)

/-- Corollary 5.3: the harmonic-minus-functional union formula. -/
theorem UnionNotion.disjointUnion_pdim [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (q : UnionNotion)
    (htriv : q.NoTrivial G ∨ q.NoTrivial H) :
    q.pdim (G ⊕g H) =
      ((Fintype.card V + Fintype.card W : Nat) : Rat) *
        harmonic (Fintype.card V + Fintype.card W) -
      couponPolynomialFunctional (Fintype.card V + Fintype.card W)
        (q.polynomial G * q.polynomial H) := by
  classical
  change pdimClosedForm (V ⊕ W) _ = _
  rw [pdimClosedForm_eq_harmonic_sub_functional]
  change _ - couponPolynomialFunctional _ (q.polynomial (G ⊕g H)) = _
  rw [q.disjointUnion_polynomial G H htriv, Fintype.card_sum]

/-- All actual objects belong to a component containing a vertex landmark. -/
theorem UnionNotion.object_supported (q : UnionNotion) {V : Type*} (G : SimpleGraph V)
    (x : q.Objects G) : ∃ s, G.connectedComponentMk s = q.component G x := by
  cases q with
  | standard => exact ⟨x, rfl⟩
  | edge =>
    obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G x
    exact ⟨u, (edgeComponent_edgeOfAdj G huv).symm⟩
  | mixed =>
    cases x with
    | vertex v => exact ⟨v, rfl⟩
    | edge e =>
      obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
      exact ⟨u, (edgeComponent_edgeOfAdj G huv).symm⟩

/-- Object transport for a graph union, before imposing any qualification. -/
theorem UnionNotion.disjointUnion_sum_resolving_iff (q : UnionNotion)
    (S : Finset (V ⊕ W)) :
    (q.system (G ⊕g H)).Resolving S ↔ ((q.system G).sum (q.system H)).Resolving S := by
  cases q with
  | standard =>
    rw [show UnionNotion.system .standard (G ⊕g H) =
      (extendedVertexSystem G).sum (extendedVertexSystem H) from
      disjointUnion_extendedVertexSystem G H]
    rfl
  | edge => exact disjointUnion_extendedEdge_resolving_iff G H S
  | mixed => exact disjointUnion_extendedMixed_resolving_iff G H S

/-- Proposition 5.2 including its failure statement: the qualification is exact. -/
theorem UnionNotion.disjointUnion_polynomial_eq_iff [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (q : UnionNotion) :
    q.polynomial (G ⊕g H) = q.polynomial G * q.polynomial H ↔
      q.NoTrivial G ∨ q.NoTrivial H := by
  classical
  constructor
  · intro heq
    by_contra htriv
    push Not at htriv
    obtain ⟨i, hi⟩ : ∃ i, ExtendedResolverSystem.TrivialBlock (q.component G) i := by
      simpa only [UnionNotion.NoTrivial, not_forall, not_not] using htriv.1
    obtain ⟨j, hj⟩ : ∃ j, ExtendedResolverSystem.TrivialBlock (q.component H) j := by
      simpa only [UnionNotion.NoTrivial, not_forall, not_not] using htriv.2
    obtain ⟨hS, hMS⟩ := ExtendedResolverSystem.resolving_omit_trivial
      (q.system G) G.connectedComponentMk (q.component G) (q.finite_iff G)
      (q.object_supported G) (q.full_resolving G) hi
    obtain ⟨hT, hNT⟩ := ExtendedResolverSystem.resolving_omit_trivial
      (q.system H) H.connectedComponentMk (q.component H) (q.finite_iff H)
      (q.object_supported H) (q.full_resolving H) hj
    apply ExtendedResolverSystem.sum_polynomial_ne_product_of_unseen
      (q.system G) (q.system H) hS hT hMS hNT
    change resolvingPolynomial (V ⊕ W) _ = _ at heq ⊢
    rw [← resolvingPolynomial_congr (q.disjointUnion_sum_resolving_iff G H)]
    exact heq
  · exact q.disjointUnion_polynomial G H

/-- Theorem 5.5 for the actual standard, edge, or mixed graph process. -/
theorem UnionNotion.disjointUnion_bounds [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Nonempty V] [Nonempty W] (q : UnionNotion)
    (htriv : q.NoTrivial G ∨ q.NoTrivial H) :
    let n := Fintype.card V + Fintype.card W
    let a := (n : Rat) / Fintype.card V * q.pdim G
    let b := (n : Rat) / Fintype.card W * q.pdim H
    max a b ≤ q.pdim (G ⊕g H) ∧ q.pdim (G ⊕g H) ≤ a + b := by
  classical
  have hcongr := pdimClosedForm_congr (q.disjointUnion_resolving_iff G H htriv)
  change _ ≤ pdimClosedForm (V ⊕ W) _ ∧ pdimClosedForm (V ⊕ W) _ ≤ _
  rw [hcongr]
  exact disjointUnion_pdim_bounds (q.system G).Resolving (q.system H).Resolving
    (q.system G).resolving_upwardClosed (q.system H).resolving_upwardClosed
    (q.full_resolving G) (q.full_resolving H)

/-- Strictness of both graph-union bounds when neither part resolves at time zero. -/
theorem UnionNotion.disjointUnion_strict_bounds [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Nonempty V] [Nonempty W] (q : UnionNotion)
    (htriv : q.NoTrivial G ∨ q.NoTrivial H)
    (hemptyG : ¬ (q.system G).Resolving ∅) (hemptyH : ¬ (q.system H).Resolving ∅) :
    let n := Fintype.card V + Fintype.card W
    let a := (n : Rat) / Fintype.card V * q.pdim G
    let b := (n : Rat) / Fintype.card W * q.pdim H
    max a b < q.pdim (G ⊕g H) ∧ q.pdim (G ⊕g H) < a + b := by
  classical
  have hcongr := pdimClosedForm_congr (q.disjointUnion_resolving_iff G H htriv)
  change _ < pdimClosedForm (V ⊕ W) _ ∧ pdimClosedForm (V ⊕ W) _ < _
  rw [hcongr]
  exact disjointUnion_pdim_strict_bounds (q.system G).Resolving (q.system H).Resolving
    (q.system G).resolving_upwardClosed (q.system H).resolving_upwardClosed
    (q.full_resolving G) (q.full_resolving H) hemptyG hemptyH

/-- The scalar defined above is the integral of the actual infinite i.i.d.
first resolution time, including for disconnected graphs. -/
theorem UnionNotion.integral_hittingTime [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (q : UnionNotion) :
    (∫ ω, (unboundedHittingTime (q.system G).Resolving ∅ ω).toReal ∂iidDrawMeasure V) =
      (q.pdim G : Real) := by
  classical
  exact integral_hittingTime_eq_pdimClosedForm _ (q.system G).resolving_upwardClosed
    (q.full_resolving G)

/-- Corollary 5.3 as an expectation of the actual disjoint-graph marking process. -/
theorem UnionNotion.disjointUnion_integral_hittingTime [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Nonempty V]
    [MeasurableSpace (V ⊕ W)] [MeasurableSingletonClass (V ⊕ W)] (q : UnionNotion)
    (htriv : q.NoTrivial G ∨ q.NoTrivial H) :
    (∫ ω, (unboundedHittingTime (q.system (G ⊕g H)).Resolving ∅ ω).toReal
      ∂iidDrawMeasure (V ⊕ W)) =
      (((Fintype.card V + Fintype.card W : Nat) : Rat) *
        harmonic (Fintype.card V + Fintype.card W) -
      couponPolynomialFunctional (Fintype.card V + Fintype.card W)
        (q.polynomial G * q.polynomial H) : Rat) := by
  rw [q.integral_hittingTime, q.disjointUnion_pdim G H htriv]

/-- A one-vertex graph starts resolved for each of the three notions. -/
theorem UnionNotion.singleton_empty_resolving (q : UnionNotion) {W : Type*}
    [Subsingleton W] (H : SimpleGraph W) : (q.system H).Resolving ∅ := by
  have noedge : ∀ e : H.edgeSet, False := by
    intro e
    obtain ⟨u, v, huv, _⟩ := exists_edge_endpoints H e
    exact huv.ne (Subsingleton.elim _ _)
  cases q with
  | standard => intro x y hxy; exact False.elim (hxy (Subsingleton.elim (α := W) _ _))
  | edge => intro x; exact False.elim (noedge x)
  | mixed =>
    rintro (x | x) (y | y) hxy
    · exact False.elim (hxy (congrArg ResolverSystem.MixedObj.vertex (Subsingleton.elim _ _)))
    · exact False.elim (noedge y)
    · exact False.elim (noedge x)
    · exact False.elim (noedge x)

/-- The equality case of Theorem 5.5 for adjoining an isolated vertex. -/
theorem UnionNotion.disjointUnion_singleton_pdim [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Unique W] (q : UnionNotion)
    (htriv : q.NoTrivial G ∨ q.NoTrivial H) :
    q.pdim (G ⊕g H) = ((Fintype.card V + 1 : Nat) : Rat) / Fintype.card V * q.pdim G := by
  classical
  change pdimClosedForm (V ⊕ W) _ = _
  rw [pdimClosedForm_congr (q.disjointUnion_resolving_iff G H htriv)]
  have h := disjointUnion_pdim_absorbed_right (q.system G).Resolving
    (q.system H).Resolving (q.system G).resolving_upwardClosed
    (q.system H).resolving_upwardClosed (q.full_resolving G) (q.singleton_empty_resolving H)
  simpa only [Fintype.card_unique, UnionNotion.pdim] using h

/-- A finite certificate for a proposed shortest-walk distance table. -/
theorem disjointUnion_edist_eq_table {U : Type*} (K : SimpleGraph U) (d : U → U → Nat)
    (hzero : ∀ u v, d u v = 0 ↔ u = v)
    (hstep : ∀ u v, u ≠ v → ∃ w, K.Adj u w ∧ d w v + 1 = d u v)
    (hlip : ∀ u w v, K.Adj u w → d u v ≤ d w v + 1)
    (u v : U) : K.edist u v = (d u v : ℕ∞) := by
  have hex : ∀ n u v, d u v = n → ∃ p : K.Walk u v, p.length = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u v hn
      by_cases huv : u = v
      · subst v
        have hn0 : n = 0 := hn.symm.trans ((hzero u u).mpr rfl)
        exact ⟨.nil, by simp only [Walk.length_nil]; omega⟩
      · obtain ⟨w, huw, hd⟩ := hstep u v huv
        obtain ⟨p, hp⟩ := ih (d w v) (by omega) w v rfl
        exact ⟨.cons huw p, by simp only [Walk.length_cons]; omega⟩
  have hlo : ∀ {a b : U} (p : K.Walk a b), d a b ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp [(hzero _ _).mpr rfl]
    | @cons a w b haw p ih =>
      have hh := hlip a w b haw
      simp only [Walk.length_cons]
      omega
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hex (d u v) u v rfl
    simpa only [hp] using p.edist_le
  · unfold SimpleGraph.edist
    apply le_iInf
    intro p
    exact_mod_cast hlo p

/-- A certified table gives the same standard resolving family as graph distances. -/
theorem disjointUnion_standard_table_resolving_iff {U : Type*} (K : SimpleGraph U)
    (d : U → U → Nat) (hd : ∀ u v, K.edist u v = (d u v : ℕ∞)) (S : Finset U) :
    (extendedVertexSystem K).Resolving S ↔ (⟨d⟩ : ResolverSystem U U).Resolving S := by
  constructor
  · intro h x y hxy
    obtain ⟨s, hs, hneq⟩ := h x y hxy
    exact ⟨s, hs, fun heq => hneq (by
      change K.edist s x = K.edist s y
      change d s x = d s y at heq
      rw [hd, hd, heq])⟩
  · intro h x y hxy
    obtain ⟨s, hs, hneq⟩ := h x y hxy
    refine ⟨s, hs, ?_⟩
    change K.edist s x ≠ K.edist s y
    rw [hd, hd]
    intro heq
    exact hneq (by exact_mod_cast heq)

/-- Isolated vertices must all be marked except possibly one. -/
theorem disjointUnion_isolates_resolving_iff {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) : (extendedVertexSystem (⊥ : SimpleGraph U)).Resolving S ↔
      Fintype.card U - 1 ≤ S.card := by
  classical
  constructor
  · intro hS
    by_contra hcard
    have htwo : 1 < ((Finset.univ : Finset U) \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp htwo
    obtain ⟨s, hs, hd⟩ := hS u v huv
    have hsu : s ≠ u := by intro he; exact (Finset.mem_sdiff.mp hu).2 (he ▸ hs)
    have hsv : s ≠ v := by intro he; exact (Finset.mem_sdiff.mp hv).2 (he ▸ hs)
    exact hd (by simp [extendedVertexSystem, edist_bot_of_ne hsu, edist_bot_of_ne hsv])
  · intro hcard x y hxy
    have hmiss : ((Finset.univ : Finset U) \ S).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      omega
    by_cases hx : x ∈ S
    · exact ⟨x, hx, by simp [extendedVertexSystem, edist_bot_of_ne hxy]⟩
    · have hy : y ∈ S := by
        by_contra hy
        exact hxy (Finset.card_le_one.mp hmiss x (by simp [hx]) y (by simp [hy]))
      exact ⟨y, hy, by simp [extendedVertexSystem, edist_bot_of_ne hxy.symm]⟩

private theorem disjointUnion_count_card_threshold {U : Type*} [Fintype U] [DecidableEq U]
    (A : Finset U → Prop) (m : Nat) (hA : ∀ S, A S ↔ m ≤ S.card) (k : Nat) :
    resolvingCount U A k = if m ≤ k then Nat.choose (Fintype.card U) k else 0 := by
  classical
  unfold resolvingCount
  by_cases hk : m ≤ k
  · rw [if_pos hk]
    have hfilter : ((Finset.univ : Finset U).powersetCard k).filter A =
        (Finset.univ : Finset U).powersetCard k := by
      apply Finset.filter_eq_self.mpr
      intro S hS
      exact (hA S).mpr (by simpa only [(Finset.mem_powersetCard.mp hS).2] using hk)
    rw [hfilter, Finset.card_powersetCard, Finset.card_univ]
  · rw [if_neg hk]
    have hfilter : ((Finset.univ : Finset U).powersetCard k).filter A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hp, hAS⟩ := Finset.mem_filter.mp hS
      exact hk (by simpa only [(Finset.mem_powersetCard.mp hp).2] using (hA S).mp hAS)
    simp [hfilter]

/-- The corrected factor for `k` isolated vertices in Section 5. -/
theorem disjointUnion_isolates_polynomial {U : Type*} [Fintype U] [DecidableEq U]
    (hn : 0 < Fintype.card U) :
    UnionNotion.standard.polynomial (⊥ : SimpleGraph U) =
      (Fintype.card U : Polynomial Int) * Polynomial.X ^ (Fintype.card U - 1) +
        Polynomial.X ^ Fintype.card U := by
  classical
  change resolvingPolynomial U (extendedVertexSystem (⊥ : SimpleGraph U)).Resolving = _
  ext k
  rw [coeff_resolvingPolynomial, disjointUnion_count_card_threshold _ _
    disjointUnion_isolates_resolving_iff]
  simp only [Polynomial.coeff_add, Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hne : Fintype.card U - 1 ≠ Fintype.card U := by omega
  by_cases hkpred : k = Fintype.card U - 1
  · subst k
    have hchoose : Nat.choose (Fintype.card U) (Fintype.card U - 1) = Fintype.card U := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
      rw [hm]
      simp [Nat.choose_succ_self_right]
    simp [hchoose, hne, Ne.symm hne]
  · by_cases hk : k = Fintype.card U
    · subst k
      simp [Nat.sub_le, hne, Ne.symm hne]
    · by_cases hsmall : k < Fintype.card U - 1
      · simp [Nat.not_le.mpr hsmall, hkpred, hk, Ne.symm hkpred, Ne.symm hk]
      · have hlarge : Fintype.card U < k := by omega
        simp [Nat.choose_eq_zero_of_lt hlarge, hkpred, hk, Ne.symm hkpred, Ne.symm hk]

namespace UnionExamples

/-- The six-vertex tree in Example 5.4, encoded by its proposed distance table. -/
def firstTable : Fin 6 → Fin 6 → Nat :=
  ![![0, 1, 2, 3, 1, 1], ![1, 0, 1, 2, 2, 2], ![2, 1, 0, 1, 3, 3],
    ![3, 2, 1, 0, 4, 4], ![1, 2, 3, 4, 0, 2], ![1, 2, 3, 4, 2, 0]]

/-- The second six-vertex graph in Example 5.4. -/
def secondTable : Fin 6 → Fin 6 → Nat :=
  ![![0, 2, 2, 2, 1, 1], ![2, 0, 2, 1, 2, 1], ![2, 2, 0, 1, 1, 2],
    ![2, 1, 1, 0, 2, 1], ![1, 2, 1, 2, 0, 1], ![1, 1, 2, 1, 1, 0]]

def pathThreeTable : Fin 3 → Fin 3 → Nat :=
  ![![0, 1, 2], ![1, 0, 1], ![2, 1, 0]]

set_option maxRecDepth 100000 in
private theorem firstTable_symm : ∀ u v, firstTable u v = firstTable v u := by decide
set_option maxRecDepth 100000 in
private theorem firstTable_diag : ∀ u, firstTable u u ≠ 1 := by decide
set_option maxRecDepth 100000 in
private theorem secondTable_symm : ∀ u v, secondTable u v = secondTable v u := by decide
set_option maxRecDepth 100000 in
private theorem secondTable_diag : ∀ u, secondTable u u ≠ 1 := by decide
private theorem pathThreeTable_symm : ∀ u v, pathThreeTable u v = pathThreeTable v u := by decide
private theorem pathThreeTable_diag : ∀ u, pathThreeTable u u ≠ 1 := by decide

def firstGraph : SimpleGraph (Fin 6) where
  Adj u v := firstTable u v = 1
  symm.symm u v h := (firstTable_symm u v).symm.trans h
  loopless.irrefl u := firstTable_diag u

def secondGraph : SimpleGraph (Fin 6) where
  Adj u v := secondTable u v = 1
  symm.symm u v h := (secondTable_symm u v).symm.trans h
  loopless.irrefl u := secondTable_diag u

def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := pathThreeTable u v = 1
  symm.symm u v h := (pathThreeTable_symm u v).symm.trans h
  loopless.irrefl u := pathThreeTable_diag u

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem firstGraph_edist (u v : Fin 6) : firstGraph.edist u v = firstTable u v := by
  apply disjointUnion_edist_eq_table
  · decide
  · change ∀ u v, u ≠ v → ∃ w, firstTable u w = 1 ∧ firstTable w v + 1 = firstTable u v
    decide
  · change ∀ u w v, firstTable u w = 1 → firstTable u v ≤ firstTable w v + 1
    decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem secondGraph_edist (u v : Fin 6) : secondGraph.edist u v = secondTable u v := by
  apply disjointUnion_edist_eq_table
  · decide
  · change ∀ u v, u ≠ v → ∃ w, secondTable u w = 1 ∧ secondTable w v + 1 = secondTable u v
    decide
  · change ∀ u w v, secondTable u w = 1 → secondTable u v ≤ secondTable w v + 1
    decide

theorem pathThreeGraph_edist (u v : Fin 3) : pathThreeGraph.edist u v = pathThreeTable u v := by
  apply disjointUnion_edist_eq_table
  · decide
  · change ∀ u v, u ≠ v → ∃ w, pathThreeTable u w = 1 ∧ pathThreeTable w v + 1 = pathThreeTable u v
    decide
  · change ∀ u w v, pathThreeTable u w = 1 → pathThreeTable u v ≤ pathThreeTable w v + 1
    decide

/-- A computable family used only after certifying its graph-distance table. -/
def tableFamily {n : Nat} (d : Fin n → Fin n → Nat) (S : Finset (Fin n)) : Prop :=
  ∀ x y, x ≠ y → ∃ s ∈ S, d s x ≠ d s y

instance tableFamily_decidable {n : Nat} (d : Fin n → Fin n → Nat) :
    DecidablePred (tableFamily d) := fun S =>
  inferInstanceAs (Decidable (∀ x y, x ≠ y → ∃ s ∈ S, d s x ≠ d s y))

private theorem first_family (S : Finset (Fin 6)) :
    (UnionNotion.standard.system firstGraph).Resolving S ↔ tableFamily firstTable S :=
  disjointUnion_standard_table_resolving_iff firstGraph firstTable firstGraph_edist S

private theorem second_family (S : Finset (Fin 6)) :
    (UnionNotion.standard.system secondGraph).Resolving S ↔ tableFamily secondTable S :=
  disjointUnion_standard_table_resolving_iff secondGraph secondTable secondGraph_edist S

private theorem pathThree_family (S : Finset (Fin 3)) :
    (UnionNotion.standard.system pathThreeGraph).Resolving S ↔ tableFamily pathThreeTable S :=
  disjointUnion_standard_table_resolving_iff pathThreeGraph pathThreeTable pathThreeGraph_edist S

set_option maxRecDepth 100000 in
theorem firstGraph_edges : ∀ u v : Fin 6, firstGraph.Adj u v ↔
    s(u,v) ∈ ({s(0,1), s(1,2), s(2,3), s(0,4), s(0,5)} : Finset (Sym2 (Fin 6))) := by
  change ∀ u v, firstTable u v = 1 ↔ _
  decide

set_option maxRecDepth 100000 in
theorem secondGraph_edges : ∀ u v : Fin 6, secondGraph.Adj u v ↔
    s(u,v) ∈ ({s(0,4), s(0,5), s(1,3), s(1,5), s(2,3), s(2,4), s(3,5), s(4,5)} :
      Finset (Sym2 (Fin 6))) := by
  change ∀ u v, secondTable u v = 1 ↔ _
  decide

private theorem count_above_order {n k : Nat} (d : Fin n → Fin n → Nat) (hk : n < k) :
    resolvingCount (Fin n) (tableFamily d) k = 0 := by
  unfold resolvingCount
  rw [Finset.powersetCard_eq_empty.mpr (by simpa using hk)]
  simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem firstGraph_polynomial : UnionNotion.standard.polynomial firstGraph =
    7 * Polynomial.X ^ 2 + 16 * Polynomial.X ^ 3 + 14 * Polynomial.X ^ 4 +
      6 * Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  change resolvingPolynomial _ _ = _
  rw [resolvingPolynomial_congr first_family]
  ext k
  rw [coeff_resolvingPolynomial]
  by_cases hk : k ≤ 6
  · interval_cases k <;>
      norm_num [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    all_goals decide +kernel
  · rw [count_above_order firstTable (by omega)]
    have h1 : 1 ≠ k := by omega
    have h2 : 2 ≠ k := by omega
    have h3 : 3 ≠ k := by omega
    have h4 : 4 ≠ k := by omega
    have h5 : 5 ≠ k := by omega
    have h6 : 6 ≠ k := by omega
    simp [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      h1, h2, h3, h4, h5, h6, Ne.symm h1, Ne.symm h2, Ne.symm h3,
      Ne.symm h4, Ne.symm h5, Ne.symm h6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem secondGraph_polynomial : UnionNotion.standard.polynomial secondGraph =
    3 * Polynomial.X ^ 2 + 18 * Polynomial.X ^ 3 + 15 * Polynomial.X ^ 4 +
      6 * Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  change resolvingPolynomial _ _ = _
  rw [resolvingPolynomial_congr second_family]
  ext k
  rw [coeff_resolvingPolynomial]
  by_cases hk : k ≤ 6
  · interval_cases k <;>
      norm_num [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    all_goals decide +kernel
  · rw [count_above_order secondTable (by omega)]
    have h1 : 1 ≠ k := by omega
    have h2 : 2 ≠ k := by omega
    have h3 : 3 ≠ k := by omega
    have h4 : 4 ≠ k := by omega
    have h5 : 5 ≠ k := by omega
    have h6 : 6 ≠ k := by omega
    simp [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      h1, h2, h3, h4, h5, h6, Ne.symm h1, Ne.symm h2, Ne.symm h3,
      Ne.symm h4, Ne.symm h5, Ne.symm h6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pathThreeGraph_polynomial : UnionNotion.standard.polynomial pathThreeGraph =
    2 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  change resolvingPolynomial _ _ = _
  rw [resolvingPolynomial_congr pathThree_family]
  ext k
  rw [coeff_resolvingPolynomial]
  by_cases hk : k ≤ 3
  · interval_cases k <;>
      norm_num [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    all_goals decide +kernel
  · rw [count_above_order pathThreeTable (by omega)]
    have h1 : 1 ≠ k := by omega
    have h2 : 2 ≠ k := by omega
    have h3 : 3 ≠ k := by omega
    simp [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem firstGraph_pdim : UnionNotion.standard.pdim firstGraph = 18 / 5 := by
  change pdimClosedForm _ _ = _
  rw [pdimClosedForm_congr first_family]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem secondGraph_pdim : UnionNotion.standard.pdim secondGraph = 18 / 5 := by
  change pdimClosedForm _ _ = _
  rw [pdimClosedForm_congr second_family]
  decide +kernel

/-- Finite within-component distances and two vertices exclude standard-trivial blocks. -/
private theorem noTrivial_standard_of_finite {U : Type*} [Nontrivial U]
    (K : SimpleGraph U) (hfinite : ∀ u v, K.edist u v ≠ ⊤) :
    UnionNotion.standard.NoTrivial K := by
  intro c ⟨x, hx, huniq⟩
  obtain ⟨y, hyx⟩ := exists_ne (α := U) x
  apply hyx
  apply huniq y
  exact (ConnectedComponent.sound (edist_ne_top_iff_reachable.mp (hfinite y x))).trans hx

private theorem first_noTrivial : UnionNotion.standard.NoTrivial firstGraph := by
  apply noTrivial_standard_of_finite
  intro u v
  rw [firstGraph_edist]
  exact ENat.coe_ne_top _

private theorem second_noTrivial : UnionNotion.standard.NoTrivial secondGraph := by
  apply noTrivial_standard_of_finite
  intro u v
  rw [secondGraph_edist]
  exact ENat.coe_ne_top _

private theorem pathThree_noTrivial : UnionNotion.standard.NoTrivial pathThreeGraph := by
  apply noTrivial_standard_of_finite
  intro u v
  rw [pathThreeGraph_edist]
  exact ENat.coe_ne_top _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem firstGraph_union_pathThree_pdim :
    UnionNotion.standard.pdim (firstGraph ⊕g pathThreeGraph) = 1011 / 140 := by
  rw [UnionNotion.disjointUnion_pdim _ _ _ (Or.inl first_noTrivial),
    firstGraph_polynomial, pathThreeGraph_polynomial]
  norm_num [couponPolynomialFunctional, couponSum, couponWeight, harmonic,
    Polynomial.coeff_mul, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Finset.sum_range_succ,
    Finset.Nat.antidiagonal_eq_map, Finset.sum_map, Nat.choose]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem secondGraph_union_pathThree_pdim :
    UnionNotion.standard.pdim (secondGraph ⊕g pathThreeGraph) = 1989 / 280 := by
  rw [UnionNotion.disjointUnion_pdim _ _ _ (Or.inl second_noTrivial),
    secondGraph_polynomial, pathThreeGraph_polynomial]
  norm_num [couponPolynomialFunctional, couponSum, couponWeight, harmonic,
    Polynomial.coeff_mul, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Finset.sum_range_succ,
    Finset.Nat.antidiagonal_eq_map, Finset.sum_map, Nat.choose]

/-- Example 5.4: equal part expectations do not determine the union expectation. -/
theorem equal_parts_different_unions :
    UnionNotion.standard.pdim firstGraph = UnionNotion.standard.pdim secondGraph ∧
    UnionNotion.standard.pdim (firstGraph ⊕g pathThreeGraph) ≠
      UnionNotion.standard.pdim (secondGraph ⊕g pathThreeGraph) := by
  rw [firstGraph_pdim, secondGraph_pdim, firstGraph_union_pathThree_pdim,
    secondGraph_union_pathThree_pdim]
  norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pathThree_union_pathThree_pdim :
    UnionNotion.standard.pdim (pathThreeGraph ⊕g pathThreeGraph) = 9 / 2 := by
  rw [UnionNotion.disjointUnion_pdim _ _ _ (Or.inl pathThree_noTrivial),
    pathThreeGraph_polynomial]
  norm_num [couponPolynomialFunctional, couponSum, couponWeight, harmonic,
    Polynomial.coeff_mul, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Finset.sum_range_succ,
    Finset.Nat.antidiagonal_eq_map, Finset.sum_map, Nat.choose]

end UnionExamples

end Graph
end ProbMetricDimProof
