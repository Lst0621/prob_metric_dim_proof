import ProbMetricDimProof.Complexity.GadgetGraph

/-!
# From cover-constraint counts to vertex covers

For a vertex set `X`, let `u(X)` be the number of edges missed by `X`.  The
cover constraint on `α ⊕ ε` has exactly `∑_X 2^(|ε| - u(X))` solutions.  With
every edge repeated `r` times this becomes `∑_X (2^r)^(|ε| - u(X))`, the value at
`2^r` of a polynomial of degree at most `|ε|` whose top coefficient is the
number of vertex covers.  The values for `r = 1, ..., |ε| + 1` determine it.
-/

namespace ProbMetricDimProof.Hardness

open scoped BigOperators
open Polynomial

variable {α ε : Type*} [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε]

namespace EdgeList

/-- Every edge repeated `r` times. -/
def copies (D : EdgeList α ε) (r : Nat) : EdgeList α (ε × Fin r) where
  src p := D.src p.1
  dst p := D.dst p.1
  src_ne_dst p := D.src_ne_dst p.1

/-- The edges missed by `X`. -/
def uncovered (D : EdgeList α ε) (X : Finset α) : Finset ε :=
  (Finset.univ : Finset ε).filter fun g => D.src g ∉ X ∧ D.dst g ∉ X

instance (D : EdgeList α ε) : DecidablePred D.IsVertexCover := fun X => by
  unfold IsVertexCover
  infer_instance

/-- The number of vertex covers. -/
def vertexCoverCount (D : EdgeList α ε) : Nat :=
  ((Finset.univ : Finset (Finset α)).filter fun X => D.IsVertexCover X).card

omit [Fintype α] [DecidableEq ε] in
theorem isVertexCover_iff_uncovered_card (D : EdgeList α ε) (X : Finset α) :
    D.IsVertexCover X ↔ (D.uncovered X).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [uncovered, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
  constructor
  · intro h g hs
    exact (h g).resolve_left hs
  · intro h g
    by_cases hs : D.src g ∈ X
    · exact Or.inl hs
    · exact Or.inr (h g hs)

omit [Fintype α] [DecidableEq ε] in
theorem card_uncovered_copies (D : EdgeList α ε) (r : Nat) (X : Finset α) :
    ((D.copies r).uncovered X).card = (D.uncovered X).card * r := by
  have h : (D.copies r).uncovered X = D.uncovered X ×ˢ (Finset.univ : Finset (Fin r)) := by
    ext ⟨g, j⟩
    simp [uncovered, copies]
  rw [h, Finset.card_product, Finset.card_univ, Fintype.card_fin]

end EdgeList

variable (D : EdgeList α ε)

/-- Supersets of `W` are counted by the subsets of its complement. -/
theorem card_superset (W : Finset ε) :
    ((Finset.univ : Finset (Finset ε)).filter fun Y => W ⊆ Y).card =
      2 ^ (Fintype.card ε - W.card) := by
  rw [← Finset.card_compl, ← Finset.card_powerset]
  apply Finset.card_nbij' (fun Y => Y \ W) (fun Z => Z ∪ W)
  · intro Y _
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    intro g hg
    simp only [Finset.mem_sdiff] at hg
    simpa using hg.2
  · intro Z _
    simp
  · intro Y hY
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hY
    exact Finset.sdiff_union_of_subset hY
  · intro Z hZ
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      Finset.coe_subset] at hZ
    show (Z ∪ W) \ W = Z
    rw [Finset.union_sdiff_right]
    apply Finset.sdiff_eq_self_of_disjoint
    rw [Finset.disjoint_left]
    intro g hgZ hgW
    simpa [hgW] using hZ hgZ

/-- Solutions of the cover constraint, sorted by their vertex part. -/
theorem card_coverConstraint :
    ((Finset.univ : Finset (Finset (α ⊕ ε))).filter (coverConstraint D)).card =
      ∑ X : Finset α, 2 ^ (Fintype.card ε - (D.uncovered X).card) := by
  have hpair : ((Finset.univ : Finset (Finset (α ⊕ ε))).filter (coverConstraint D)).card =
      ((Finset.univ : Finset (Finset α × Finset ε)).filter fun XY =>
        D.uncovered XY.1 ⊆ XY.2).card := by
    apply Finset.card_nbij' (fun U => (U.toLeft, U.toRight)) (fun XY => XY.1.disjSum XY.2)
    · intro U hU
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hU ⊢
      intro g hg
      simp only [EdgeList.uncovered, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      rcases hU g with h | h | h
      · simpa using h
      · exact absurd (by simpa using h) hg.1
      · exact absurd (by simpa using h) hg.2
    · intro XY hXY
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hXY ⊢
      intro g
      by_cases hs : D.src g ∈ XY.1
      · exact Or.inr (Or.inl (by simpa using hs))
      by_cases hd : D.dst g ∈ XY.1
      · exact Or.inr (Or.inr (by simpa using hd))
      have hmem : g ∈ D.uncovered XY.1 := by simp [EdgeList.uncovered, hs, hd]
      exact Or.inl (by simpa using hXY hmem)
    · intro U _
      exact Finset.toLeft_disjSum_toRight
    · intro XY _
      simp
  rw [hpair, Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro X _
  rw [← Finset.card_filter]
  dsimp only
  exact card_superset _

theorem card_coverConstraint_copies (r : Nat) :
    ((Finset.univ : Finset (Finset (α ⊕ (ε × Fin r)))).filter
        (coverConstraint (D.copies r))).card =
      ∑ X : Finset α, (2 ^ r) ^ (Fintype.card ε - (D.uncovered X).card) := by
  rw [card_coverConstraint]
  apply Finset.sum_congr rfl
  intro X _
  rw [EdgeList.card_uncovered_copies, Fintype.card_prod, Fintype.card_fin, ← Nat.sub_mul,
    ← pow_mul, mul_comm]

/-- The polynomial `∑_X Y^(|ε| - u(X))`. -/
noncomputable def coverPolynomial : Int[X] :=
  ∑ X : Finset α, (Polynomial.X : Int[X]) ^ (Fintype.card ε - (D.uncovered X).card)

omit [DecidableEq ε] in
theorem natDegree_coverPolynomial : (coverPolynomial D).natDegree ≤ Fintype.card ε := by
  apply natDegree_sum_le_of_forall_le
  intro X _
  rw [natDegree_X_pow]
  omega

omit [DecidableEq ε] in
theorem coeff_coverPolynomial_top :
    (coverPolynomial D).coeff (Fintype.card ε) = (D.vertexCoverCount : Int) := by
  rw [coverPolynomial, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole, EdgeList.vertexCoverCount]
  congr 2
  apply Finset.filter_congr
  intro X _
  rw [EdgeList.isVertexCover_iff_uncovered_card]
  have := Finset.card_le_univ (D.uncovered X)
  omega

theorem eval_coverPolynomial (r : Nat) :
    (coverPolynomial D).eval ((2 : Int) ^ r) =
      (((Finset.univ : Finset (Finset (α ⊕ (ε × Fin r)))).filter
        (coverConstraint (D.copies r))).card : Int) := by
  rw [card_coverConstraint_copies, coverPolynomial, eval_finsetSum]
  push_cast
  simp

/-- Cover-constraint counts for `r = 1, ..., |ε| + 1` copies determine the
number of vertex covers. -/
theorem vertexCoverCount_eq_of_coverConstraint_card_eq (D D' : EdgeList α ε)
    (h : ∀ r, 1 ≤ r → r ≤ Fintype.card ε + 1 →
      ((Finset.univ : Finset (Finset (α ⊕ (ε × Fin r)))).filter
          (coverConstraint (D.copies r))).card =
        ((Finset.univ : Finset (Finset (α ⊕ (ε × Fin r)))).filter
          (coverConstraint (D'.copies r))).card) :
    D.vertexCoverCount = D'.vertexCoverCount := by
  have hpoly : coverPolynomial D = coverPolynomial D' := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun j : Fin (Fintype.card ε + 1) => (2 : Int) ^ ((j : Nat) + 1))
    · intro i j hij
      have hij' : (2 : Int) ^ ((i : Nat) + 1) = 2 ^ ((j : Nat) + 1) := hij
      have : (2 : Nat) ^ ((i : Nat) + 1) = 2 ^ ((j : Nat) + 1) := by exact_mod_cast hij'
      exact Fin.ext (by have := Nat.pow_right_injective le_rfl this; omega)
    · intro j
      rw [eval_coverPolynomial, eval_coverPolynomial, h _ (by omega) (by omega)]
    · rw [Fintype.card_fin]
      have h1 := natDegree_coverPolynomial D
      have h2 := natDegree_coverPolynomial D'
      omega
  have := congrArg (fun P : Int[X] => P.coeff (Fintype.card ε)) hpoly
  simp only [coeff_coverPolynomial_top] at this
  exact_mod_cast this

end ProbMetricDimProof.Hardness
