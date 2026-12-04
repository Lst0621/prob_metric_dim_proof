import ProbMetricDimProof.Complexity.UnifiedProfile
import ProbMetricDimProof.Complexity.SingleChoiceCount
import ProbMetricDimProof.Complexity.SubsetWeights

set_option backward.isDefEq.respectTransparency false

/-! The three independent parts of the resolving family in the manuscript. -/

namespace ProbMetricDimProof.Hardness.Unified

open ProbMetricDimProof.Counting
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {α ε : Type*} {m : Nat}

abbrev TestVertex (α ε : Type*) := α ⊕ (ε × Bool)
abbrev SingleLayout (α ε : Type*) (m : Nat) :=
  Option (Centre α ε m) ⊕ ((Centre α ε m × Bool) ⊕ TestVertex α ε)

def singleLayout : Vertex α ε m ≃ SingleLayout α ε m where
  toFun
    | .inl .hub => .inl none
    | .inl (.centre c) => .inl (some c)
    | .inl (.choice x) => .inr (.inr (.inl x))
    | .inl (.probe g b) => .inr (.inr (.inr (g, b)))
    | .inr (c, b) => .inr (.inl (c, b))
  invFun
    | .inl none => .inl .hub
    | .inl (some c) => .inl (.centre c)
    | .inr (.inl (c, b)) => .inr (c, b)
    | .inr (.inr (.inl x)) => .inl (.choice x)
    | .inr (.inr (.inr (g, b))) => .inl (.probe g b)
  left_inv := by
    rintro (v | ⟨c, b⟩)
    · cases v <;> rfl
    · rfl
  right_inv := by rintro ((_ | c) | (⟨c, b⟩ | (x | ⟨g, b⟩))) <;> rfl

variable [Fintype α] [Fintype ε] [DecidableEq α] [DecidableEq ε]

def testCondition (D : EdgeList α ε) (S : Finset (TestVertex α ε)) : Prop :=
  ∀ g, g ∈ cloneSupport S.toRight ∨ D.src g ∈ S.toLeft ∨ D.dst g ∈ S.toLeft

def leafCondition {C : Type*} [Fintype C] [DecidableEq C]
    (notion : PdimNotion) (S : Finset (C × Bool)) : Prop :=
  if notion = .mixed then S = Finset.univ else cloneSupport S = Finset.univ

def singleCondition (notion : PdimNotion) (D : EdgeList α ε) (S : Finset (SingleLayout α ε m)) :
    Prop := leafCondition notion S.toRight.toLeft ∧ testCondition D S.toRight.toRight

omit [Fintype α] [Fintype ε] [DecidableEq α] [DecidableEq ε] in
private theorem leaf_mem_layout (S : Finset (Vertex α ε m)) (c : Centre α ε m) (b : Bool) :
    (c, b) ∈ (S.map singleLayout.toEmbedding).toRight.toLeft ↔ leaf c b ∈ S := by
  rw [Finset.mem_toLeft, Finset.mem_toRight]
  change singleLayout (leaf c b) ∈ S.map singleLayout.toEmbedding ↔ _
  simp

omit [Fintype α] [Fintype ε] [DecidableEq α] [DecidableEq ε] in
private theorem choice_mem_layout (S : Finset (Vertex α ε m)) (x : α) :
    x ∈ (S.map singleLayout.toEmbedding).toRight.toRight.toLeft ↔ choice x ∈ S := by
  rw [Finset.mem_toLeft, Finset.mem_toRight, Finset.mem_toRight]
  change singleLayout (choice x) ∈ S.map singleLayout.toEmbedding ↔ _
  simp

omit [Fintype α] [Fintype ε] [DecidableEq α] [DecidableEq ε] in
private theorem probe_mem_layout (S : Finset (Vertex α ε m)) (g : ε) (b : Bool) :
    (g, b) ∈ (S.map singleLayout.toEmbedding).toRight.toRight.toRight ↔ probe g b ∈ S := by
  rw [Finset.mem_toRight, Finset.mem_toRight, Finset.mem_toRight]
  change singleLayout (probe g b) ∈ S.map singleLayout.toEmbedding ↔ _
  simp

theorem single_resolves_iff (notion : PdimNotion) (D : EdgeList α ε) (S : Finset (Vertex α ε m)) :
    resolves notion (Source.ofEdgeList D) S ↔ singleCondition notion D (S.map singleLayout.toEmbedding) := by
  have ht : HitsProbes (Source.ofEdgeList D) S ↔
      testCondition D (S.map singleLayout.toEmbedding).toRight.toRight := by
    unfold HitsProbes testCondition
    apply forall_congr'
    intro g
    rw [mem_cloneSupport_pair, probe_mem_layout, probe_mem_layout, choice_mem_layout, choice_mem_layout]
    constructor
    · rintro ⟨_, hw, rfl | rfl | ⟨x, rfl, hx⟩⟩
      · exact Or.inl (Or.inr hw)
      · exact Or.inl (Or.inl hw)
      · rcases hx with rfl | rfl
        · exact Or.inr (Or.inl hw)
        · exact Or.inr (Or.inr hw)
    · rintro ((hf | ht) | (hs | hd))
      · exact ⟨_, hf, Or.inr (Or.inl rfl)⟩
      · exact ⟨_, ht, Or.inl rfl⟩
      · exact ⟨_, hs, Or.inr (Or.inr ⟨_, rfl, Or.inl rfl⟩)⟩
      · exact ⟨_, hd, Or.inr (Or.inr ⟨_, rfl, Or.inr rfl⟩)⟩
  have hl : HitsLeafPairs S ↔ cloneSupport (S.map singleLayout.toEmbedding).toRight.toLeft = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    simp only [HitsLeafPairs, mem_cloneSupport_pair, leaf_mem_layout]
  have ha : ContainsLeaves S ↔ (S.map singleLayout.toEmbedding).toRight.toLeft = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    simp only [ContainsLeaves, Prod.forall, leaf_mem_layout]
  cases notion
  · exact (vertex_resolving_iff _ _).trans (and_congr hl ht)
  · exact (edge_resolving_iff _ _).trans (and_congr hl ht)
  · exact (mixed_resolving_iff _ _).trans (and_congr ha ht)

def manuscriptCentres (v f j : ℕ) : ℕ := 3 * v + f + j + 2

def manuscriptOrder (v f j : ℕ) : ℕ := 3 * manuscriptCentres v f j + v + 2 * f + 1

omit [DecidableEq α] [DecidableEq ε] in
theorem card_manuscriptCentres : Fintype.card (Centre α ε m) =
    manuscriptCentres (Fintype.card α) (Fintype.card ε) m := card_centre

omit [DecidableEq α] [DecidableEq ε] in
theorem card_manuscriptOrder : Fintype.card (Vertex α ε m) =
    manuscriptOrder (Fintype.card α) (Fintype.card ε) m := by
  rw [card_vertex, card_manuscriptCentres]
  rfl

theorem subsetWeight_single (notion : PdimNotion) (D : EdgeList α ε) {R : Type*}
    [CommSemiring R] (a b : R) :
    subsetWeight (V := Vertex α ε m) (resolves notion (Source.ofEdgeList D)) a b =
      (a + b) ^ (Fintype.card (Centre α ε m) + 1) *
        (if notion = .mixed then a ^ 2 else 2 * a * b + a ^ 2) ^ Fintype.card (Centre α ε m) *
        subsetWeight (testCondition D) a b := by
  rw [subsetWeight_equiv singleLayout _ _ (single_resolves_iff notion D)]
  refine (subsetWeight_congr (D := fun S : Finset (SingleLayout α ε m) =>
    True ∧ (fun T => leafCondition notion T.toLeft ∧ testCondition D T.toRight) S.toRight)
      (fun _ => ⟨fun h => ⟨trivial, h⟩, And.right⟩) a b).trans ?_
  refine (subsetWeight_sum (fun _ : Finset (Option (Centre α ε m)) => True)
    (fun T : Finset ((Centre α ε m × Bool) ⊕ TestVertex α ε) =>
      leafCondition notion T.toLeft ∧ testCondition D T.toRight) a b).trans ?_
  rw [subsetWeight_all, subsetWeight_sum]
  simp only [Fintype.card_option]
  rw [mul_assoc]
  by_cases h : notion = .mixed
  · subst notion
    have he : leafCondition (C := Centre α ε m) .mixed = fun S => S = Finset.univ := by
      funext S
      simp [leafCondition]
    rw [he, subsetWeight_full, Fintype.card_prod, Fintype.card_bool, mul_comm (Fintype.card (Centre α ε m)) 2,
      pow_mul, ite_eq_left rfl]
  · have he : leafCondition (C := Centre α ε m) notion = fun S => cloneSupport S = Finset.univ := by
      funext S
      simp [leafCondition, h]
    rw [he, subsetWeight_support_full, ite_eq_right h]

theorem subsetWeight_test_one (D : EdgeList α ε) :
    subsetWeight (testCondition D) (1 : ℕ) 1 = singleChoiceCoverCount D := by
  classical
  simp only [subsetWeight, one_pow, mul_one]
  rw [← (Finset.sumEquiv (α := α) (β := ε × Bool)).toEquiv.symm.sum_comp, Fintype.sum_prod_type,
    singleChoiceCoverCount_eq_sum]
  apply Finset.sum_congr rfl
  intro Y _
  have htest (Z : Finset (ε × Bool)) :
      testCondition D ((Finset.sumEquiv (α := α) (β := ε × Bool)).toEquiv.symm (Y, Z)) ↔
        ∀ g, g ∈ cloneSupport Z ∨ D.src g ∈ Y ∨ D.dst g ∈ Y := by
    change testCondition D (Y.disjSum Z) ↔ _
    simp [testCondition]
  simp_rw [htest]
  have hc := Finset.sum_boole (R := ℕ)
    (fun Z : Finset (ε × Bool) => ∀ g, g ∈ cloneSupport Z ∨ D.src g ∈ Y ∨ D.dst g ∈ Y) Finset.univ
  simp only [Nat.cast_id] at hc
  rw [hc]
  rw [card_filter_cloneSupport (T := Bool) (fun Z => ∀ g, g ∈ Z ∨ D.src g ∈ Y ∨ D.dst g ∈ Y)]
  simpa using sum_cover_edges (fun g => D.src g ∈ Y ∨ D.dst g ∈ Y)

def singleCountFactor (notion : PdimNotion) (v f j : ℕ) : ℕ :=
  2 ^ (manuscriptCentres v f j + 1) *
    (if notion = .mixed then 1 else 3) ^ manuscriptCentres v f j

theorem single_count_factor (notion : PdimNotion) (D : EdgeList α ε) :
    resolvingSetTotal (Vertex α ε m) (resolves notion (Source.ofEdgeList D)) =
      singleCountFactor notion (Fintype.card α) (Fintype.card ε) m * singleChoiceCoverCount D := by
  rw [← subsetWeight_one, subsetWeight_single, subsetWeight_test_one, card_manuscriptCentres]
  cases notion <;> simp [singleCountFactor]

end ProbMetricDimProof.Hardness.Unified
