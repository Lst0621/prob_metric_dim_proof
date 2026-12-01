import ProbMetricDimProof.Complexity.ForkEdgeLabels

set_option backward.isDefEq.respectTransparency true

/-! Pendant-leaf codes distinguish all edges except the designated critical pairs. -/

namespace ProbMetricDimProof.Hardness

open ProbMetricDimProof.Graph SimpleGraph
attribute [local instance] Classical.propDecidable

variable {α ε : Type*} {m : Nat} {κ : Type} (D : EdgeList α ε)

def forkLabelHome : ForkEdgeLabel D m κ → Option (ForkCoordinate α ε m κ)
  | .leaf i _ => some i
  | .connector i => some i
  | .coded i _ _ => some i
  | .core _ => none

theorem exists_fork_spare_ne (i : ForkCoordinate α ε m κ) :
    ∃ j : Fin (m + 3), (some (.inr (.inr j)) : ForkCoordinate α ε m κ) ≠ i := by
  let j₀ : Fin (m + 3) := ⟨0, by omega⟩
  let j₁ : Fin (m + 3) := ⟨1, by omega⟩
  by_cases h₀ : (some (.inr (.inr j₀)) : ForkCoordinate α ε m κ) = i
  · refine ⟨j₁, fun h₁ => ?_⟩
    have h := h₁.trans h₀.symm
    simp [j₀, j₁] at h
  · exact ⟨j₀, h₀⟩

section Finite

variable [Fintype α] [Fintype ε] [Fintype κ]

def ForkLeafCodesEq (f : ForkCoordinate α ε m κ → Bool) (e e' : ForkEdgeLabel D m κ) : Prop :=
  ∀ i, edgeDist (forkGraph D m κ) (forkLeaf i (f i)) (forkLabelEdge D e) =
    edgeDist (forkGraph D m κ) (forkLeaf i (f i)) (forkLabelEdge D e')

theorem fork_leaf_coreEdge_ge_two (i : ForkCoordinate α ε m κ) (b : Bool) (e : ForkCoreEdge ε κ) :
    2 ≤ edgeDist (forkGraph D m κ) (forkLeaf i b) (forkCoreEdgeObject D e) := by
  rw [fork_leaf_coreEdge_dist, forkCoreEdgeObject, edgeDist_edgeOfAdj]
  have hp := fork_landmark_core_pos D i (forkCoreEdgeEnds D e).1
  have hq := fork_landmark_core_pos D i (forkCoreEdgeEnds D e).2
  omega

theorem fork_leaf_edge_le_one_iff (f : ForkCoordinate α ε m κ → Bool)
    (e : ForkEdgeLabel D m κ) (i : ForkCoordinate α ε m κ) :
    edgeDist (forkGraph D m κ) (forkLeaf i (f i)) (forkLabelEdge D e) ≤ 1 ↔
      forkLabelHome D e = some i := by
  cases e with
  | leaf j b =>
    rw [fork_leaf_leafEdge_dist]
    simp only [forkLabelHome, Option.some.injEq]
    split_ifs <;> simp_all; exact Ne.symm ‹i ≠ j›
  | connector j =>
    rw [fork_leaf_connectorEdge_dist]
    simp only [forkLabelHome, Option.some.injEq]
    split_ifs <;> simp_all; exact Ne.symm ‹i ≠ j›
  | coded j v h =>
    rw [fork_leaf_codedEdge_dist]
    simp only [forkLabelHome, Option.some.injEq]
    split_ifs <;> simp_all <;> exact Ne.symm ‹i ≠ j›
  | core e =>
    have h := fork_leaf_coreEdge_ge_two D i (f i) e
    change edgeDist (forkGraph D m κ) (forkLeaf i (f i)) (forkCoreEdgeObject D e) ≤ 1 ↔ none = some i
    constructor
    · intro hle
      have hfalse : False := by omega
      exact hfalse.elim
    · intro hh
      cases hh

theorem fork_label_homes_eq (f : ForkCoordinate α ε m κ → Bool) (e e' : ForkEdgeLabel D m κ)
    (h : ForkLeafCodesEq D f e e') : forkLabelHome D e = forkLabelHome D e' := by
  cases he : forkLabelHome D e with
  | none =>
    cases he' : forkLabelHome D e' with
    | none => rfl
    | some i =>
      have hh := (fork_leaf_edge_le_one_iff D f e' i).mpr he'
      rw [← h i] at hh
      have hh' := (fork_leaf_edge_le_one_iff D f e i).mp hh
      simp [he] at hh'
  | some i =>
    have hh := (fork_leaf_edge_le_one_iff D f e i).mpr he
    rw [h i] at hh
    have hh' := (fork_leaf_edge_le_one_iff D f e' i).mp hh
    exact hh'.symm

theorem fork_core_colours_eq (f : ForkCoordinate α ε m κ → Bool) (e e' : ForkCoreEdge ε κ)
    (h : ForkLeafCodesEq D f (.core e) (.core e')) :
    forkCoreEdgeColour e = forkCoreEdgeColour e' := by
  by_contra hn
  let i : ForkCoordinate α ε m κ := some (.inr (.inl (forkCoreEdgeColour e)))
  have hh := h i
  change edgeDist _ _ (forkCoreEdgeObject D e) = edgeDist _ _ (forkCoreEdgeObject D e') at hh
  rw [fork_leaf_coreEdge_dist, fork_leaf_coreEdge_dist] at hh
  have he' : edgeDist (forkGraph D m κ) (forkLandmark i) (forkCoreEdgeObject D e') = 1 :=
    (fork_coreEdge_landmark_one D e' i).mpr ⟨by simp [i], by simpa [i] using hn⟩
  have he : edgeDist (forkGraph D m κ) (forkLandmark i) (forkCoreEdgeObject D e) = 1 := by omega
  have hbad := (fork_coreEdge_landmark_one D e i).mp he
  exact hbad.2 rfl

private theorem leaf_ne_connector_codes (f : ForkCoordinate α ε m κ → Bool)
    (i : ForkCoordinate α ε m κ) (b : Bool) :
    ¬ ForkLeafCodesEq D f (.leaf i b) (.connector i) := by
  intro h
  obtain ⟨j, hj⟩ := exists_fork_spare_ne i
  have hh := h (some (.inr (.inr j)))
  rw [fork_leaf_leafEdge_dist, fork_leaf_connectorEdge_dist] at hh
  simp [hj] at hh

private theorem leaf_ne_coded_codes (f : ForkCoordinate α ε m κ → Bool)
    (i : ForkCoordinate α ε m κ) (b : Bool) (v : ForkCore α ε κ) (hv : ¬ forkMissing D i v) :
    ¬ ForkLeafCodesEq D f (.leaf i b) (.coded i v hv) := by
  intro h
  obtain ⟨j, hj⟩ := exists_fork_spare_ne i
  have hh := h (some (.inr (.inr j)))
  rw [fork_leaf_leafEdge_dist, fork_leaf_codedEdge_dist] at hh
  simp [hj, forkMissing] at hh

private theorem connector_ne_coded_codes (f : ForkCoordinate α ε m κ → Bool)
    (i : ForkCoordinate α ε m κ) (v : ForkCore α ε κ) (hv : ¬ forkMissing D i v) :
    ¬ ForkLeafCodesEq D f (.connector i) (.coded i v hv) := by
  intro h
  have hi : (none : ForkCoordinate α ε m κ) ≠ i := by
    intro heq
    subst i
    exact hv trivial
  have hh := h none
  rw [fork_leaf_connectorEdge_dist, fork_leaf_codedEdge_dist] at hh
  simp [hi, forkMissing] at hh

/-- All remaining collisions are precisely within one critical edge pair. -/
theorem fork_edge_collision_classification (f : ForkCoordinate α ε m κ → Bool)
    (e e' : ForkEdgeLabel D m κ) (h : ForkLeafCodesEq D f e e') :
    forkLabelEdge D e = forkLabelEdge D e' ∨
      ∃ g b c, forkLabelEdge D e = forkCoreEdgeObject D (.inl (g, b)) ∧
        forkLabelEdge D e' = forkCoreEdgeObject D (.inl (g, c)) := by
  have hh := fork_label_homes_eq D f e e' h
  rcases e with ⟨i, b⟩ | i | ⟨i, u, hu⟩ | e <;>
    rcases e' with ⟨j, c⟩ | j | ⟨j, v, hv⟩ | e' <;>
    simp only [forkLabelHome, Option.some.injEq, reduceCtorEq] at hh
  · subst j
    have hb := h i
    rw [fork_leaf_leafEdge_dist, fork_leaf_leafEdge_dist] at hb
    have hbc : b = c := by
      cases b <;> cases c <;> cases hf : f i <;> simp_all
    subst c
    exact Or.inl rfl
  · subst j
    exact (leaf_ne_connector_codes D f i b h).elim
  · subst j
    exact (leaf_ne_coded_codes D f i b v hv h).elim
  · subst j
    exact (leaf_ne_connector_codes D f i c (fun k => (h k).symm)).elim
  · subst j
    exact Or.inl rfl
  · subst j
    exact (connector_ne_coded_codes D f i v hv h).elim
  · subst j
    exact (leaf_ne_coded_codes D f i c u hu (fun k => (h k).symm)).elim
  · subst j
    exact (connector_ne_coded_codes D f i u hu (fun k => (h k).symm)).elim
  · subst j
    have huv : u = v := fork_core_eq_of_missing_iff D u v (m := m) (by
      intro k
      by_cases hk : k = i
      · subst k
        simp [hu, hv]
      · have hcodes := h k
        rw [fork_leaf_codedEdge_dist, fork_leaf_codedEdge_dist] at hcodes
        simp only [ite_eq_right hk] at hcodes
        by_cases hku : forkMissing D k u <;> by_cases hkv : forkMissing D k v <;> simp_all)
    subst v
    exact Or.inl rfl
  · have hc := fork_core_colours_eq D f e e' h
    rcases e with ⟨g, b⟩ | ⟨g, b, t⟩ <;> rcases e' with ⟨g', c⟩ | ⟨g', c, t'⟩ <;>
      simp only [forkCoreEdgeColour, Sum.inl.injEq, Sum.inr.injEq,
        Prod.mk.injEq, reduceCtorEq] at hc
    · subst g'
      exact Or.inr ⟨g, b, c, rfl, rfl⟩
    · rcases hc with ⟨rfl, rfl, rfl⟩
      exact Or.inl rfl

end Finite

end ProbMetricDimProof.Hardness
