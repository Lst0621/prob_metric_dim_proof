import ProbMetricDimProof.Complexity.ForkDistance

set_option backward.isDefEq.respectTransparency true

/-! Exhaustive labels and leaf observations for every fork-gadget edge. -/

namespace ProbMetricDimProof.Hardness

open ProbMetricDimProof.Graph SimpleGraph
attribute [local instance] Classical.propDecidable

variable {α ε : Type*} {m : Nat} {κ : Type} (D : EdgeList α ε)

inductive ForkEdgeLabel (D : EdgeList α ε) (m : Nat) (κ : Type := Bool) where
  | leaf (i : ForkCoordinate α ε m κ) (b : Bool)
  | connector (i : ForkCoordinate α ε m κ)
  | coded (i : ForkCoordinate α ε m κ) (v : ForkCore α ε κ) (h : ¬ forkMissing D i v)
  | core (e : ForkCoreEdge ε κ)

def forkLabelEnds : ForkEdgeLabel D m κ → ForkVertex α ε m κ × ForkVertex α ε m κ
  | .leaf i b => (forkLandmark i, forkLeaf i b)
  | .connector i => (forkConnector, forkLandmark i)
  | .coded i v _ => (forkLandmark i, forkCoreVertex v)
  | .core e => (forkCoreVertex (forkCoreEdgeEnds D e).1, forkCoreVertex (forkCoreEdgeEnds D e).2)

theorem forkLabel_adj (e : ForkEdgeLabel D m κ) :
    (forkGraph D m κ).Adj (forkLabelEnds D e).1 (forkLabelEnds D e).2 := by
  cases e with
  | leaf i b => exact fork_landmark_leaf D i b
  | connector i => exact fork_connector_landmark D i
  | coded i v h => exact (fork_landmark_core_adj D i v).mpr h
  | core e => exact forkCoreEdge_adj D e

def forkLabelEdge (e : ForkEdgeLabel D m κ) : (forkGraph D m κ).edgeSet :=
  edgeOfAdj _ (forkLabel_adj D e)

private theorem forkLabel_of_spoke {u v : ForkVertex α ε m κ} (h : forkSpoke D u v) :
    ∃ e : ForkEdgeLabel D m κ, s(u, v) = s((forkLabelEnds D e).1, (forkLabelEnds D e).2) := by
  rcases u with _ | (⟨i, _ | b⟩ | u) <;>
    rcases v with _ | (⟨j, _ | c⟩ | v) <;> simp only [forkSpoke] at h
  · exact ⟨.connector j, rfl⟩
  · subst j
    exact ⟨.leaf i c, rfl⟩
  · exact ⟨.coded i v h, rfl⟩
  · rcases u with ⟨a, b⟩ | ⟨g, b⟩ | g <;>
      rcases v with ⟨a', t⟩ | ⟨g', t⟩ | g' <;> simp only [forkCoreSpoke] at h
    · subst a'
      exact ⟨.core (.inr (g, b, t)), rfl⟩
    · subst g'
      exact ⟨.core (.inl (g, b)), Sym2.eq_swap⟩

theorem forkLabelEdge_surjective : Function.Surjective (forkLabelEdge (m := m) (κ := κ) D) := by
  intro e
  obtain ⟨u, v, h, rfl⟩ := exists_edge_endpoints (forkGraph D m κ) e
  change forkSpoke D u v ∨ forkSpoke D v u at h
  rcases h with h | h
  · obtain ⟨e, he⟩ := forkLabel_of_spoke D h
    exact ⟨e, Subtype.ext he.symm⟩
  · obtain ⟨e, he⟩ := forkLabel_of_spoke D h
    exact ⟨e, Subtype.ext (he.symm.trans Sym2.eq_swap)⟩

section Finite

variable [Fintype α] [Fintype ε] [Fintype κ]

theorem fork_leaf_landmark_dist (i j : ForkCoordinate α ε m κ) (b : Bool) :
    (forkGraph D m κ).dist (forkLeaf i b) (forkLandmark j) = if i = j then 1 else 3 := by
  rw [fork_leaf_dist D i b _ (by simp [forkLeaf, forkLandmark]), fork_landmark_dist]
  split_ifs <;> rfl

theorem fork_leaf_connector_dist (i : ForkCoordinate α ε m κ) (b : Bool) :
    (forkGraph D m κ).dist (forkLeaf i b) forkConnector = 2 := by
  rw [fork_leaf_dist D i b _ (by simp [forkLeaf, forkConnector])]
  rw [dist_eq_one_iff_adj.mpr (fork_connector_landmark D i).symm]

theorem fork_leaves_dist (i j : ForkCoordinate α ε m κ) (b c : Bool) :
    (forkGraph D m κ).dist (forkLeaf i b) (forkLeaf j c) =
      if i = j then if b = c then 0 else 2 else 4 := by
  split_ifs with hij hbc
  · subst j
    subst c
    exact dist_self
  · subst j
    rw [fork_leaf_dist D i b _ (by simpa [forkLeaf] using Ne.symm hbc),
      SimpleGraph.dist_comm, fork_leaf_landmark_dist]
    simp
  · have hleaf : forkLeaf j c ≠ (forkLeaf i b : ForkVertex α ε m κ) := by
      intro h
      have hh : j = i ∧ c = b := by simpa [forkLeaf] using h
      exact hij hh.1.symm
    rw [fork_leaf_dist D i b _ hleaf, SimpleGraph.dist_comm, fork_leaf_landmark_dist]
    simp [Ne.symm hij]

theorem fork_leaf_leafEdge_dist (i j : ForkCoordinate α ε m κ) (b c : Bool) :
    edgeDist (forkGraph D m κ) (forkLeaf i b) (forkLabelEdge D (.leaf j c)) =
      if i = j then if b = c then 0 else 1 else 3 := by
  rw [forkLabelEdge, edgeDist_edgeOfAdj]
  change min ((forkGraph D m κ).dist (forkLeaf i b) (forkLandmark j))
    ((forkGraph D m κ).dist (forkLeaf i b) (forkLeaf j c)) = _
  rw [fork_leaf_landmark_dist, fork_leaves_dist]
  split_ifs <;> rfl

theorem fork_leaf_connectorEdge_dist (i j : ForkCoordinate α ε m κ) (b : Bool) :
    edgeDist (forkGraph D m κ) (forkLeaf i b) (forkLabelEdge D (.connector j)) =
      if i = j then 1 else 2 := by
  rw [forkLabelEdge, edgeDist_edgeOfAdj]
  change min ((forkGraph D m κ).dist (forkLeaf i b) forkConnector)
    ((forkGraph D m κ).dist (forkLeaf i b) (forkLandmark j)) = _
  rw [fork_leaf_connector_dist, fork_leaf_landmark_dist]
  split_ifs <;> rfl

theorem fork_leaf_codedEdge_dist (i j : ForkCoordinate α ε m κ) (b : Bool)
    (v : ForkCore α ε κ) (h : ¬ forkMissing D j v) :
    edgeDist (forkGraph D m κ) (forkLeaf i b) (forkLabelEdge D (.coded j v h)) =
      if i = j then 1 else if forkMissing D i v then 3 else 2 := by
  rw [forkLabelEdge, edgeDist_edgeOfAdj]
  change min ((forkGraph D m κ).dist (forkLeaf i b) (forkLandmark j))
    ((forkGraph D m κ).dist (forkLeaf i b) (forkCoreVertex v)) = _
  rw [fork_leaf_landmark_dist, fork_leaf_dist D i b _ (by simp [forkLeaf, forkCoreVertex])]
  have hp := fork_landmark_core_pos D i v
  split_ifs with hij hm
  · omega
  · have hn : (forkGraph D m κ).dist (forkLandmark i) (forkCoreVertex v) ≠ 1 :=
      fun hh => ((fork_landmark_core_adj D i v).mp (dist_eq_one_iff_adj.mp hh)) hm
    omega
  · have he : (forkGraph D m κ).dist (forkLandmark i) (forkCoreVertex v) = 1 :=
      dist_eq_one_iff_adj.mpr ((fork_landmark_core_adj D i v).mpr hm)
    omega

end Finite

end ProbMetricDimProof.Hardness
