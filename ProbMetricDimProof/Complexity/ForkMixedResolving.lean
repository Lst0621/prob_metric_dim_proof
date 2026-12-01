import ProbMetricDimProof.Complexity.ForkEdgeResolving

set_option backward.isDefEq.respectTransparency true

/-! Exact mixed-resolving family of the shared cover-counting gadget. -/

namespace ProbMetricDimProof.Hardness

open ProbMetricDimProof.Graph SimpleGraph
attribute [local instance] Classical.propDecidable

variable {α ε : Type*} {m : Nat} {κ : Type} (D : EdgeList α ε)

theorem fork_core_eq_of_landmark_dists (u v : ForkCore α ε κ)
    (h : ∀ i : ForkCoordinate α ε m κ,
      (forkGraph D m κ).dist (forkLandmark i) (forkCoreVertex u) =
        (forkGraph D m κ).dist (forkLandmark i) (forkCoreVertex v)) : u = v := by
  by_contra hn
  let i : ForkCoordinate α ε m κ := some (.inl u)
  have ha : (forkGraph D m κ).Adj (forkLandmark i) (forkCoreVertex v) := by
    rw [fork_landmark_core_adj]
    exact Ne.symm hn
  have hd := (h i).trans (dist_eq_one_iff_adj.mpr ha)
  have hh := (fork_landmark_core_adj D i u).mp (dist_eq_one_iff_adj.mp hd)
  exact hh rfl

section Finite

variable [Fintype α] [Fintype ε] [Fintype κ]

theorem fork_leaf_vertex_codes_injective (x y : ForkVertex α ε m κ)
    (h : ∀ i b, (forkGraph D m κ).dist (forkLeaf i b) x = (forkGraph D m κ).dist (forkLeaf i b) y) :
    x = y := by
  by_cases hx : ∃ i b, x = forkLeaf i b
  · obtain ⟨i, b, rfl⟩ := hx
    have hh : (forkGraph D m κ).dist (forkLeaf i b) y = 0 := by simpa using (h i b).symm
    exact (forkGraph_connected D m κ).dist_eq_zero_iff.mp hh
  by_cases hy : ∃ i b, y = forkLeaf i b
  · obtain ⟨i, b, rfl⟩ := hy
    have hh : (forkGraph D m κ).dist (forkLeaf i b) x = 0 := by simpa using h i b
    exact ((forkGraph_connected D m κ).dist_eq_zero_iff.mp hh).symm
  rcases x with _ | (⟨i, _ | b⟩ | u) <;>
    rcases y with _ | (⟨j, _ | c⟩ | v) <;> simp [forkLeaf] at hx hy
  · rfl
  · have hh := h j false
    rw [fork_leaf_connector_dist, fork_leaf_landmark_dist] at hh
    simp at hh
  · have hh := h none false
    rw [fork_leaf_connector_dist, fork_leaf_dist D none false _ (by simp), fork_zero_core_dist] at hh
    omega
  · have hh := h i false
    rw [fork_leaf_landmark_dist, fork_leaf_connector_dist] at hh
    simp at hh
  · have hh := h i false
    rw [fork_leaf_landmark_dist, fork_leaf_landmark_dist] at hh
    by_cases hij : i = j
    · subst j; rfl
    · simp [hij] at hh
  · have hh := h none false
    rw [fork_leaf_landmark_dist, fork_leaf_dist D none false _ (by simp), fork_zero_core_dist] at hh
    split_ifs at hh <;> omega
  · have hh := h none false
    rw [fork_leaf_dist D none false _ (by simp), fork_zero_core_dist, fork_leaf_connector_dist] at hh
    omega
  · have hh := h none false
    rw [fork_leaf_dist D none false _ (by simp), fork_zero_core_dist, fork_leaf_landmark_dist] at hh
    split_ifs at hh <;> omega
  · have huv : u = v := fork_core_eq_of_landmark_dists D u v (m := m) (by
      intro i
      have hh := h i false
      rw [fork_leaf_dist D i false _ (by simp), fork_leaf_dist D i false _ (by simp)] at hh
      exact Nat.add_right_cancel hh)
    subst v
    rfl

theorem fork_vertex_edge_codes_ne (x : ForkVertex α ε m κ) (e : ForkEdgeLabel D m κ) :
    ¬ (∀ i b, (forkGraph D m κ).dist (forkLeaf i b) x =
      edgeDist (forkGraph D m κ) (forkLeaf i b) (forkLabelEdge D e)) := by
  intro h
  rcases x with _ | (⟨i, _ | b⟩ | u) <;>
    rcases e with ⟨j, c⟩ | j | ⟨j, v, hv⟩ | e
  · have hh := h j c
    rw [fork_leaf_connector_dist, fork_leaf_leafEdge_dist] at hh
    simp at hh
  · have hh := h j false
    rw [fork_leaf_connector_dist, fork_leaf_connectorEdge_dist] at hh
    simp at hh
  · have hh := h j false
    rw [fork_leaf_connector_dist, fork_leaf_codedEdge_dist] at hh
    simp at hh
  · have hh := h none false
    change _ = edgeDist _ _ (forkCoreEdgeObject D e) at hh
    rw [fork_leaf_connector_dist, fork_leaf_coreEdge_dist, fork_coreEdge_zero_dist] at hh
    omega
  · have hh := h j c
    rw [fork_leaf_landmark_dist, fork_leaf_leafEdge_dist] at hh
    split_ifs at hh <;> simp_all
  · have hh := h j false
    rw [fork_leaf_landmark_dist, fork_leaf_connectorEdge_dist] at hh
    have hji : j = i := by by_contra hn; simp [hn] at hh
    subst j
    obtain ⟨k, hk⟩ := exists_fork_spare_ne i
    have hh := h (some (.inr (.inr k))) false
    rw [fork_leaf_landmark_dist, fork_leaf_connectorEdge_dist] at hh
    simp [hk] at hh
  · have hh := h j false
    rw [fork_leaf_landmark_dist, fork_leaf_codedEdge_dist] at hh
    have hji : j = i := by by_contra hn; simp [hn] at hh
    subst j
    obtain ⟨k, hk⟩ := exists_fork_spare_ne i
    have hh := h (some (.inr (.inr k))) false
    rw [fork_leaf_landmark_dist, fork_leaf_codedEdge_dist] at hh
    simp [hk, forkMissing] at hh
  · have hh := h none false
    change _ = edgeDist _ _ (forkCoreEdgeObject D e) at hh
    rw [fork_leaf_landmark_dist, fork_leaf_coreEdge_dist, fork_coreEdge_zero_dist] at hh
    split_ifs at hh <;> omega
  · have hh := h i b
    rw [dist_self, fork_leaf_leafEdge_dist] at hh
    have hij : i = j := by by_contra hn; simp [hn] at hh
    subst j
    have hbc : b = c := by by_contra hn; simp [hn] at hh
    subst c
    have hh := h i (!b)
    rw [fork_leaves_dist, fork_leaf_leafEdge_dist] at hh
    cases b <;> simp at hh
  · have hh := h i b
    rw [dist_self, fork_leaf_connectorEdge_dist] at hh
    split_ifs at hh
  · have hh := h i b
    rw [dist_self, fork_leaf_codedEdge_dist] at hh
    split_ifs at hh
  · have hh := h i b
    have hge := fork_leaf_coreEdge_ge_two D i b e
    change _ = edgeDist _ _ (forkCoreEdgeObject D e) at hh
    rw [dist_self] at hh
    omega
  · have hh := h j c
    have hp := fork_landmark_core_pos D j u
    rw [fork_leaf_dist D j c _ (by simp), fork_leaf_leafEdge_dist] at hh
    simp at hh
  · have hh := h none false
    rw [fork_leaf_dist D none false _ (by simp), fork_zero_core_dist,
      fork_leaf_connectorEdge_dist] at hh
    split_ifs at hh <;> omega
  · have hh := h none false
    rw [fork_leaf_dist D none false _ (by simp), fork_zero_core_dist,
      fork_leaf_codedEdge_dist] at hh
    split_ifs at hh <;> omega
  · let i : ForkCoordinate α ε m κ := some (.inl u)
    have hp := fork_landmark_core_pos D i u
    have hn : (forkGraph D m κ).dist (forkLandmark i) (forkCoreVertex u) ≠ 1 := by
      intro hh
      have ha := (fork_landmark_core_adj D i u).mp (dist_eq_one_iff_adj.mp hh)
      exact ha rfl
    have he : edgeDist (forkGraph D m κ) (forkLandmark i) (forkCoreEdgeObject D e) = 1 :=
      (fork_coreEdge_landmark_one D e i).mpr ⟨by simp [i], by simp [i]⟩
    have hh := h i false
    change _ = edgeDist _ _ (forkCoreEdgeObject D e) at hh
    rw [fork_leaf_dist D i false _ (by simp), fork_leaf_coreEdge_dist, he] at hh
    exact hn (Nat.add_right_cancel hh)

theorem fork_mixed_resolving_iff [Nonempty κ] (S : Finset (ForkVertex α ε m κ)) :
    (mixedSystem (forkGraph D m κ)).Resolving S ↔
      (∀ i b, forkLeaf i b ∈ S) ∧ ∀ g, ∃ s ∈ S, forkCoreCovers D g s := by
  constructor
  · intro hS
    have he : (edgeSystem (forkGraph D m κ)).Resolving S := by
      intro e e' hne
      exact hS (.edge e) (.edge e') (by simpa using hne)
    exact ⟨fork_mixed_contains_leaves D S hS, fork_edge_cover_necessary D S he⟩
  · rintro ⟨hl, hc⟩
    have he : (edgeSystem (forkGraph D m κ)).Resolving S :=
      (fork_edge_resolving_iff D S).mpr ⟨fun i => Or.inl (hl i false), hc⟩
    intro x y hxy
    by_contra hn
    have hh : ∀ s ∈ S, (mixedSystem (forkGraph D m κ)).dist s x =
        (mixedSystem (forkGraph D m κ)).dist s y := by
      intro s hs
      by_contra hd
      exact hn ⟨s, hs, hd⟩
    cases x with
    | vertex x =>
      cases y with
      | vertex y =>
        exact hxy (congrArg ResolverSystem.MixedObj.vertex
          (fork_leaf_vertex_codes_injective D x y (fun i b => hh _ (hl i b))))
      | edge e =>
        obtain ⟨l, rfl⟩ := forkLabelEdge_surjective D e
        exact fork_vertex_edge_codes_ne D x l (fun i b => hh _ (hl i b))
    | edge e =>
      cases y with
      | vertex y =>
        obtain ⟨l, rfl⟩ := forkLabelEdge_surjective D e
        exact fork_vertex_edge_codes_ne D y l (fun i b => (hh _ (hl i b)).symm)
      | edge e' =>
        obtain ⟨s, hs, hdist⟩ := he e e' (by intro h; subst e'; exact hxy rfl)
        exact hdist (hh s hs)

end Finite

end ProbMetricDimProof.Hardness
