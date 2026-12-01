import ProbMetricDimProof.Complexity.UnifiedConstraints

/-! Ordinary resolving sets of the shared gadget. -/

namespace ProbMetricDimProof.Hardness.Unified

open ProbMetricDimProof.Graph SimpleGraph

attribute [local instance] Classical.propDecidable

variable {α ε : Type*} {m : Nat} (D : EdgeList α ε)

/-- Among the non-leaf vertices, just the two tests of a source edge have the
same distances to all centres. -/
theorem core_vertex_eq_or_probe_pair (u v : Core α ε m)
    (h : ∀ c, (graph D).dist (centre c) (.inl u) = (graph D).dist (centre c) (.inl v)) :
    u = v ∨ ∃ g b, u = .probe g b ∧ v = .probe g (!b) := by
  have hzero (c : Centre α ε m) : u = .centre c ↔ v = .centre c := by
    have hd : (graph D).dist (centre c) (.inl u) = 0 ↔
        (graph D).dist (centre c) (.inl v) = 0 := by rw [h c]
    simpa only [(connected D).dist_eq_zero_iff, centre, Sum.inl.injEq, Eq.comm] using hd
  have hnear (c : Centre α ε m) : (graph D).Adj (centre c) (.inl u) ↔
      (graph D).Adj (centre c) (.inl v) := by
    rw [← dist_eq_one_iff_adj, ← dist_eq_one_iff_adj, h c]
  by_cases hu : ∃ c, u = .centre c
  · obtain ⟨c, rfl⟩ := hu
    exact Or.inl ((hzero c).mp rfl).symm
  by_cases hv : ∃ c, v = .centre c
  · obtain ⟨c, rfl⟩ := hv
    exact Or.inl ((hzero c).mpr rfl)
  cases u <;> cases v <;> try first | exact Or.inl rfl | exact (hu ⟨_, rfl⟩).elim |
    exact (hv ⟨_, rfl⟩).elim
  case hub.choice x => simpa [graph, spoke, coreSpoke] using hnear (.shield x)
  case hub.probe g b => simpa [graph, spoke, coreSpoke] using hnear (.anchor (D.src g) false)
  case choice.hub x => simpa [graph, spoke, coreSpoke] using hnear (.shield x)
  case choice.choice x y => simpa [graph, spoke, coreSpoke, eq_comm] using hnear (.anchor x false)
  case choice.probe x g b => simpa [graph, spoke, coreSpoke] using hnear (.test g)
  case probe.hub g b => simpa [graph, spoke, coreSpoke] using hnear (.anchor (D.src g) false)
  case probe.choice g b x => simpa [graph, spoke, coreSpoke] using hnear (.test g)
  case probe.probe g b g' b' =>
    have hg : g' = g := by simpa [graph, spoke, coreSpoke] using hnear (.test g)
    subst g'
    cases b <;> cases b' <;> simp

section Finite

variable [Fintype α] [Fintype ε]

theorem leaf_dist (c : Centre α ε m) (b : Bool) (v : Vertex α ε m) (hne : v ≠ leaf c b) :
    (graph D).dist (leaf c b) v = (graph D).dist (centre c) v + 1 := by
  classical
  have h := leaf_dist_eq_parent_add_one _ (connected D) (leaf_degree D c b)
    (leaf_centre_adj D c b) hne
  simpa only [SimpleGraph.dist_comm (u := v) (v := leaf c b),
    SimpleGraph.dist_comm (u := v) (v := centre c)] using h

theorem dist_distinct_leaves (c d : Centre α ε m) (b b' : Bool) (hne : leaf c b ≠ leaf d b') :
    (graph D).dist (leaf c b) (leaf d b') = (graph D).dist (centre c) (centre d) + 2 := by
  rw [leaf_dist D c b _ hne.symm, SimpleGraph.dist_comm (u := centre c) (v := leaf d b'),
    leaf_dist D d b' _ (by simp), SimpleGraph.dist_comm (u := centre d) (v := centre c)]

omit [Fintype α] [Fintype ε] in
private theorem selected_leaf (S : Finset (Vertex α ε m)) (hS : HitsLeafPairs S)
    (c : Centre α ε m) : ∃ b, leaf c b ∈ S := by
  rcases hS c with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

omit [Fintype α] [Fintype ε] in
private theorem other_centre_near [Nonempty ε] (c : Centre α ε m) (v : Core α ε m)
    (ha : (graph D).Adj (centre c) (.inl v)) :
    ∃ d : Centre α ε m, d ≠ c ∧ (graph D).dist (centre d) (.inl v) ≤ 1 := by
  cases v with
  | hub =>
    let g : ε := Classical.choice inferInstance
    by_cases hc : c = .test g
    · refine ⟨.anchor (D.src g) false, by simp [hc], ?_⟩
      rw [dist_eq_one_iff_adj.mpr (hub_centre_adj D _).symm]
    · refine ⟨.test g, Ne.symm hc, ?_⟩
      rw [dist_eq_one_iff_adj.mpr (hub_centre_adj D _).symm]
  | centre d =>
    exact ⟨d, fun he => ha.ne (by simp [he]), by simp⟩
  | choice x =>
    by_cases hc : c = .anchor x false
    · refine ⟨.anchor x true, by simp [hc], ?_⟩
      rw [dist_eq_one_iff_adj.mpr (choice_anchor_adj D x true).symm]
    · refine ⟨.anchor x false, Ne.symm hc, ?_⟩
      rw [dist_eq_one_iff_adj.mpr (choice_anchor_adj D x false).symm]
  | probe g b =>
    by_cases hc : c = .test g
    · refine ⟨.shield (D.src g), by simp [hc], ?_⟩
      have h := (probe_shield_adj (m := m) D g b (D.src g)).mpr (Or.inl rfl)
      rw [dist_eq_one_iff_adj.mpr h.symm]
    · refine ⟨.test g, Ne.symm hc, ?_⟩
      rw [dist_eq_one_iff_adj.mpr (probe_centre_adj D g b).symm]

private theorem leaf_vertex_separated [Nonempty ε] (S : Finset (Vertex α ε m))
    (hS : HitsLeafPairs S) (c : Centre α ε m) (b : Bool) (v : Vertex α ε m)
    (hne : leaf c b ≠ v) : (vertexSystem (graph D)).Separates S (leaf c b) v := by
  classical
  obtain ⟨a, ha⟩ := selected_leaf S hS c
  by_cases hab : a = b
  · subst a
    refine ⟨leaf c b, ha, ?_⟩
    change (graph D).dist (leaf c b) (leaf c b) ≠ (graph D).dist (leaf c b) v
    rw [SimpleGraph.dist_self]
    exact fun h => hne ((connected D).dist_eq_zero_iff.mp h.symm)
  have hn : leaf c a ≠ leaf c b := by simpa using hab
  have htwin : (graph D).dist (leaf c a) (leaf c b) = 2 := by
    rw [dist_distinct_leaves D c c a b hn, SimpleGraph.dist_self, zero_add]
  rcases v with (v | ⟨d, b'⟩)
  · by_cases hd : (graph D).dist (centre c) (.inl v) = 1
    · obtain ⟨d, hdc, hclose⟩ := other_centre_near D c v (dist_eq_one_iff_adj.mp hd)
      obtain ⟨f, hf⟩ := selected_leaf S hS d
      refine ⟨leaf d f, hf, ?_⟩
      change (graph D).dist (leaf d f) (leaf c b) ≠ (graph D).dist (leaf d f) (.inl v)
      rw [dist_distinct_leaves D d c f b (by simp [hdc]), leaf_dist D d f _ (by simp)]
      have hpos := (connected D).pos_dist_of_ne (u := centre d) (v := centre c) (by simpa using hdc)
      omega
    · refine ⟨leaf c a, ha, ?_⟩
      change (graph D).dist (leaf c a) (leaf c b) ≠ (graph D).dist (leaf c a) (.inl v)
      rw [htwin, leaf_dist D c a _ (by simp)]
      omega
  · by_cases hd : d = c
    · subst d
      have hb' : b ≠ b' := by simpa using hne
      have ha' : a = b' := by cases a <;> cases b <;> cases b' <;> simp_all
      subst b'
      refine ⟨leaf c a, ha, ?_⟩
      change (graph D).dist (leaf c a) (leaf c b) ≠ (graph D).dist (leaf c a) (leaf c a)
      simp [htwin]
    · refine ⟨leaf c a, ha, ?_⟩
      change (graph D).dist (leaf c a) (leaf c b) ≠ (graph D).dist (leaf c a) (leaf d b')
      have hcd : c ≠ d := Ne.symm hd
      rw [htwin, dist_distinct_leaves D c d a b' (by simp [hcd])]
      have hpos := (connected D).pos_dist_of_ne (u := centre c) (v := centre d) (by simpa using hcd)
      omega

theorem vertex_resolving_iff [Nonempty ε] (S : Finset (Vertex α ε m)) :
    (vertexSystem (graph D)).Resolving S ↔ HitsLeafPairs S ∧ HitsProbes D S := by
  classical
  constructor
  · intro h
    exact ⟨vertex_hits_leaf_pairs D S h, vertex_hits_probes D S h⟩
  · rintro ⟨hL, hP⟩ (u | ⟨c, b⟩) (v | ⟨d, b'⟩) hne
    · by_contra hfailed
      have heq : ∀ w ∈ S, (graph D).dist w (.inl u) = (graph D).dist w (.inl v) := by
        intro w hw
        by_contra hdist
        exact hfailed ⟨w, hw, hdist⟩
      have hcentres (c : Centre α ε m) :
          (graph D).dist (centre c) (.inl u) = (graph D).dist (centre c) (.inl v) := by
        obtain ⟨b, hb⟩ := selected_leaf S hL c
        have h := heq (leaf c b) hb
        rw [leaf_dist D c b _ (by simp), leaf_dist D c b _ (by simp)] at h
        omega
      rcases core_vertex_eq_or_probe_pair D u v hcentres with he | ⟨g, b, rfl, rfl⟩
      · exact hne (congrArg Sum.inl he)
      · obtain ⟨w, hw, hwin⟩ := hP g
        exact (probe_vertex_dist_ne_iff D g w).mpr hwin (by
          cases b
          · exact (heq w hw).symm
          · exact heq w hw)
    · obtain ⟨w, hw, h⟩ := leaf_vertex_separated D S hL d b' (.inl u) hne.symm
      exact ⟨w, hw, h.symm⟩
    · exact leaf_vertex_separated D S hL c b (.inl v) hne
    · exact leaf_vertex_separated D S hL c b (leaf d b') hne

end Finite

end ProbMetricDimProof.Hardness.Unified
