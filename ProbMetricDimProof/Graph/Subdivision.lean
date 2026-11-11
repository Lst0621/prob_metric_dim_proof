import ProbMetricDimProof.Graph.Resolving

/-! # Distances in the graph obtained by subdividing every edge once -/

namespace ProbMetricDimProof.Graph

open SimpleGraph

variable {V : Type*}

/-- Original vertices and one new vertex for each unordered edge. -/
def subdivisionGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj x y := match x, y with
    | .inl v, .inr e => v ∈ e.val
    | .inr e, .inl v => v ∈ e.val
    | _, _ => False
  symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

def subdivideWalk (G : SimpleGraph V) {u v : V} :
    G.Walk u v → (subdivisionGraph G).Walk (.inl u) (.inl v)
  | .nil => .nil
  | .cons h p => .cons (v := .inr (edgeOfAdj G h))
      (by change _ ∈ (edgeOfAdj G h).val; simp [edgeOfAdj])
      (.cons (by change _ ∈ (edgeOfAdj G h).val; simp [edgeOfAdj]) (subdivideWalk G p))

theorem subdivideWalk_length (G : SimpleGraph V) {u v : V} (p : G.Walk u v) :
    (subdivideWalk G p).length = 2 * p.length := by
  induction p with
  | nil => simp [subdivideWalk]
  | cons h p ih => simp only [subdivideWalk, Walk.length_cons, ih]; omega

theorem subdivisionGraph_connected (G : SimpleGraph V) (hc : G.Connected) :
    (subdivisionGraph G).Connected := by
  classical
  haveI : Nonempty V := hc.nonempty
  let root : V := Classical.choice inferInstance
  have hreach (x : V ⊕ G.edgeSet) : (subdivisionGraph G).Reachable (.inl root) x := by
    cases x with
    | inl v =>
      obtain ⟨p⟩ := hc root v
      exact ⟨subdivideWalk G p⟩
    | inr e =>
      obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
      obtain ⟨p⟩ := hc root u
      exact ⟨(subdivideWalk G p).concat (by change u ∈ (edgeOfAdj G huv).val; simp [edgeOfAdj])⟩
  exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩

private theorem endpoint_distance_bounds (G : SimpleGraph V) (hc : G.Connected)
    (s v : V) (e : G.edgeSet) (hv : v ∈ e.val) :
    edgeDist G s e ≤ G.dist s v ∧ G.dist s v ≤ edgeDist G s e + 1 := by
  obtain ⟨u, w, huw, rfl⟩ := exists_edge_endpoints G e
  have hmem : v = u ∨ v = w := by simpa [edgeOfAdj] using hv
  have htri : G.dist s u ≤ G.dist s w + 1 := by
    simpa only [dist_eq_one_iff_adj.mpr huw.symm] using
      (hc.dist_triangle (u := s) (v := w) (w := u))
  have htri' : G.dist s w ≤ G.dist s u + 1 := by
    simpa only [dist_eq_one_iff_adj.mpr huw] using
      (hc.dist_triangle (u := s) (v := u) (w := w))
  rw [edgeDist_edgeOfAdj]
  rcases hmem with rfl | rfl <;> omega

noncomputable def subdivisionPotential (G : SimpleGraph V) (s : V) : V ⊕ G.edgeSet → Nat
  | .inl v => 2 * G.dist s v
  | .inr e => 2 * edgeDist G s e + 1

theorem subdivisionPotential_adj (G : SimpleGraph V) (hc : G.Connected) (s : V)
    {x y : V ⊕ G.edgeSet} (hxy : (subdivisionGraph G).Adj x y) :
    subdivisionPotential G s y ≤ subdivisionPotential G s x + 1 := by
  cases x with
  | inl v =>
    cases y with
    | inl w => exact False.elim hxy
    | inr e =>
      have hb := endpoint_distance_bounds G hc s v e hxy
      change 2 * edgeDist G s e + 1 ≤ 2 * G.dist s v + 1
      omega
  | inr e =>
    cases y with
    | inr f => exact False.elim hxy
    | inl v =>
      have hb := endpoint_distance_bounds G hc s v e hxy
      change 2 * G.dist s v ≤ (2 * edgeDist G s e + 1) + 1
      omega

theorem subdivisionPotential_walk (G : SimpleGraph V) (hc : G.Connected) (s : V)
    {x y : V ⊕ G.edgeSet} (p : (subdivisionGraph G).Walk x y) :
    subdivisionPotential G s y ≤ subdivisionPotential G s x + p.length := by
  induction p with
  | nil => simp
  | @cons x z y h p ih =>
    have hstep := subdivisionPotential_adj G hc s h
    simp only [Walk.length_cons]
    omega

theorem subdivisionPotential_le_dist (G : SimpleGraph V) (hc : G.Connected) (s : V)
    (x : V ⊕ G.edgeSet) : subdivisionPotential G s x ≤ (subdivisionGraph G).dist (.inl s) x := by
  obtain ⟨p, hp⟩ := (subdivisionGraph_connected G hc).exists_walk_length_eq_dist (.inl s) x
  have h := subdivisionPotential_walk G hc s p
  simpa only [subdivisionPotential, SimpleGraph.dist_self, mul_zero, zero_add, hp] using h

/-- Distances between original vertices double under subdivision. -/
theorem subdivision_dist_vertex (G : SimpleGraph V) (hc : G.Connected) (s v : V) :
    (subdivisionGraph G).dist (.inl s) (.inl v) = 2 * G.dist s v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist s v
    have h := SimpleGraph.dist_le (subdivideWalk G p)
    rwa [subdivideWalk_length, hp] at h
  · exact subdivisionPotential_le_dist G hc s (.inl v)

/-- Distance to the subdivision vertex of an edge is twice edge distance plus one. -/
theorem subdivision_dist_edge (G : SimpleGraph V) (hc : G.Connected) (s : V) (e : G.edgeSet) :
    (subdivisionGraph G).dist (.inl s) (.inr e) = 2 * edgeDist G s e + 1 := by
  apply le_antisymm
  · obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
    have hu : (subdivisionGraph G).Adj (.inl u) (.inr (edgeOfAdj G huv)) := by
      change u ∈ (edgeOfAdj G huv).val
      simp [edgeOfAdj]
    have hv : (subdivisionGraph G).Adj (.inl v) (.inr (edgeOfAdj G huv)) := by
      change v ∈ (edgeOfAdj G huv).val
      simp [edgeOfAdj]
    have htu := (subdivisionGraph_connected G hc).dist_triangle
      (u := .inl s) (v := .inl u) (w := .inr (edgeOfAdj G huv))
    have htv := (subdivisionGraph_connected G hc).dist_triangle
      (u := .inl s) (v := .inl v) (w := .inr (edgeOfAdj G huv))
    rw [subdivision_dist_vertex G hc, dist_eq_one_iff_adj.mpr hu] at htu
    rw [subdivision_dist_vertex G hc, dist_eq_one_iff_adj.mpr hv] at htv
    rw [edgeDist_edgeOfAdj]
    omega
  · exact subdivisionPotential_le_dist G hc s (.inr e)

/-- Lemma 4.1: edge resolution is equivalent to distinguishing the inserted
subdivision vertices using the original landmarks. -/
theorem edge_resolving_iff_subdivision (G : SimpleGraph V) (hc : G.Connected) (S : Finset V) :
    (edgeSystem G).Resolving S ↔
      ∀ e f : G.edgeSet, e ≠ f → ∃ s ∈ S,
        (subdivisionGraph G).dist (.inl s) (.inr e) ≠
          (subdivisionGraph G).dist (.inl s) (.inr f) := by
  constructor
  · intro h e f hef
    obtain ⟨s, hs, hdist⟩ := h e f hef
    refine ⟨s, hs, ?_⟩
    rw [subdivision_dist_edge G hc, subdivision_dist_edge G hc]
    change edgeDist G s e ≠ edgeDist G s f at hdist
    omega
  · intro h e f hef
    obtain ⟨s, hs, hdist⟩ := h e f hef
    refine ⟨s, hs, ?_⟩
    rw [subdivision_dist_edge G hc, subdivision_dist_edge G hc] at hdist
    change edgeDist G s e ≠ edgeDist G s f
    omega

end ProbMetricDimProof.Graph
