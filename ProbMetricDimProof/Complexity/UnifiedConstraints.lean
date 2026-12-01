import ProbMetricDimProof.Complexity.UnifiedGadget

/-! The leaf and source-cover constraints common to the three resolving notions. -/

namespace ProbMetricDimProof.Hardness.Unified

open ProbMetricDimProof.Graph SimpleGraph

attribute [local instance] Classical.propDecidable

variable {α ε : Type*} {m : Nat} (D : EdgeList α ε)

def probeWitness (g : ε) (w : Vertex α ε m) : Prop :=
  w = probe g true ∨ w = probe g false ∨ ∃ x, w = choice x ∧ incident D g x

private theorem dist_choice_probe_true (g : ε) (x : α) (hx : incident D g x) :
    (graph (m := m) D).dist (choice x) (probe g true) = 1 :=
  dist_eq_one_iff_adj.mpr ((probe_choice_adj D g true x).mpr ⟨rfl, hx⟩).symm

private theorem dist_choice_probe_false_ge (g : ε) (x : α) :
    2 ≤ (graph (m := m) D).dist (choice x) (probe g false) := by
  have hpos := (connected (m := m) D).pos_dist_of_ne (u := choice x) (v := probe g false) (by simp)
  have hne : (graph (m := m) D).dist (choice x) (probe g false) ≠ 1 := by
    intro h
    have hadj := (probe_choice_adj D g false x).mp (dist_eq_one_iff_adj.mp h).symm
    simp at hadj
  omega

theorem probe_vertex_dist_ne_iff (g : ε) (w : Vertex α ε m) :
    (graph D).dist w (probe g true) ≠ (graph D).dist w (probe g false) ↔
      probeWitness D g w := by
  constructor
  · intro h
    by_contra hno
    simp only [probeWitness, not_or, not_exists, not_and] at hno
    exact h (probe_dist_eq D g w hno.1 hno.2.1 fun x hx he => hno.2.2 x he hx)
  · rintro (rfl | rfl | ⟨x, rfl, hx⟩)
    · rw [SimpleGraph.dist_self]
      intro h
      have he := (connected D).dist_eq_zero_iff.mp h.symm
      simp at he
    · simp [(connected D).dist_eq_zero_iff]
    · rw [dist_choice_probe_true D g x hx]
      have h := dist_choice_probe_false_ge (m := m) D g x
      omega

private theorem probe_adj_of_common (g : ε) (b : Bool) (v : Vertex α ε m)
    (hv : (graph D).Adj (probe g false) v) : (graph D).Adj (probe g b) v := by
  cases b
  · exact hv
  · exact (probe_true_adj_iff D g v).mpr (Or.inl hv)

/-- An edge joining one test vertex to a common neighbour of the two tests. -/
def probeEdge (g : ε) (b : Bool) (v : Vertex α ε m)
    (hv : (graph D).Adj (probe g false) v) : (graph (m := m) D).edgeSet :=
  edgeOfAdj _ (probe_adj_of_common D g b v hv).symm

theorem probe_edges_ne (g : ε) (v : Vertex α ε m) (hv : (graph D).Adj (probe g false) v) :
    probeEdge D g true v hv ≠ probeEdge D g false v hv := by
  intro h
  have he := Sym2.eq_iff.mp (congrArg Subtype.val h)
  rcases he with he | he
  · simpa [probeEdge, edgeOfAdj] using he.2
  · exact hv.ne he.1.symm

theorem probe_edge_dist_ne_iff (g : ε) (v w : Vertex α ε m)
    (hv : (graph D).Adj (probe g false) v) :
    edgeDist (graph D) w (probeEdge D g true v hv) ≠
        edgeDist (graph D) w (probeEdge D g false v hv) ↔ probeWitness D g w := by
  simp only [probeEdge, edgeDist_edgeOfAdj]
  constructor
  · intro h
    by_contra hno
    simp only [probeWitness, not_or, not_exists, not_and] at hno
    have he := probe_dist_eq D g w hno.1 hno.2.1 fun x hx hw => hno.2.2 x hw hx
    exact h (congrArg (min ((graph D).dist w v)) he)
  · rintro (rfl | rfl | ⟨x, rfl, hx⟩)
    · rw [SimpleGraph.dist_self, min_zero, dist_eq_one_iff_adj.mpr (probe_adj_of_common D g true v hv)]
      have hpos := (connected (m := m) D).pos_dist_of_ne
        (u := probe g true) (v := probe g false) (by simp)
      omega
    · rw [SimpleGraph.dist_self, min_zero, dist_eq_one_iff_adj.mpr hv]
      have hpos := (connected (m := m) D).pos_dist_of_ne
        (u := probe g false) (v := probe g true) (by simp)
      omega
    · rw [dist_choice_probe_true D g x hx]
      have hge := dist_choice_probe_false_ge (m := m) D g x
      have hne : choice x ≠ v := by
        intro he
        rw [← he] at hv
        simp at hv
      have hpos := (connected D).pos_dist_of_ne hne
      have hn1 : (graph D).dist (choice x) v ≠ 1 :=
        fun h => probe_neighbour_not_adj_choice D g x v hv (dist_eq_one_iff_adj.mp h)
      omega

def HitsLeafPairs (S : Finset (Vertex α ε m)) : Prop :=
  ∀ c, leaf c false ∈ S ∨ leaf c true ∈ S

def ContainsLeaves (S : Finset (Vertex α ε m)) : Prop :=
  ∀ c b, leaf c b ∈ S

def HitsProbes (S : Finset (Vertex α ε m)) : Prop :=
  ∀ g, ∃ w ∈ S, probeWitness D g w

section Finite

variable [Fintype α] [Fintype ε]

theorem leaf_degree (c : Centre α ε m) (b : Bool) : (graph D).degree (leaf c b) = 1 := by
  classical
  apply degree_eq_one_iff_existsUnique_adj.mpr
  exact ⟨centre c, leaf_centre_adj D c b, fun v hv => (leaf_adj_iff D c b v).mp hv⟩

theorem vertex_hits_leaf_pairs (S : Finset (Vertex α ε m))
    (hS : (vertexSystem (graph D)).Resolving S) : HitsLeafPairs S := by
  classical
  intro c
  obtain ⟨w, hw, hdist⟩ := hS (leaf c false) (leaf c true) (by simp)
  by_contra! hno
  have hl : w ≠ leaf c false := fun h => hno.1 (h ▸ hw)
  have hr : w ≠ leaf c true := fun h => hno.2 (h ▸ hw)
  exact hdist ((leaf_dist_eq_parent_add_one _ (connected D) (leaf_degree D c false)
    (leaf_centre_adj D c false) hl).trans
    (leaf_dist_eq_parent_add_one _ (connected D) (leaf_degree D c true)
      (leaf_centre_adj D c true) hr).symm)

theorem edge_hits_leaf_pairs (S : Finset (Vertex α ε m))
    (hS : (edgeSystem (graph D)).Resolving S) : HitsLeafPairs S := by
  classical
  intro c
  exact edge_resolving_hits_leaf_pair _ (connected D) (by simp)
    (leaf_degree D c false) (leaf_degree D c true)
    (leaf_centre_adj D c false) (leaf_centre_adj D c true) hS

theorem mixed_contains_leaves (S : Finset (Vertex α ε m))
    (hS : (mixedSystem (graph D)).Resolving S) : ContainsLeaves S := by
  classical
  intro c b
  exact leaf_mem_of_mixedResolving _ (connected D) hS (leaf_degree D c b)

end Finite

theorem vertex_hits_probes (S : Finset (Vertex α ε m))
    (hS : (vertexSystem (graph D)).Resolving S) : HitsProbes D S := by
  intro g
  obtain ⟨w, hw, he⟩ := hS (probe g true) (probe g false) (by simp)
  exact ⟨w, hw, (probe_vertex_dist_ne_iff D g w).mp he⟩

theorem edge_hits_probes (S : Finset (Vertex α ε m))
    (hS : (edgeSystem (graph D)).Resolving S) : HitsProbes D S := by
  intro g
  let c : Vertex α ε m := centre (.test g)
  let hc := probe_centre_adj (m := m) D g false
  obtain ⟨w, hw, he⟩ := hS (probeEdge D g true c hc) (probeEdge D g false c hc) (probe_edges_ne D g c hc)
  exact ⟨w, hw, (probe_edge_dist_ne_iff D g c w hc).mp he⟩

theorem mixed_hits_probes (S : Finset (Vertex α ε m))
    (hS : (mixedSystem (graph D)).Resolving S) : HitsProbes D S := by
  apply vertex_hits_probes D S
  intro u v huv
  exact hS (.vertex u) (.vertex v) (by simpa using huv)

end ProbMetricDimProof.Hardness.Unified
