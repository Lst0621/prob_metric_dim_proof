import ProbMetricDimProof.Graph.Resolving

/-!
# Uniquely certifying shortest-distance tables

Zero entries, a decreasing predecessor, and the edge-Lipschitz inequality
identify a natural-valued table with actual graph distances. A connected
finite graph has exactly one such table, with entries smaller than its order.
This permits a counting verifier to guess distances without multiplying the count.
-/

namespace ProbMetricDimProof.Graph

/-- Local checks certifying every finite shortest-path distance. -/
structure VertexDistanceCertificate {V : Type*} (G : SimpleGraph V)
    (d : V → V → Nat) : Prop where
  zero : ∀ u v, d u v = 0 ↔ u = v
  predecessor : ∀ u v, u ≠ v → ∃ w, G.Adj u w ∧ d w v + 1 = d u v
  edge_lipschitz : ∀ u w v, G.Adj u w → d u v ≤ d w v + 1

variable {V : Type*} {G : SimpleGraph V} {d : V → V → Nat}

/-- Local certificate checks force the extended distances, even before assuming connectivity. -/
theorem VertexDistanceCertificate.edist_eq (C : VertexDistanceCertificate G d) (u v : V) :
    G.edist u v = (d u v : ℕ∞) := by
  have hex : ∀ n u v, d u v = n → ∃ p : G.Walk u v, p.length = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v hn
      by_cases huv : u = v
      · subst v
        have hn0 : n = 0 := hn.symm.trans ((C.zero u u).mpr rfl)
        exact ⟨.nil, by simp only [SimpleGraph.Walk.length_nil]; omega⟩
      · obtain ⟨w, huw, hd⟩ := C.predecessor u v huv
        obtain ⟨p, hp⟩ := ih (d w v) (by omega) w v rfl
        exact ⟨.cons huw p, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
  have hlo : ∀ {a b : V} (p : G.Walk a b), d a b ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp [(C.zero _ _).mpr rfl]
    | @cons a w b haw p ih =>
      have hh := C.edge_lipschitz a w b haw
      simp only [SimpleGraph.Walk.length_cons]
      omega
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hex (d u v) u v rfl
    simpa only [hp] using p.edist_le
  · unfold SimpleGraph.edist
    apply le_iInf
    intro p
    exact_mod_cast hlo p

theorem VertexDistanceCertificate.dist_eq (C : VertexDistanceCertificate G d) (u v : V) :
    G.dist u v = d u v := by
  simp [SimpleGraph.dist, C.edist_eq]

theorem VertexDistanceCertificate.connected [Nonempty V] (C : VertexDistanceCertificate G d) :
    G.Connected := by
  constructor
  intro u v
  apply SimpleGraph.reachable_of_edist_ne_top
  rw [C.edist_eq]
  simp

/-- Actual distances satisfy the certificate checks on every connected graph. -/
theorem vertexDistanceCertificate_dist (hconn : G.Connected) :
    VertexDistanceCertificate G G.dist where
  zero _ _ := hconn.dist_eq_zero_iff
  predecessor u v huv := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    cases p with
    | nil => exact (huv rfl).elim
    | @cons u w v huw p =>
      refine ⟨w, huw, ?_⟩
      have htail := SimpleGraph.dist_le p
      have htri := hconn.dist_triangle (u := u) (v := w) (w := v)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr huw] at htri
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega
  edge_lipschitz u w v huw := by
    have htri := hconn.dist_triangle (u := u) (v := w) (w := v)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr huw] at htri
    omega

/-- Finite connected graph distances fit in a block of `|V|` unary bits. -/
theorem dist_lt_card [Fintype V] (hconn : G.Connected) (u v : V) :
    G.dist u v < Fintype.card V := by
  obtain ⟨p, hpath, hp⟩ := hconn.exists_path_of_dist u v
  rw [← hp]
  exact hpath.length_lt

end ProbMetricDimProof.Graph
