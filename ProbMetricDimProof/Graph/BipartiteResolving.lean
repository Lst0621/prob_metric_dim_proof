import ProbMetricDimProof.Graph.Resolving
import ProbMetricDimProof.PDim.ProfileComparison
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Resolving sets distinguish edges in connected bipartite graphs

This proves the general bipartite implication cited in the proof of
Proposition 4.12. A two-coloring fixes the parity of every walk between
two vertices. Equal edge codes therefore give equal vertex codes when the
endpoints are oriented consistently with the bipartition.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph

attribute [local instance] Classical.propDecidable

variable {V : Type*}

theorem twoColoring_walk_parity (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    {u v : V} (p : G.Walk u v) :
    (p.length + (c u).val) % 2 = (c v).val := by
  induction p with
  | nil => simp [Nat.mod_eq_of_lt (c _).isLt]
  | @cons u w v huw p ih =>
    have hne : (c u).val ≠ (c w).val := by
      intro heq
      exact c.valid huw (Fin.ext heq)
    have hu := (c u).isLt
    have hw := (c w).isLt
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem twoColoring_dist_parity (G : SimpleGraph V) (hc : G.Connected)
    (c : G.Coloring (Fin 2)) (u v : V) :
    (G.dist u v + (c u).val) % 2 = (c v).val := by
  obtain ⟨p, _, hp⟩ := hc.exists_path_of_dist u v
  simpa only [hp] using twoColoring_walk_parity G c p

theorem bipartite_dist_mod_two_add (G : SimpleGraph V) (hc : G.Connected)
    (hb : G.IsBipartite) (s u v : V) :
    (G.dist s u + G.dist u v) % 2 = G.dist s v % 2 := by
  obtain ⟨c⟩ := hb
  have hsu := twoColoring_dist_parity G hc c s u
  have huv := twoColoring_dist_parity G hc c u v
  have hsv := twoColoring_dist_parity G hc c s v
  have hs := (c s).isLt
  have hu := (c u).isLt
  have hv := (c v).isLt
  omega

theorem bipartite_dist_eq_dist_add_one_of_adj (G : SimpleGraph V)
    (hc : G.Connected) (hb : G.IsBipartite) (s : V) {u v : V} (huv : G.Adj u v) :
    G.dist s u = G.dist s v + 1 ∨ G.dist s v = G.dist s u + 1 := by
  have hdiff := huv.diff_dist_adj (u := s)
  have hpar := bipartite_dist_mod_two_add G hc hb s u v
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr huv] at hpar
  omega

private theorem exists_even_edge_endpoints_bipartite
    (G : SimpleGraph V) (hc : G.Connected) (hb : G.IsBipartite) (u : V) (e : G.edgeSet) :
    ∃ a b, ∃ hab : G.Adj a b, G.dist u a % 2 = 0 ∧ e = edgeOfAdj G hab := by
  obtain ⟨a, b, hab, rfl⟩ := exists_edge_endpoints G e
  by_cases heven : G.dist u a % 2 = 0
  · exact ⟨a, b, hab, heven, rfl⟩
  · have hdist := bipartite_dist_eq_dist_add_one_of_adj G hc hb u hab
    have hevenB : G.dist u b % 2 = 0 := by omega
    refine ⟨b, a, hab.symm, hevenB, ?_⟩
    exact Subtype.ext Sym2.eq_swap

/-- Every vertex resolving set in a connected bipartite graph resolves its edges. -/
theorem edge_resolving_of_vertex_resolving_bipartite
    (G : SimpleGraph V) (hc : G.Connected) (hb : G.IsBipartite)
    {S : Finset V} (hres : (vertexSystem G).Resolving S) :
    (edgeSystem G).Resolving S := by
  classical
  intro e f hef
  by_contra hsep
  have hcodes : ∀ s ∈ S, edgeDist G s e = edgeDist G s f := by
    intro s hs
    by_contra hne
    exact hsep ⟨s, hs, hne⟩
  obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
  obtain ⟨a, b, hab, heven, rfl⟩ := exists_even_edge_endpoints_bipartite G hc hb u f
  have hvertex (s : V) (hs : s ∈ S) : G.dist s u = G.dist s a ∧ G.dist s v = G.dist s b := by
    have hpar := bipartite_dist_mod_two_add G hc hb s u a
    have he := bipartite_dist_eq_dist_add_one_of_adj G hc hb s huv
    have hf := bipartite_dist_eq_dist_add_one_of_adj G hc hb s hab
    have hcode := hcodes s hs
    simp only [edgeDist_edgeOfAdj] at hcode
    omega
  have hua : u = a := by
    by_contra hne
    obtain ⟨s, hs, hdist⟩ := hres u a hne
    exact hdist (hvertex s hs).1
  have hvb : v = b := by
    by_contra hne
    obtain ⟨s, hs, hdist⟩ := hres v b hne
    exact hdist (hvertex s hs).2
  apply hef
  apply Subtype.ext
  simp [edgeOfAdj, hua, hvb]

theorem edge_pdim_le_vertex_of_bipartite [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc : G.Connected) (hb : G.IsBipartite) :
    pdimClosedForm V (edgeSystem G).Resolving ≤ pdimClosedForm V (vertexSystem G).Resolving := by
  classical
  exact pdimClosedForm_antitone (fun _ hS => edge_resolving_of_vertex_resolving_bipartite G hc hb hS)

end ProbMetricDimProof.Graph
