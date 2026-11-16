import ProbMetricDimProof.Graph.Resolving
import ProbMetricDimProof.Tree.LeafGeometry
import ProbMetricDimProof.PDim.RequiredCoupons

/-!
# Mixed resolving sets and the mixed closed-form value of a tree

For a finite nontrivial tree, a set is mixed resolving exactly when it contains
every leaf.  Geodesics extended to leaves show that the leaf-distance codes
determine the distance from every vertex to every mixed object.
-/

namespace ProbMetricDimProof.Tree.Graph

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem exists_leaf_projecting_edge_of_dist
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (x u v : V) (huv : G.Adj u v) (hfar : G.dist x u = G.dist x v + 1) :
    ∃ l, IsLeaf G l ∧ min (G.dist l u) (G.dist l v) =
      G.dist l x + min (G.dist x u) (G.dist x v) := by
  have hxu : x ≠ u := by
    intro heq
    simp only [heq, SimpleGraph.dist_self] at hfar
    omega
  obtain ⟨l, hl, hgeo⟩ := exists_leaf_beyond G hT hxu
  have hproj : G.dist l u = G.dist l x + G.dist x u := by
    simpa [OnGeodesic, SimpleGraph.dist_comm, Nat.add_comm] using hgeo.symm
  have ht : G.dist l u ≤ G.dist l v + 1 := by
    have h := hT.connected.dist_triangle (u := l) (v := v) (w := u)
    simpa [SimpleGraph.dist_eq_one_iff_adj.mpr huv.symm] using h
  have ht' : G.dist l v ≤ G.dist l x + G.dist x v := hT.connected.dist_triangle
  exact ⟨l, hl, by omega⟩

/-- Some leaf realizes the triangle equality through any chosen vertex. -/
theorem exists_leaf_projecting_mixed_distance
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (hT : G.IsTree) (x : V) (X : ProbMetricDimProof.Graph.MixedObject G) :
    ∃ l, IsLeaf G l ∧ (ProbMetricDimProof.Graph.mixedSystem G).dist l X =
      G.dist l x + (ProbMetricDimProof.Graph.mixedSystem G).dist x X := by
  cases X with
  | vertex v =>
    by_cases hxv : x = v
    · obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
      exact ⟨l, hl, by simp [hxv]⟩
    · obtain ⟨l, hl, hgeo⟩ := exists_leaf_beyond G hT hxv
      refine ⟨l, hl, ?_⟩
      simpa [OnGeodesic, SimpleGraph.dist_comm, Nat.add_comm] using hgeo.symm
  | edge e =>
    obtain ⟨u, v, huv, rfl⟩ := ProbMetricDimProof.Graph.exists_edge_endpoints G e
    simp only [ProbMetricDimProof.Graph.mixed_dist_edge,
      ProbMetricDimProof.Graph.edgeDist_edgeOfAdj]
    rcases hT.dist_eq_dist_add_one_of_adj x huv with hfar | hfar
    · exact exists_leaf_projecting_edge_of_dist G hT x u v huv hfar
    · simpa only [min_comm] using
        exists_leaf_projecting_edge_of_dist G hT x v u huv.symm hfar

/-- The leaf-distance code distinguishes all vertex and edge objects of a tree. -/
theorem leaf_mixed_codes_injective
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V] (hT : G.IsTree)
    {X Y : ProbMetricDimProof.Graph.MixedObject G}
    (h : ∀ l, IsLeaf G l → (ProbMetricDimProof.Graph.mixedSystem G).dist l X =
      (ProbMetricDimProof.Graph.mixedSystem G).dist l Y) : X = Y := by
  have hle (A B : ProbMetricDimProof.Graph.MixedObject G)
      (hAB : ∀ l, IsLeaf G l → (ProbMetricDimProof.Graph.mixedSystem G).dist l A =
        (ProbMetricDimProof.Graph.mixedSystem G).dist l B) (x : V) :
      (ProbMetricDimProof.Graph.mixedSystem G).dist x A ≤
        (ProbMetricDimProof.Graph.mixedSystem G).dist x B := by
    obtain ⟨l, hl, hproj⟩ := exists_leaf_projecting_mixed_distance G hT x A
    have htri := ProbMetricDimProof.Graph.mixed_dist_triangle G hT.connected l x B
    rw [hAB l hl] at hproj
    omega
  apply ProbMetricDimProof.Graph.mixed_codes_injective G hT.connected
  intro x
  exact le_antisymm (hle X Y h x) (hle Y X (fun l hl => (h l hl).symm) x)

/-- Lemma 4.14: mixed resolving sets of a tree are precisely supersets of its leaves. -/
theorem mixed_resolving_iff_contains_leaves
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (hT : G.IsTree) (S : Finset V) :
    ProbMetricDimProof.Graph.MixedResolving G S ↔ treeLeavesFor G ⊆ S := by
  constructor
  · intro hres l hl
    have hleaf : IsLeaf G l := (mem_treeLeavesFor G l).mp hl
    by_contra hlnot
    obtain ⟨v, hlv, _⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hleaf
    let e := ProbMetricDimProof.Graph.edgeOfAdj G hlv
    have hne : (ResolverSystem.MixedObj.vertex v : ProbMetricDimProof.Graph.MixedObject G) ≠
        ResolverSystem.MixedObj.edge e := by intro heq; cases heq
    obtain ⟨s, hs, hdist⟩ := hres (.vertex v) (.edge e) hne
    have hsl : s ≠ l := fun heq => hlnot (heq ▸ hs)
    have hleafdist := leaf_dist_eq_neighbor_add_one G hT hleaf hlv hsl
    apply hdist
    simp only [ProbMetricDimProof.Graph.mixed_dist_vertex,
      ProbMetricDimProof.Graph.mixed_dist_edge, e,
      ProbMetricDimProof.Graph.edgeDist_edgeOfAdj]
    omega
  · intro hle X Y hXY
    by_contra hsep
    apply hXY
    apply leaf_mixed_codes_injective G hT
    intro l hl
    by_contra hdist
    exact hsep ⟨l, hle ((mem_treeLeavesFor G l).mpr hl), hdist⟩

/-- Theorem 4.15, evaluated on the closed-form recurrence side. -/
theorem mixedPDimClosedForm_eq_card_mul_harmonic_leaves
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V] (hT : G.IsTree) :
    ProbMetricDimProof.Graph.mixedPDimClosedForm G =
      (Fintype.card V : Rat) * harmonic (treeLeavesFor G).card := by
  classical
  exact (pdimClosedForm_congr (mixed_resolving_iff_contains_leaves G hT)).trans
    (pdimClosedForm_contains_required (treeLeavesFor G))

theorem mixedResolvingPolynomial_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V] (hT : G.IsTree) :
    ProbMetricDimProof.Graph.mixedResolvingPolynomial G =
      (Polynomial.X : Polynomial Int) ^ (treeLeavesFor G).card *
        (1 + Polynomial.X) ^ (Fintype.card V - (treeLeavesFor G).card) := by
  classical
  exact (resolvingPolynomial_congr (mixed_resolving_iff_contains_leaves G hT)).trans
    (resolvingPolynomial_contains_required (treeLeavesFor G))

end ProbMetricDimProof.Tree.Graph
