import ProbMetricDimProof.Tree.GraphResolving

/-!
# Extending tree geodesics to leaves

A geodesic from `y` through `x ≠ y` can be extended to a leaf.  The proof
maximizes distance from `y` among the vertices beyond `x`.
-/

namespace ProbMetricDimProof.Tree.Graph

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Extend the geodesic from `y` through a distinct vertex `x` to a leaf. -/
theorem exists_leaf_beyond (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) {x y : V} (hxy : x ≠ y) :
    ∃ l, IsLeaf G l ∧ OnGeodesic G y l x := by
  classical
  let candidates := (Finset.univ : Finset V).filter (fun l => OnGeodesic G y l x)
  have hx : x ∈ candidates := by simp [candidates, OnGeodesic]
  obtain ⟨l, hl, hmax⟩ := candidates.exists_max_image (G.dist y) ⟨x, hx⟩
  have hgeo : OnGeodesic G y l x := (Finset.mem_filter.mp hl).2
  have hpos : 0 < G.dist y x := hT.connected.pos_dist_of_ne hxy.symm
  have hly : y ≠ l := by
    intro heq
    unfold OnGeodesic at hgeo
    simp only [← heq, SimpleGraph.dist_self] at hgeo
    omega
  obtain ⟨p, hp, huniq⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hly
  have hside (q : V) (hq : G.Adj l q) : RootedSide G l q y := by
    rcases hT.dist_eq_dist_add_one_of_adj y hq with hnear | hfar
    · simpa [RootedSide, SimpleGraph.dist_comm] using hnear
    · exfalso
      have htri : G.dist x q ≤ G.dist x l + 1 := by
        have ht : G.dist x q ≤ G.dist x l + G.dist l q := hT.connected.dist_triangle
        simpa [SimpleGraph.dist_eq_one_iff_adj.mpr hq] using ht
      have htri' : G.dist y q ≤ G.dist y x + G.dist x q := hT.connected.dist_triangle
      have hqgeo : OnGeodesic G y q x := by
        unfold OnGeodesic at hgeo ⊢
        omega
      have hqmem : q ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqgeo⟩
      have hle := hmax q hqmem
      omega
  refine ⟨l, ?_, hgeo⟩
  exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    ⟨p, hp.1, fun q hq => huniq q ⟨hq, hside q hq⟩⟩

/-- Every vertex other than a leaf lies beyond its unique neighbor from that leaf. -/
theorem leaf_dist_eq_neighbor_add_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) {l v x : V} (hl : IsLeaf G l) (hlv : G.Adj l v) (hx : x ≠ l) :
    G.dist x l = G.dist x v + 1 := by
  obtain ⟨p, hp, _⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hx
  obtain ⟨q, hq, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
  have hpv : p = v := (huniq p hp.1).trans (huniq v hlv).symm
  simpa [RootedSide, SimpleGraph.dist_comm, hpv] using hp.2

end ProbMetricDimProof.Tree.Graph
