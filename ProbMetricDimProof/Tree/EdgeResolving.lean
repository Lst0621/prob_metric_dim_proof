import ProbMetricDimProof.Tree.StandardCriterion
import ProbMetricDimProof.Graph.Resolving
import ProbMetricDimProof.PDim.ProfileComparison

/-!
# Equality of standard and edge resolving families of trees

For trees of order at least three, the full families coincide (Proposition
4.12), so their polynomials and closed-form recurrence values coincide too.
The order restriction excludes the one-edge tree, whose empty set resolves
its only edge but does not resolve its vertices.
-/

namespace ProbMetricDimProof.Tree.Graph

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

def EdgeResolving (G : SimpleGraph V) (S : Finset V) : Prop :=
  (ProbMetricDimProof.Graph.edgeSystem G).Resolving S

theorem dist_mod_two_add (G : SimpleGraph V) (hT : G.IsTree) (s u v : V) :
    (G.dist s u + G.dist u v) % 2 = G.dist s v % 2 := by
  obtain ⟨m, huv, hsu, hsv⟩ := exists_geodesic_median G hT s u v
  unfold OnGeodesic at huv hsu hsv
  rw [SimpleGraph.dist_comm (G := G) (u := u) (v := m)] at huv
  omega

omit [Fintype V] [DecidableEq V] in
private theorem exists_even_edge_endpoints
    (G : SimpleGraph V) (hT : G.IsTree) (u : V) (e : G.edgeSet) :
    ∃ a b, ∃ hab : G.Adj a b, G.dist u a % 2 = 0 ∧ e = ProbMetricDimProof.Graph.edgeOfAdj G hab := by
  obtain ⟨a, b, hab, rfl⟩ := ProbMetricDimProof.Graph.exists_edge_endpoints G e
  by_cases heven : G.dist u a % 2 = 0
  · exact ⟨a, b, hab, heven, rfl⟩
  · have hdist := hT.dist_eq_dist_add_one_of_adj u hab
    have hevenB : G.dist u b % 2 = 0 := by omega
    refine ⟨b, a, hab.symm, hevenB, ?_⟩
    exact Subtype.ext Sym2.eq_swap

/-- Standard resolution implies edge resolution in a tree. -/
theorem edgeResolving_of_resolving
    (G : SimpleGraph V) (hT : G.IsTree) {S : Finset V} (hres : Resolving G S) :
    EdgeResolving G S := by
  classical
  intro e f hef
  by_contra hsep
  have hcodes : ∀ s ∈ S, ProbMetricDimProof.Graph.edgeDist G s e =
      ProbMetricDimProof.Graph.edgeDist G s f := by
    intro s hs
    by_contra hne
    exact hsep ⟨s, hs, hne⟩
  obtain ⟨u, v, huv, rfl⟩ := ProbMetricDimProof.Graph.exists_edge_endpoints G e
  obtain ⟨a, b, hab, heven, rfl⟩ := exists_even_edge_endpoints G hT u f
  have hvertex (s : V) (hs : s ∈ S) : G.dist s u = G.dist s a ∧ G.dist s v = G.dist s b := by
    have hpar := dist_mod_two_add G hT s u a
    have he := hT.dist_eq_dist_add_one_of_adj s huv
    have hf := hT.dist_eq_dist_add_one_of_adj s hab
    have hc := hcodes s hs
    simp only [ProbMetricDimProof.Graph.edgeDist_edgeOfAdj] at hc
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
  simp [ProbMetricDimProof.Graph.edgeOfAdj, hua, hvb]

/-- Distinct vertices with a common distance code determine two empty directions. -/
theorem exists_equal_distance_midpoint
    (G : SimpleGraph V) (hT : G.IsTree) {s x y : V}
    (hxy : x ≠ y) (hs : G.dist s x = G.dist s y) :
    ∃ m a b, G.Adj m a ∧ G.Adj m b ∧ a ≠ b ∧
      RootedSide G m a x ∧ RootedSide G m b y ∧ G.dist m x = G.dist m y := by
  obtain ⟨m, hgeo, hmx, hmy⟩ := exists_geodesic_median G hT s x y
  have heq : G.dist m x = G.dist m y := by
    unfold OnGeodesic at hmx hmy
    omega
  have hxm : x ≠ m := by
    intro he
    have hzero : G.dist m y = 0 := by simpa [he] using heq.symm
    exact hxy (he.trans (hT.connected.dist_eq_zero_iff.mp hzero))
  have hym : y ≠ m := by
    intro he
    have hzero : G.dist m x = 0 := by simpa [he] using heq
    exact hxy ((hT.connected.dist_eq_zero_iff.mp hzero).symm.trans he.symm)
  obtain ⟨a, ha, _⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hxm
  obtain ⟨b, hb, _⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hym
  exact ⟨m, a, b, ha.1, hb.1,
    rootedSide_neighbors_ne_of_onGeodesic G hT ha.1 hb.1 ha.2 hb.2 hgeo, ha.2, hb.2, heq⟩

theorem side_missed_of_equal_distance_codes
    (G : SimpleGraph V) (hT : G.IsTree) {S : Finset V} {m a b x y : V}
    (ha : G.Adj m a) (hb : G.Adj m b) (hab : a ≠ b)
    (hx : RootedSide G m a x) (hy : RootedSide G m b y)
    (heq : G.dist m x = G.dist m y)
    (hcodes : ∀ s ∈ S, G.dist s x = G.dist s y) : ¬ HitsSide G S m a := by
  rintro ⟨s, hs, hsa⟩
  have hcross := onGeodesic_root_of_rootedSide_ne G hT ha hb hab hsa hy
  have htri : G.dist s x ≤ G.dist s a + G.dist a x := hT.connected.dist_triangle
  have hsm : G.dist s m = G.dist s a + 1 := by
    simpa [RootedSide, SimpleGraph.dist_comm] using hsa
  have hmx : G.dist m x = G.dist a x + 1 := hx
  have hc := hcodes s hs
  unfold OnGeodesic at hcross
  omega

omit [Fintype V] [DecidableEq V] in
theorem edgeOfAdj_ne_of_neighbors_ne
    (G : SimpleGraph V) {m a b : V} (ha : G.Adj m a) (hb : G.Adj m b) (hab : a ≠ b) :
    ProbMetricDimProof.Graph.edgeOfAdj G ha ≠ ProbMetricDimProof.Graph.edgeOfAdj G hb := by
  intro heq
  have he := Sym2.eq_iff.mp (congrArg Subtype.val heq)
  rcases he with ⟨_, he⟩ | ⟨_, he⟩
  · exact hab he
  · exact ha.ne' he

omit [Fintype V] [DecidableEq V] in
/-- An edge resolving set cannot avoid two neighbor sides of the same vertex. -/
theorem not_both_sides_missed_of_edgeResolving
    (G : SimpleGraph V) (hT : G.IsTree) {S : Finset V} (hres : EdgeResolving G S)
    {m a b : V} (ha : G.Adj m a) (hb : G.Adj m b) (hab : a ≠ b)
    (hmissA : ¬ HitsSide G S m a) (hmissB : ¬ HitsSide G S m b) : False := by
  obtain ⟨s, hs, hdist⟩ := hres _ _ (edgeOfAdj_ne_of_neighbors_ne G ha hb hab)
  have hfar (u : V) (hu : G.Adj m u) (hmiss : ¬ HitsSide G S m u) :
      G.dist s u = G.dist s m + 1 := by
    rcases hT.dist_eq_dist_add_one_of_adj s hu with hnear | hfar
    · exfalso
      exact hmiss ⟨s, hs, by simpa [RootedSide, SimpleGraph.dist_comm] using hnear⟩
    · exact hfar
  change ProbMetricDimProof.Graph.edgeDist G s _ ≠ ProbMetricDimProof.Graph.edgeDist G s _ at hdist
  simp only [ProbMetricDimProof.Graph.edgeDist_edgeOfAdj] at hdist
  have hA := hfar a ha hmissA
  have hB := hfar b hb hmissB
  omega

theorem resolving_of_edgeResolving_of_nonempty
    (G : SimpleGraph V) (hT : G.IsTree) {S : Finset V}
    (hres : EdgeResolving G S) (hS : S.Nonempty) : Resolving G S := by
  classical
  intro x y hxy
  by_contra hsep
  have hcodes : ∀ s ∈ S, G.dist s x = G.dist s y := by
    intro s hs
    by_contra hne
    exact hsep ⟨s, hs, hne⟩
  obtain ⟨s, hs⟩ := hS
  obtain ⟨m, a, b, ha, hb, hab, hx, hy, heq⟩ := exists_equal_distance_midpoint G hT hxy (hcodes s hs)
  exact not_both_sides_missed_of_edgeResolving G hT hres ha hb hab
    (side_missed_of_equal_distance_codes G hT ha hb hab hx hy heq hcodes)
    (side_missed_of_equal_distance_codes G hT hb ha hab.symm hy hx heq.symm
      (fun s hs => (hcodes s hs).symm))

omit [DecidableEq V] in
theorem nonempty_of_edgeResolving
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 3 ≤ Fintype.card V) {S : Finset V} (hres : EdgeResolving G S) : S.Nonempty := by
  have htree := hT.card_edgeFinset
  have hcard : 1 < G.edgeFinset.card := by omega
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp hcard
  have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
  have hf' : f ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp hf
  obtain ⟨s, hs, _⟩ := hres ⟨e, he'⟩ ⟨f, hf'⟩ (fun h => hef (congrArg Subtype.val h))
  exact ⟨s, hs⟩

/-- Proposition 4.12: the standard and edge resolving families coincide. -/
theorem edgeResolving_iff_resolving
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 3 ≤ Fintype.card V) (S : Finset V) : EdgeResolving G S ↔ Resolving G S :=
  ⟨fun h => resolving_of_edgeResolving_of_nonempty G hT h (nonempty_of_edgeResolving G hT hn h),
    edgeResolving_of_resolving G hT⟩

attribute [local instance] Classical.propDecidable in
theorem edge_pdimClosedForm_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    pdimClosedForm V (EdgeResolving G) = pdimClosedForm V (Resolving G) :=
  pdimClosedForm_congr (edgeResolving_iff_resolving G hT hn)

attribute [local instance] Classical.propDecidable in
theorem edge_resolvingPolynomial_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    ProbMetricDimProof.resolvingPolynomial V (EdgeResolving G) = resolvingPolynomial G :=
  resolvingPolynomial_congr (edgeResolving_iff_resolving G hT hn)

end ProbMetricDimProof.Tree.Graph
