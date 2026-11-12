import ProbMetricDimProof.Graph.Extremal
import ProbMetricDimProof.Graph.CoTwoEdges

/-!
# The neighbourhood characterization of maximum edge dimension

This formalizes the criterion of Zubrilina, Theorem 2.2 of
*On Edge Dimension of a Graph* (arXiv:1611.01904): every vertex pair has a
common neighbour adjacent to all of its non-mutual neighbours.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph

attribute [local instance] Classical.propDecidable

variable {V : Type*} [DecidableEq V]

/-- A common neighbour dominates all neighbours belonging to exactly one
of the two open neighbourhoods. -/
def HasDominatingCommonNeighbor (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ u, G.Adj u x ∧ G.Adj u y ∧ ∀ w,
    ((G.Adj w x ∧ ¬ G.Adj w y) ∨ (G.Adj w y ∧ ¬ G.Adj w x)) → G.Adj w u

def HasEdgeMaximumNeighborhoodProperty (G : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → HasDominatingCommonNeighbor G x y

/-- Equal codes on a co-two set force the shared endpoint to dominate the
exclusive neighbours of the two omitted vertices. -/
theorem dominatingCommonNeighbor_of_edge_codes
    (G : SimpleGraph V) (hc : G.Connected) {x y u : V}
    (hux : G.Adj u x) (huy : G.Adj u y)
    (hcodes : ∀ s, s ≠ x → s ≠ y →
      edgeDist G s (edgeOfAdj G hux) = edgeDist G s (edgeOfAdj G huy)) :
    HasDominatingCommonNeighbor G x y := by
  refine ⟨u, hux, huy, ?_⟩
  intro w hex
  by_cases hwx : w = x
  · exact hwx ▸ hux.symm
  by_cases hwy : w = y
  · exact hwy ▸ huy.symm
  by_cases hwu : w = u
  · rcases hex with ⟨_, hny⟩ | ⟨_, hnx⟩
    · exact False.elim (hny (hwu ▸ huy))
    · exact False.elim (hnx (hwu ▸ hux))
  have hdupos := hc.pos_dist_of_ne hwu
  have heq := hcodes w hwx hwy
  simp only [edgeDist_edgeOfAdj] at heq
  rcases hex with ⟨hadjx, hnadjy⟩ | ⟨hadjy, hnadjx⟩
  · have hdx : G.dist w x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadjx
    have hdypos := hc.pos_dist_of_ne hwy
    have hdyne : G.dist w y ≠ 1 := fun he => hnadjy (SimpleGraph.dist_eq_one_iff_adj.mp he)
    have hdu : G.dist w u = 1 := by omega
    exact SimpleGraph.dist_eq_one_iff_adj.mp hdu
  · have hdy : G.dist w y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadjy
    have hdxpos := hc.pos_dist_of_ne hwx
    have hdxne : G.dist w x ≠ 1 := fun he => hnadjx (SimpleGraph.dist_eq_one_iff_adj.mp he)
    have hdu : G.dist w u = 1 := by omega
    exact SimpleGraph.dist_eq_one_iff_adj.mp hdu

/-- The common-neighbour part already bounds every distance by two. -/
theorem dist_le_two_of_edgeMaximumNeighborhoodProperty
    (G : SimpleGraph V) (hc : G.Connected)
    (hG : HasEdgeMaximumNeighborhoodProperty G) (a b : V) : G.dist a b ≤ 2 := by
  by_cases hab : a = b
  · subst b
    simp
  obtain ⟨u, hua, hub, _⟩ := hG a b hab
  have ht := hc.dist_triangle (u := a) (v := u) (w := b)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hua.symm,
    SimpleGraph.dist_eq_one_iff_adj.mpr hub] at ht
  exact ht

/-- Under the diameter-two bound, a dominating common neighbour yields two
edges with the same code on the co-two set. -/
theorem equal_edge_codes_of_dominating_common_neighbor
    (G : SimpleGraph V) (hc : G.Connected)
    (hdiam : ∀ a b, G.dist a b ≤ 2) {x y u : V}
    (hux : G.Adj u x) (huy : G.Adj u y)
    (hdom : ∀ w, ((G.Adj w x ∧ ¬ G.Adj w y) ∨
      (G.Adj w y ∧ ¬ G.Adj w x)) → G.Adj w u)
    (s : V) (hsx : s ≠ x) (hsy : s ≠ y) :
    edgeDist G s (edgeOfAdj G hux) = edgeDist G s (edgeOfAdj G huy) := by
  simp only [edgeDist_edgeOfAdj]
  by_cases hsu : s = u
  · subst s
    simp
  have hdupos := hc.pos_dist_of_ne hsu
  have hdxpos := hc.pos_dist_of_ne hsx
  have hdypos := hc.pos_dist_of_ne hsy
  have hdxle := hdiam s x
  have hdyle := hdiam s y
  by_cases hsadjx : G.Adj s x <;> by_cases hsadjy : G.Adj s y
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hsadjx,
      SimpleGraph.dist_eq_one_iff_adj.mpr hsadjy]
  · have hdu := SimpleGraph.dist_eq_one_iff_adj.mpr (hdom s (Or.inl ⟨hsadjx, hsadjy⟩))
    omega
  · have hdu := SimpleGraph.dist_eq_one_iff_adj.mpr (hdom s (Or.inr ⟨hsadjy, hsadjx⟩))
    omega
  · have hdxne : G.dist s x ≠ 1 := fun he => hsadjx (SimpleGraph.dist_eq_one_iff_adj.mp he)
    have hdyne : G.dist s y ≠ 1 := fun he => hsadjy (SimpleGraph.dist_eq_one_iff_adj.mp he)
    have hdxeq : G.dist s x = 2 := by omega
    have hdyeq : G.dist s y = 2 := by omega
    rw [hdxeq, hdyeq]

section Finite

variable [Fintype V]

/-- The cardinality threshold is equivalent to failure of every set omitting
two vertices; upward closure supplies all larger omitted sets. -/
theorem edge_cardinality_threshold_iff_coTwo_failure (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) :
    (∀ S, (edgeSystem G).Resolving S → Fintype.card V - 1 ≤ S.card) ↔
      ∀ x y, x ≠ y → ¬ (edgeSystem G).Resolving ((Finset.univ.erase x).erase y) := by
  constructor
  · intro h x y hxy hres
    have hcard := h _ hres
    rw [coTwo_card x y hxy] at hcard
    omega
  · intro h S hres
    by_contra hsmall
    have hcomp : 1 < ((Finset.univ : Finset V) \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcomp
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
    have hsub : S ⊆ ((Finset.univ.erase x).erase y) := by
      intro s hs
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hsy => hyS (hsy ▸ hs), fun hsx => hxS (hsx ▸ hs)⟩
    exact h x y hxy (ResolverSystem.resolving_mono (edgeSystem G) hsub hres)

theorem dominatingCommonNeighbor_of_coTwo_not_resolving
    (G : SimpleGraph V) (hc : G.Connected) {x y : V} (hxy : x ≠ y)
    (hnot : ¬ (edgeSystem G).Resolving ((Finset.univ.erase x).erase y)) :
    HasDominatingCommonNeighbor G x y := by
  have hex : ∃ e f : G.edgeSet, e ≠ f ∧
      ∀ s ∈ ((Finset.univ.erase x).erase y), edgeDist G s e = edgeDist G s f := by
    by_contra hnone
    apply hnot
    intro e f hef
    by_contra hsep
    apply hnone
    refine ⟨e, f, hef, ?_⟩
    intro s hs
    by_contra hdist
    exact hsep ⟨s, hs, hdist⟩
  obtain ⟨e, f, hef, hcodes⟩ := hex
  obtain ⟨u, hu, hux, huy, horient⟩ := edge_pair_of_coTwo_codes G hc hxy hef hcodes
  apply dominatingCommonNeighbor_of_edge_codes G hc hux huy
  intro s hsx hsy
  have hs : s ∈ ((Finset.univ.erase x).erase y) := by simp [hsx, hsy]
  rcases horient with ⟨he, hf⟩ | ⟨hf, he⟩
  · simpa only [he, hf] using hcodes s hs
  · simpa only [he, hf] using (hcodes s hs).symm

theorem coTwo_not_resolving_of_neighborhood_property
    (G : SimpleGraph V) (hc : G.Connected)
    (hG : HasEdgeMaximumNeighborhoodProperty G) {x y : V} (hxy : x ≠ y) :
    ¬ (edgeSystem G).Resolving ((Finset.univ.erase x).erase y) := by
  obtain ⟨u, hux, huy, hdom⟩ := hG x y hxy
  have hef : edgeOfAdj G hux ≠ edgeOfAdj G huy := by
    intro heq
    have hval := congrArg Subtype.val heq
    have hpair : u = u ∧ x = y ∨ u = y ∧ x = u := Sym2.eq_iff.mp hval
    rcases hpair with ⟨_, h⟩ | ⟨_, h⟩
    · exact hxy h
    · exact hux.ne h.symm
  intro hres
  obtain ⟨s, hs, hsep⟩ := hres _ _ hef
  have hsx : s ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
  have hsy : s ≠ y := (Finset.mem_erase.mp hs).1
  exact hsep (equal_edge_codes_of_dominating_common_neighbor G hc
    (dist_le_two_of_edgeMaximumNeighborhoodProperty G hc hG) hux huy hdom s hsx hsy)

/-- Zubrilina's neighbourhood characterization, expressed by the complete
edge-resolving family rather than a separate minimum-dimension definition. -/
theorem edge_cardinality_threshold_iff_neighborhood_property
    (G : SimpleGraph V) (hc : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (∀ S, (edgeSystem G).Resolving S → Fintype.card V - 1 ≤ S.card) ↔
      HasEdgeMaximumNeighborhoodProperty G := by
  rw [edge_cardinality_threshold_iff_coTwo_failure G hn]
  constructor
  · intro h x y hxy
    exact dominatingCommonNeighbor_of_coTwo_not_resolving G hc hxy (h x y hxy)
  · intro h x y hxy
    exact coTwo_not_resolving_of_neighborhood_property G hc h hxy

/-- The edge-expectation maximum has exactly Zubrilina's neighbourhood
characterization, completing the cited description following Proposition 6.3. -/
theorem edge_pdim_eq_complete_iff_neighborhood_property
    (G : SimpleGraph V) (hc : G.Connected) (hn : 3 ≤ Fintype.card V) :
    pdimClosedForm V (edgeSystem G).Resolving =
      (Fintype.card V : Rat) * (harmonic (Fintype.card V) - 1) ↔
      HasEdgeMaximumNeighborhoodProperty G := by
  rw [edge_pdim_eq_complete_iff G hc,
    edge_cardinality_threshold_iff_neighborhood_property G hc hn]

end Finite

end ProbMetricDimProof.Graph
