import ProbMetricDimProof.Graph.UniversalVertices
import ProbMetricDimProof.Graph.EdgeMaximum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Complete graphs with one edge removed

For order at least four, removing one edge leaves two universal vertices.
The mixed maximum follows from Proposition 6.4's universal-vertex consequence;
the edge maximum follows from the neighbourhood characterization after
Proposition 6.3. Both statements use the actual deleted-edge graph.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph MeasureTheory

attribute [local instance] Classical.propDecidable

variable {V : Type*} [DecidableEq V]

theorem dominatingCommonNeighbor_of_universal_vertex (G : SimpleGraph V)
    {u x y : V} (hu : IsUniversalVertex G u) (hux : u ≠ x) (huy : u ≠ y) :
    HasDominatingCommonNeighbor G x y := by
  refine ⟨u, hu x hux.symm, hu y huy.symm, ?_⟩
  intro w hex
  by_cases hwu : w = u
  · subst w
    rcases hex with ⟨_, hny⟩ | ⟨_, hnx⟩
    · exact False.elim (hny (hu y huy.symm))
    · exact False.elim (hnx (hu x hux.symm))
  · exact (hu w hwu).symm

variable [Fintype V]

theorem dominatingCommonNeighbor_of_universal_endpoints (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) {x y : V}
    (hx : IsUniversalVertex G x) (hy : IsUniversalVertex G y) :
    HasDominatingCommonNeighbor G x y := by
  have hpair : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
  have hcard : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hwout : w ≠ x ∧ w ≠ y := by simpa using hw
  have hwx := hwout.1
  have hwy := hwout.2
  refine ⟨w, (hx w hwx).symm, (hy w hwy).symm, ?_⟩
  intro s hex
  by_cases hsx : s = x
  · subst s
    exact hx w hwx
  by_cases hsy : s = y
  · subst s
    exact hy w hwy
  have hsadjx : G.Adj s x := (hx s hsx).symm
  have hsadjy : G.Adj s y := (hy s hsy).symm
  rcases hex with ⟨_, hny⟩ | ⟨_, hnx⟩
  · exact False.elim (hny hsadjy)
  · exact False.elim (hnx hsadjx)

/-- Two universal vertices also suffice for the edge-maximum neighbourhood
condition when there are at least three vertices. -/
theorem edgeMaximumNeighborhoodProperty_of_two_universal
    (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) {u v : V} (huv : u ≠ v)
    (hu : IsUniversalVertex G u) (hv : IsUniversalVertex G v) :
    HasEdgeMaximumNeighborhoodProperty G := by
  intro x y _
  by_cases huout : u ≠ x ∧ u ≠ y
  · exact dominatingCommonNeighbor_of_universal_vertex G hu huout.1 huout.2
  by_cases hvout : v ≠ x ∧ v ≠ y
  · exact dominatingCommonNeighbor_of_universal_vertex G hv hvout.1 hvout.2
  have huin : u = x ∨ u = y := by tauto
  have hvin : v = x ∨ v = y := by tauto
  rcases huin with hux | huy <;> rcases hvin with hvx | hvy
  · exact False.elim (huv (hux.trans hvx.symm))
  · exact dominatingCommonNeighbor_of_universal_endpoints G hn (hux ▸ hu) (hvy ▸ hv)
  · exact dominatingCommonNeighbor_of_universal_endpoints G hn (hvx ▸ hv) (huy ▸ hu)
  · exact False.elim (huv (huy.trans hvy.symm))

theorem edge_pdim_eq_complete_of_two_universal
    (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) {u v : V} (huv : u ≠ v)
    (hu : IsUniversalVertex G u) (hv : IsUniversalVertex G v) :
    pdimClosedForm V (edgeSystem G).Resolving =
      (Fintype.card V : Rat) * (harmonic (Fintype.card V) - 1) := by
  apply (edge_pdim_eq_complete_iff_neighborhood_property G
    (connected_of_universal_vertex G hu) hn).mpr
  exact edgeMaximumNeighborhoodProperty_of_two_universal G hn huv hu hv

/-- The complete graph on `V` with the unordered edge `{x,y}` deleted. -/
def completeMinusEdge (x y : V) : SimpleGraph V :=
  (⊤ : SimpleGraph V).deleteEdges {s(x, y)}

omit [DecidableEq V] [Fintype V] in
@[simp] theorem completeMinusEdge_adj (x y a b : V) :
    (completeMinusEdge x y).Adj a b ↔
      a ≠ b ∧ ¬ (a = x ∧ b = y ∨ a = y ∧ b = x) := by
  simp [completeMinusEdge, SimpleGraph.deleteEdges_adj]

omit [DecidableEq V] [Fintype V] in
theorem completeMinusEdge_ne_top (x y : V) (hxy : x ≠ y) :
    completeMinusEdge x y ≠ (⊤ : SimpleGraph V) := by
  intro heq
  have hadj : (completeMinusEdge x y).Adj x y := by
    rw [heq]
    exact hxy
  exact ((completeMinusEdge_adj x y x y).mp hadj).2 (Or.inl ⟨rfl, rfl⟩)

omit [DecidableEq V] [Fintype V] in
theorem universal_completeMinusEdge (x y : V) {u : V} (hux : u ≠ x) (huy : u ≠ y) :
    IsUniversalVertex (completeMinusEdge x y) u := by
  intro w hwu
  apply (completeMinusEdge_adj x y u w).mpr
  exact ⟨hwu.symm, by tauto⟩

theorem exists_two_universal_completeMinusEdge (x y : V)
    (hn : 4 ≤ Fintype.card V) :
    ∃ u v : V, u ≠ v ∧ IsUniversalVertex (completeMinusEdge x y) u ∧
      IsUniversalVertex (completeMinusEdge x y) v := by
  have hpair : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
  have hcard : 1 < ((Finset.univ : Finset V) \ {x, y}).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
  have huout : u ≠ x ∧ u ≠ y := by simpa using (Finset.mem_sdiff.mp hu).2
  have hvout : v ≠ x ∧ v ≠ y := by simpa using (Finset.mem_sdiff.mp hv).2
  exact ⟨u, v, huv, universal_completeMinusEdge x y huout.1 huout.2,
    universal_completeMinusEdge x y hvout.1 hvout.2⟩

theorem connected_completeMinusEdge (x y : V) (hn : 4 ≤ Fintype.card V) :
    (completeMinusEdge x y).Connected := by
  obtain ⟨_, _, _, hu, _⟩ := exists_two_universal_completeMinusEdge x y hn
  exact connected_of_universal_vertex _ hu

/-- The mixed part of the complete-minus-an-edge example in Proposition 6.4. -/
theorem mixedPDimClosedForm_completeMinusEdge (x y : V) (hn : 4 ≤ Fintype.card V) :
    mixedPDimClosedForm (completeMinusEdge x y) =
      (Fintype.card V : Rat) * harmonic (Fintype.card V) := by
  obtain ⟨_, _, huv, hu, hv⟩ := exists_two_universal_completeMinusEdge x y hn
  exact mixedPDimClosedForm_eq_couponCollector_of_two_universal _ huv hu hv

/-- The edge-maximum example following Proposition 6.3. -/
theorem edge_pdim_completeMinusEdge (x y : V) (hn : 4 ≤ Fintype.card V) :
    pdimClosedForm V (edgeSystem (completeMinusEdge x y)).Resolving =
      (Fintype.card V : Rat) * (harmonic (Fintype.card V) - 1) := by
  obtain ⟨_, _, huv, hu, hv⟩ := exists_two_universal_completeMinusEdge x y hn
  exact edge_pdim_eq_complete_of_two_universal _ (by omega) huv hu hv

theorem mixed_resolving_completeMinusEdge_iff_full (x y : V)
    (hn : 4 ≤ Fintype.card V) (S : Finset V) :
    MixedResolving (completeMinusEdge x y) S ↔ S = Finset.univ := by
  obtain ⟨_, _, huv, hu, hv⟩ := exists_two_universal_completeMinusEdge x y hn
  exact mixed_resolving_iff_full_of_two_universal _ huv hu hv S

theorem edge_resolving_completeMinusEdge_iff_card (x y : V)
    (hn : 4 ≤ Fintype.card V) (S : Finset V) :
    (edgeSystem (completeMinusEdge x y)).Resolving S ↔
      Fintype.card V - 1 ≤ S.card := by
  have hc := connected_completeMinusEdge x y hn
  constructor
  · intro hres
    exact (edge_pdim_eq_complete_iff _ hc).mp (edge_pdim_completeMinusEdge x y hn) S hres
  · exact edge_resolving_of_card_pred_le _ hc S

variable [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]

theorem integral_mixedHittingTime_completeMinusEdge (x y : V)
    (hn : 4 ≤ Fintype.card V) :
    (∫ ω, (unboundedHittingTime (MixedResolving (completeMinusEdge x y)) ∅ ω).toReal
      ∂iidDrawMeasure V) = (Fintype.card V : Real) * (harmonic (Fintype.card V) : Real) := by
  obtain ⟨_, _, huv, hu, hv⟩ := exists_two_universal_completeMinusEdge x y hn
  exact integral_mixedHittingTime_of_two_universal _ huv hu hv

theorem integral_edgeHittingTime_completeMinusEdge (x y : V)
    (hn : 4 ≤ Fintype.card V) :
    (∫ ω, (unboundedHittingTime (edgeSystem (completeMinusEdge x y)).Resolving ∅ ω).toReal
      ∂iidDrawMeasure V) =
      (Fintype.card V : Real) * ((harmonic (Fintype.card V) : Real) - 1) := by
  rw [integral_hittingTime_eq_pdimClosedForm _
    (ResolverSystem.resolving_upwardClosed _) (full_edge_resolving _ (connected_completeMinusEdge x y hn))]
  exact_mod_cast edge_pdim_completeMinusEdge x y hn

end ProbMetricDimProof.Graph
