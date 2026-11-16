import ProbMetricDimProof.Graph.CoSingleton
import ProbMetricDimProof.PDim.RequiredCoupons
import ProbMetricDimProof.PDim.ProfileComparison
import ProbMetricDimProof.PDim.InfiniteSampling

/-!
# Leaves are compulsory mixed landmarks

Every leaf of an arbitrary finite connected graph lies in every mixed
resolving set. Thus the mixed resolution time is at least the coupon time
for collecting all leaves. This proves the general leaf statement cited in
the manuscript, without assuming that the graph is a tree.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph MeasureTheory

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The degree-one vertices of a finite graph. -/
noncomputable def leafVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v => G.degree v = 1

omit [DecidableEq V] in
@[simp] theorem mem_leafVertices (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ leafVertices G ↔ G.degree v = 1 := by
  simp [leafVertices]

omit [DecidableEq V] in
/-- The unique neighbour of a leaf is a maximal neighbour of that leaf. -/
theorem leaf_has_maximalNeighbor (G : SimpleGraph V) [DecidableRel G.Adj]
    {l : V} (hl : G.degree l = 1) : ∃ v, IsMaximalNeighbor G l v := by
  obtain ⟨v, hlv, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
  exact ⟨v, hlv, fun u hlu => Or.inl (huniq u hlu)⟩

/-- Every leaf is contained in every mixed resolving set of a connected graph. -/
theorem leaf_mem_of_mixedResolving (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) {S : Finset V} (hS : MixedResolving G S)
    {l : V} (hl : G.degree l = 1) : l ∈ S := by
  by_contra hlnot
  have hsub : S ⊆ (Finset.univ : Finset V).erase l := by
    intro s hs
    exact Finset.mem_erase.mpr ⟨fun hsl => hlnot (hsl ▸ hs), Finset.mem_univ s⟩
  have hbig := ResolverSystem.resolving_mono (mixedSystem G) hsub hS
  exact (coSingleton_mixed_resolving_iff G hc l).mp hbig (leaf_has_maximalNeighbor G hl)

theorem leaves_subset_of_mixedResolving (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) {S : Finset V} (hS : MixedResolving G S) :
    leafVertices G ⊆ S := by
  intro l hl
  exact leaf_mem_of_mixedResolving G hc hS ((mem_leafVertices G l).mp hl)

/-- The coupon-collector lower bound for all leaves, on the closed-form side. -/
theorem mixedPDimClosedForm_ge_requiredLeaves (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) :
    (Fintype.card V : Rat) * harmonic (leafVertices G).card ≤ mixedPDimClosedForm G := by
  classical
  rw [← pdimClosedForm_contains_required (leafVertices G)]
  exact pdimClosedForm_antitone (fun S hS => leaves_subset_of_mixedResolving G hc hS)

/-- Even a single leaf forces an expected waiting time of at least `n`. -/
theorem mixedPDimClosedForm_ge_card_of_leaf (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) {l : V} (hl : G.degree l = 1) :
    (Fintype.card V : Rat) ≤ mixedPDimClosedForm G := by
  classical
  have hcomp : pdimClosedForm V (fun S => ({l} : Finset V) ⊆ S) ≤ mixedPDimClosedForm G :=
    pdimClosedForm_antitone (fun S hS => Finset.singleton_subset_iff.mpr
      (leaf_mem_of_mixedResolving G hc hS hl))
  rw [pdimClosedForm_contains_required] at hcomp
  simpa [harmonic_succ, harmonic_zero] using hcomp

variable [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The leaf lower bound for the actual first mixed-resolution time under
infinite independent uniform vertex sampling. -/
theorem integral_mixedHittingTime_ge_requiredLeaves (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) :
    (Fintype.card V : Real) * (harmonic (leafVertices G).card : Real) ≤
      ∫ ω, (unboundedHittingTime (MixedResolving G) ∅ ω).toReal ∂iidDrawMeasure V := by
  classical
  rw [integral_hittingTime_eq_pdimClosedForm (MixedResolving G)
    (ResolverSystem.resolving_upwardClosed (mixedSystem G)) (full_mixed_resolving G hc)]
  exact_mod_cast mixedPDimClosedForm_ge_requiredLeaves G hc

theorem integral_mixedHittingTime_ge_card_of_leaf (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) {l : V} (hl : G.degree l = 1) :
    (Fintype.card V : Real) ≤
      ∫ ω, (unboundedHittingTime (MixedResolving G) ∅ ω).toReal ∂iidDrawMeasure V := by
  classical
  rw [integral_hittingTime_eq_pdimClosedForm (MixedResolving G)
    (ResolverSystem.resolving_upwardClosed (mixedSystem G)) (full_mixed_resolving G hc)]
  exact_mod_cast mixedPDimClosedForm_ge_card_of_leaf G hc hl

end ProbMetricDimProof.Graph
