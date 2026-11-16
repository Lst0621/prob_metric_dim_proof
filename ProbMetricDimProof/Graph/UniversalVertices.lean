import ProbMetricDimProof.Graph.CoSingleton
import ProbMetricDimProof.PDim.InfiniteSampling

/-!
# Two universal vertices force the mixed maximum

This proves the final clause of Proposition 6.4. Every vertex has a universal
neighbour, hence a maximal neighbour, so the mixed process must collect the
entire vertex set.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph MeasureTheory

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-- A universal vertex is adjacent to every other vertex. -/
def IsUniversalVertex (G : SimpleGraph V) (u : V) : Prop :=
  ∀ v, v ≠ u → G.Adj u v

theorem connected_of_universal_vertex (G : SimpleGraph V) {u : V}
    (hu : IsUniversalVertex G u) : G.Connected := by
  apply (G.connected_iff_exists_forall_reachable).mpr
  refine ⟨u, fun v => ?_⟩
  by_cases hv : v = u
  · subst v
    exact SimpleGraph.Reachable.rfl
  · exact (hu v hv).reachable

variable [DecidableEq V]

/-- A universal neighbour is maximal in the sense of Lemma 2.3. -/
theorem maximalNeighbor_of_universal_vertex (G : SimpleGraph V) {u w : V}
    (hu : IsUniversalVertex G u) (hwu : w ≠ u) : IsMaximalNeighbor G w u := by
  refine ⟨(hu w hwu).symm, fun z _ => ?_⟩
  by_cases hzu : z = u
  · exact Or.inl hzu
  · exact Or.inr (hu z hzu).symm

theorem every_vertex_has_maximalNeighbor_of_two_universal
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hu : IsUniversalVertex G u) (hv : IsUniversalVertex G v) :
    ∀ w, ∃ z, IsMaximalNeighbor G w z := by
  intro w
  by_cases hwu : w = u
  · subst w
    exact ⟨v, maximalNeighbor_of_universal_vertex G hv huv⟩
  · exact ⟨u, maximalNeighbor_of_universal_vertex G hu hwu⟩

variable [Fintype V]

/-- For a graph with two universal vertices, mixed resolution requires all
vertices, not merely a minimum-cardinality resolving set. -/
theorem mixed_resolving_iff_full_of_two_universal
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hu : IsUniversalVertex G u) (hv : IsUniversalVertex G v) (S : Finset V) :
    MixedResolving G S ↔ S = Finset.univ := by
  have hc := connected_of_universal_vertex G hu
  constructor
  · intro hS
    apply Finset.eq_univ_iff_forall.mpr
    intro w
    by_contra hw
    have hsub : S ⊆ (Finset.univ : Finset V).erase w := by
      intro s hs
      exact Finset.mem_erase.mpr ⟨fun hsw => hw (hsw ▸ hs), Finset.mem_univ s⟩
    have hbig := ResolverSystem.resolving_mono (mixedSystem G) hsub hS
    exact (coSingleton_mixed_resolving_iff G hc w).mp hbig
      (every_vertex_has_maximalNeighbor_of_two_universal G huv hu hv w)
  · rintro rfl
    exact full_mixed_resolving G hc

/-- The universal-vertex consequence stated in Proposition 6.4. -/
theorem mixedPDimClosedForm_eq_couponCollector_of_two_universal
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hu : IsUniversalVertex G u) (hv : IsUniversalVertex G v) :
    mixedPDimClosedForm G = (Fintype.card V : Rat) * harmonic (Fintype.card V) := by
  exact (mixedPDimClosedForm_eq_couponCollector_iff G (connected_of_universal_vertex G hu)).mpr
    (every_vertex_has_maximalNeighbor_of_two_universal G huv hu hv)

variable [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The same result for the actual first mixed-resolution time on the
infinite independent uniform sampling space. -/
theorem integral_mixedHittingTime_of_two_universal
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hu : IsUniversalVertex G u) (hv : IsUniversalVertex G v) :
    (∫ ω, (unboundedHittingTime (MixedResolving G) ∅ ω).toReal ∂iidDrawMeasure V) =
      (Fintype.card V : Real) * (harmonic (Fintype.card V) : Real) := by
  rw [integral_hittingTime_eq_pdimClosedForm (MixedResolving G)
    (ResolverSystem.resolving_upwardClosed (mixedSystem G))
    (full_mixed_resolving G (connected_of_universal_vertex G hu))]
  exact_mod_cast mixedPDimClosedForm_eq_couponCollector_of_two_universal G huv hu hv

end ProbMetricDimProof.Graph
