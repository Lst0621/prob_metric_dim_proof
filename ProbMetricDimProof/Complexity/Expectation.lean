import ProbMetricDimProof.Complexity.InfinityMembership
import ProbMetricDimProof.PDim.InfiniteSampling

/-!
# The counting functions are factorial multiples of expected sampling times

Each counting function equals `(n - 1)!` times the expectation of the actual first time at which
i.i.d. uniform vertex draws resolve the graph (`integral_hittingTime_eq_pdimClosedForm`). The
sampling measure needs at least one vertex, so every statement assumes `Nonempty (Fin A.length)`.
The functions that return zero on disconnected inputs also assume connectivity, which implies
it. The infinity-aware functions need no further hypothesis: they hold on every input with at
least one vertex, with genuine extended distances.
-/

namespace ProbMetricDimProof.Counting

open MeasureTheory ProbMetricDimProof.Graph

variable (A : List (List Bool)) [Nonempty (Fin A.length)]

open Classical in
theorem scaledAdjacencyPdim_eq_integral (hc : (adjacencyGraph A).Connected) :
    (scaledAdjacencyPdim A : ℝ) = ((A.length - 1).factorial : ℝ) *
      ∫ ω, (unboundedHittingTime (vertexSystem (adjacencyGraph A)).Resolving ∅ ω).toReal
        ∂iidDrawMeasure (Fin A.length) := by
  rw [integral_hittingTime_eq_pdimClosedForm _ (ResolverSystem.resolving_upwardClosed _)
    (full_vertex_resolving _ hc)]
  exact_mod_cast (factorial_mul_pdimClosedForm_adjacency A hc).symm

open Classical in
theorem scaledAdjacencyEdgeMixedPdim_eq_integral (notion : EdgeMixedNotion)
    (hc : (adjacencyGraph A).Connected) :
    (scaledAdjacencyEdgeMixedPdim notion A : ℝ) = ((A.length - 1).factorial : ℝ) *
      ∫ ω, (unboundedHittingTime (edgeMixedSystem notion A).Resolving ∅ ω).toReal
        ∂iidDrawMeasure (Fin A.length) := by
  have hfull : (edgeMixedSystem notion A).Resolving Finset.univ := by
    cases notion
    · exact full_edge_resolving _ hc
    · exact full_mixed_resolving _ hc
  rw [integral_hittingTime_eq_pdimClosedForm _ (ResolverSystem.resolving_upwardClosed _) hfull]
  exact_mod_cast (factorial_mul_edgeMixed_pdimClosedForm_adjacency notion A hc).symm

section Infinity

attribute [local instance] Classical.propDecidable

theorem scaledInfinityAdjacencyPdim_eq_integral (notion : PdimNotion) :
    (scaledInfinityAdjacencyPdim notion A : ℝ) = ((A.length - 1).factorial : ℝ) *
      ∫ ω, (unboundedHittingTime (extendedSystem notion A).Resolving ∅ ω).toReal
        ∂iidDrawMeasure (Fin A.length) := by
  have hfull : (extendedSystem notion A).Resolving Finset.univ := by
    cases notion
    · exact full_extendedVertex_resolving _
    · exact full_extendedEdge_resolving _
    · exact full_extendedMixed_resolving _
  rw [integral_hittingTime_eq_pdimClosedForm _
    (ExtendedResolverSystem.resolving_upwardClosed _) hfull]
  exact_mod_cast (factorial_mul_extended_pdimClosedForm_adjacency notion A).symm

end Infinity

end ProbMetricDimProof.Counting
