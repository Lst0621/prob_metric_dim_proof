import ProbMetricDimProof.Cycle.StandardResolving
import ProbMetricDimProof.Cycle.MixedPDim
import ProbMetricDimProof.PDim.InfiniteSampling

/-!
# Probability-space cycle expectation formulas

Proposition 4.5 and Theorem 4.7 as integrals of unbounded hitting times on one
infinite i.i.d. sampling space, for Mathlib's `cycleGraph`.  The mixed formulas
here use the profile-counting proof; `Cycle.MarkovProof` gives the same integrals
by the span-state Markov proof.
-/

namespace ProbMetricDimProof.Cycle

open MeasureTheory SimpleGraph

attribute [local instance] Classical.propDecidable

section Odd

variable {k : Nat} [Nonempty (Fin (2 * k + 1))] [MeasurableSpace (Fin (2 * k + 1))]
  [MeasurableSingletonClass (Fin (2 * k + 1))]

theorem expected_cycleGraph_vertex_odd (hk : 1 ≤ k) :
    (∫ ω, (unboundedHittingTime (Graph.vertexSystem (cycleGraph (2 * k + 1))).Resolving ∅ ω).toReal
      ∂iidDrawMeasure (Fin (2 * k + 1))) =
      (((2 * ((2 * k + 1 : Nat) : Rat) - 1) / (((2 * k + 1 : Nat) : Rat) - 1) : Rat) : Real) := by
  rw [integral_hittingTime_eq_pdimClosedForm _ (ResolverSystem.resolving_upwardClosed _)
    (Graph.full_vertex_resolving _ ⟨cycleGraph_preconnected⟩), odd_vertex_pdimClosedForm hk]

theorem expected_cycleGraph_edge_odd (hk : 1 ≤ k) :
    (∫ ω, (unboundedHittingTime (Graph.edgeSystem (cycleGraph (2 * k + 1))).Resolving ∅ ω).toReal
      ∂iidDrawMeasure (Fin (2 * k + 1))) =
      (((2 * ((2 * k + 1 : Nat) : Rat) - 1) / (((2 * k + 1 : Nat) : Rat) - 1) : Rat) : Real) := by
  rw [integral_hittingTime_eq_pdimClosedForm _ (ResolverSystem.resolving_upwardClosed _)
    (Graph.full_edge_resolving _ ⟨cycleGraph_preconnected⟩), odd_edge_pdimClosedForm hk]

theorem expected_cycleGraph_mixed_odd (hk : 1 ≤ k) :
    (∫ ω, (unboundedHittingTime (Graph.MixedResolving (cycleGraph (2 * k + 1))) ∅ ω).toReal
      ∂iidDrawMeasure (Fin (2 * k + 1))) =
      ((5 + (1 : Rat) / (((k : Nat) : Rat) * (((k + 1 : Nat) : Rat))) : Rat) : Real) := by
  rw [integral_hittingTime_eq_pdimClosedForm (Graph.MixedResolving (cycleGraph (2 * k + 1)))
    (ResolverSystem.resolving_upwardClosed (Graph.mixedSystem _))
    (Graph.full_mixed_resolving _ ⟨cycleGraph_preconnected⟩)]
  change (Graph.mixedPDimClosedForm (cycleGraph (2 * k + 1)) : Real) = _
  rw [mixedPDimClosedForm_odd_cycle hk]

end Odd

section Even

variable {k : Nat} [Nonempty (Fin (2 * k))] [MeasurableSpace (Fin (2 * k))]
  [MeasurableSingletonClass (Fin (2 * k))]

theorem expected_cycleGraph_vertex_even (hk : 2 ≤ k) :
    (∫ ω, (unboundedHittingTime (Graph.vertexSystem (cycleGraph (2 * k))).Resolving ∅ ω).toReal
      ∂iidDrawMeasure (Fin (2 * k))) =
      (((2 * ((2 * k : Nat) : Rat) - 2) / (((2 * k : Nat) : Rat) - 2) : Rat) : Real) := by
  rw [integral_hittingTime_eq_pdimClosedForm _ (ResolverSystem.resolving_upwardClosed _)
    (Graph.full_vertex_resolving _ ⟨cycleGraph_preconnected⟩), even_vertex_pdimClosedForm hk]

theorem expected_cycleGraph_edge_even (hk : 2 ≤ k) :
    (∫ ω, (unboundedHittingTime (Graph.edgeSystem (cycleGraph (2 * k))).Resolving ∅ ω).toReal
      ∂iidDrawMeasure (Fin (2 * k))) =
      (((2 * ((2 * k : Nat) : Rat) - 2) / (((2 * k : Nat) : Rat) - 2) : Rat) : Real) := by
  rw [integral_hittingTime_eq_pdimClosedForm _ (ResolverSystem.resolving_upwardClosed _)
    (Graph.full_edge_resolving _ ⟨cycleGraph_preconnected⟩), even_edge_pdimClosedForm hk]

theorem expected_cycleGraph_mixed_even (hk : 2 ≤ k) :
    (∫ ω, (unboundedHittingTime (Graph.MixedResolving (cycleGraph (2 * k))) ∅ ω).toReal
      ∂iidDrawMeasure (Fin (2 * k))) =
      ((5 + (1 : Rat) / (((k - 1 : Nat) : Rat)) -
        (1 : Rat) / (((2 * k - 1 : Nat) : Rat)) -
        (4 : Rat) / (((k + 1 : Nat) : Rat)) : Rat) : Real) := by
  rw [integral_hittingTime_eq_pdimClosedForm (Graph.MixedResolving (cycleGraph (2 * k)))
    (ResolverSystem.resolving_upwardClosed (Graph.mixedSystem _))
    (Graph.full_mixed_resolving _ ⟨cycleGraph_preconnected⟩)]
  change (Graph.mixedPDimClosedForm (cycleGraph (2 * k)) : Real) = _
  rw [mixedPDimClosedForm_even_cycle hk]

end Even

end ProbMetricDimProof.Cycle
