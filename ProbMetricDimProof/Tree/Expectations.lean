import ProbMetricDimProof.Tree.CanonicalModel
import ProbMetricDimProof.Tree.MixedResolving
import ProbMetricDimProof.PDim.InfiniteSampling

/-!
# Probability-space tree expectation formulas

These statements concern integrals of unbounded hitting times on one infinite
i.i.d. sampling space, rather than only the rational recurrence values.
-/

namespace ProbMetricDimProof.Tree.Graph

open MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  [MeasurableSpace V] [MeasurableSingletonClass V]

attribute [local instance] Classical.propDecidable

theorem expected_standard_tree
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (hmajor : ∃ m, IsMajor G m) :
    (∫ ω, (unboundedHittingTime (Resolving G) ∅ ω).toReal ∂iidDrawMeasure V) =
      (((Fintype.card V : Rat) * harmonic (Fintype.card V) -
        couponPolynomialFunctional (Fintype.card V) (canonicalTreePolynomial G) : Rat) : Real) := by
  rw [integral_hittingTime_eq_pdimClosedForm (Resolving G) (resolving_upwardClosed G)
    (ProbMetricDimProof.Graph.full_vertex_resolving G hT.connected)]
  exact congrArg (fun q : Rat => (q : Real)) (pdimClosedForm_eq_canonicalTreePolynomial G hT hmajor)

theorem expected_edge_tree
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (hmajor : ∃ m, IsMajor G m) :
    (∫ ω, (unboundedHittingTime (EdgeResolving G) ∅ ω).toReal ∂iidDrawMeasure V) =
      (((Fintype.card V : Rat) * harmonic (Fintype.card V) -
        couponPolynomialFunctional (Fintype.card V) (canonicalTreePolynomial G) : Rat) : Real) := by
  rw [integral_hittingTime_eq_pdimClosedForm (EdgeResolving G)
    (ResolverSystem.resolving_upwardClosed (ProbMetricDimProof.Graph.edgeSystem G))
    (ProbMetricDimProof.Graph.full_edge_resolving G hT.connected)]
  exact congrArg (fun q : Rat => (q : Real)) (edge_pdimClosedForm_eq_canonicalTreePolynomial G hT hmajor)

theorem expected_mixed_tree [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    (∫ ω, (unboundedHittingTime (ProbMetricDimProof.Graph.MixedResolving G) ∅ ω).toReal
      ∂iidDrawMeasure V) = (((Fintype.card V : Rat) * harmonic (treeLeavesFor G).card : Rat) : Real) := by
  rw [integral_hittingTime_eq_pdimClosedForm (ProbMetricDimProof.Graph.MixedResolving G)
    (ResolverSystem.resolving_upwardClosed (ProbMetricDimProof.Graph.mixedSystem G))
    (ProbMetricDimProof.Graph.full_mixed_resolving G hT.connected)]
  exact congrArg (fun q : Rat => (q : Real)) (mixedPDimClosedForm_eq_card_mul_harmonic_leaves G hT)

end ProbMetricDimProof.Tree.Graph
