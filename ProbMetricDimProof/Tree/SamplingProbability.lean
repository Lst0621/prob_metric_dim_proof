import ProbMetricDimProof.Tree.MixedResolving
import ProbMetricDimProof.PDim.SamplingProbability

/-!
# Probability-space capped expectations for mixed trees

This specializes the finite-sampling probability theorem to the graph-facing
mixed-tree formula, with no terminal-branch-model assumption.
-/

namespace ProbMetricDimProof.Tree.Graph

open MeasureTheory Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  [MeasurableSpace V] [MeasurableSingletonClass V]

attribute [local instance] Classical.propDecidable in
theorem tendsto_integral_truncatedTime_mixed_tree
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    Tendsto (fun t => ∫ draws,
      (truncatedTime (ProbMetricDimProof.Graph.MixedResolving G) t ∅ draws : Real)
        ∂(uniformDrawPMF V t).toMeasure)
      atTop (𝓝 (((Fintype.card V : Rat) * harmonic (treeLeavesFor G).card : Rat) : Real)) := by
  classical
  have hfull : ProbMetricDimProof.Graph.MixedResolving G Finset.univ :=
    (mixed_resolving_iff_contains_leaves G hT Finset.univ).mpr (Finset.subset_univ _)
  have h := tendsto_integral_truncatedTime_pdimClosedForm
    (ProbMetricDimProof.Graph.MixedResolving G)
    (ResolverSystem.resolving_upwardClosed (ProbMetricDimProof.Graph.mixedSystem G)) hfull
  change Tendsto _ _ (𝓝 (ProbMetricDimProof.Graph.mixedPDimClosedForm G : Real)) at h
  rwa [mixedPDimClosedForm_eq_card_mul_harmonic_leaves G hT] at h

end ProbMetricDimProof.Tree.Graph
