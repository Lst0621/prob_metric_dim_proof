import ProbMetricDimProof.Tree.GraphResolving
import ProbMetricDimProof.PDim.PolynomialFormula

/-!
# The standard tree recurrence value from terminal-branch data

This is the coefficient-functional part of Theorem 4.13 for a graph equipped
with a terminal-branch model. `Tree.CanonicalModel` constructs the model from
`IsTree` and the non-path hypothesis and derives the graph-facing formula.
-/

namespace ProbMetricDimProof.Tree.Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable in
theorem TerminalBranchModel.pdimClosedForm_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] (model : TerminalBranchModel G) :
    pdimClosedForm V (Resolving G) =
      (Fintype.card V : Rat) * harmonic (Fintype.card V) -
        couponPolynomialFunctional (Fintype.card V)
          (standardResolvingPolynomial model.Branch model.freeCount model.branchSize) := by
  rw [pdimClosedForm_eq_harmonic_sub_functional]
  change _ - couponPolynomialFunctional _ (resolvingPolynomial G) = _
  rw [model.resolvingPolynomial_eq G]

end ProbMetricDimProof.Tree.Graph
