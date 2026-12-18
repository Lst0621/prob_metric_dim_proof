import ProbMetricDimProof.Complexity.BDMCount
import ProbMetricDimProof.AxiomAudit

/-!
Audit the resolving-set count of the Bergougnoux–Defrain–Mc Inerney graph.
Run with `lake env lean scripts/check_bdm_count.lean`.
-/

#print axioms ProbMetricDimProof.BDM.Data.card_resolving

#assert_standard_axioms ProbMetricDimProof.BDM.Data.resolving_iff
#assert_standard_axioms ProbMetricDimProof.BDM.Data.card_resolving
#assert_standard_axioms ProbMetricDimProof.BDM.Data.card_filter_resolving
#assert_standard_axioms ProbMetricDimProof.BDM.Data.transversalCount_eq
#assert_standard_axioms ProbMetricDimProof.BDM.transversalCount_padEdges
#assert_standard_axioms ProbMetricDimProof.BDM.transversalCount_edgeList
#assert_standard_axioms ProbMetricDimProof.BDM.unaryData_valid
#assert_standard_axioms ProbMetricDimProof.BDM.card_resolving_unary
