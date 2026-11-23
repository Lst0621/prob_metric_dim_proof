import ProbMetricDimProof.Complexity.ObservationTable
import ProbMetricDimProof.Complexity.ProfileRecovery
import ProbMetricDimProof.AxiomAudit

/-! Counting identities and invertibility of the required-block profile matrix. -/

#assert_standard_axioms ProbMetricDimProof.sum_mask_subsetWitnessCount
#assert_standard_axioms ProbMetricDimProof.Counting.factorial_mul_pdimClosedForm_observationSystem
#assert_standard_axioms ProbMetricDimProof.Counting.factorial_mul_graph_pdim_of_table
#assert_standard_axioms ProbMetricDimProof.requiredMatrixAt_det_ne_zero
#assert_standard_axioms ProbMetricDimProof.strideRequiredMatrix_injective

open ProbMetricDimProof.Counting

example : tableCount [] = 0 := by decide
example : tableCount [[0]] = 0 := by decide
example : tableCount [[0, 1, 2], [1, 0, 1], [2, 1, 0]] = 3 := by decide
example : tableCount [[0, 1, 1], [1, 0, 1], [1, 1, 0]] = 5 := by decide
