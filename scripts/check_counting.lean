import ProbMetricDimProof.Complexity.ObservationTable
import ProbMetricDimProof.Complexity.ProfileRecovery

/-! Counting identities and invertibility of the required-block profile matrix. -/

#print axioms ProbMetricDimProof.sum_mask_subsetWitnessCount
#print axioms ProbMetricDimProof.Counting.factorial_mul_pdimClosedForm_observationSystem
#print axioms ProbMetricDimProof.Counting.factorial_mul_graph_pdim_of_table
#print axioms ProbMetricDimProof.requiredMatrixAt_det_ne_zero
#print axioms ProbMetricDimProof.strideRequiredMatrix_injective

open ProbMetricDimProof.Counting

example : tableCount [] = 0 := by decide
example : tableCount [[0]] = 0 := by decide
example : tableCount [[0, 1, 2], [1, 0, 1], [2, 1, 0]] = 3 := by decide
example : tableCount [[0, 1, 1], [1, 0, 1], [1, 1, 0]] = 5 := by decide
