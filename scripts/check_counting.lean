import ProbMetricDimProof.Complexity.ObservationTable
import ProbMetricDimProof.Complexity.ReductionBounds
import ProbMetricDimProof.Complexity.ProfileRecovery

/-! Counting identities, query sizes, and the explicit profile decoder. -/

#print axioms ProbMetricDimProof.sum_mask_subsetWitnessCount
#print axioms ProbMetricDimProof.Counting.factorial_mul_pdimClosedForm_observationSystem
#print axioms ProbMetricDimProof.Counting.factorial_mul_graph_pdim_of_table
#print axioms ProbMetricDimProof.Hardness.landmarkBase_code_capacity
#print axioms ProbMetricDimProof.Hardness.card_queryIndex_le
#print axioms ProbMetricDimProof.Hardness.card_queryGraph_le
#print axioms ProbMetricDimProof.recoverRequiredProfile_eq

open ProbMetricDimProof.Counting

example : tableCount [] = 0 := by decide
example : tableCount [[0]] = 0 := by decide
example : tableCount [[0, 1, 2], [1, 0, 1], [2, 1, 0]] = 3 := by decide
example : tableCount [[0, 1, 1], [1, 0, 1], [1, 1, 0]] = 5 := by decide
