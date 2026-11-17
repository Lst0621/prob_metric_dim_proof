import ProbMetricDimProof.Complexity.GraphMembership

/-! Audit the actual machine-based membership theorem and its polynomial-time ingredients. -/

#print axioms ProbMetricDimProof.Counting.polyTime_nonresolving
#print axioms ProbMetricDimProof.Counting.polyTime_subsetWeight
#print axioms ProbMetricDimProof.Counting.tableCount_mem_SharpP
#print axioms ProbMetricDimProof.Counting.scaledTablePdim_mem_SharpP
#print axioms ProbMetricDimProof.Counting.factorial_mul_graph_pdim_of_table
#print axioms ProbMetricDimProof.Graph.VertexDistanceCertificate.edist_eq
#print axioms ProbMetricDimProof.Graph.vertexDistanceCertificate_dist
#print axioms ProbMetricDimProof.Counting.verifyDistanceWord_unique
#print axioms ProbMetricDimProof.Counting.decode_encode_graphDistanceTable
#print axioms ProbMetricDimProof.Counting.factorial_mul_pdimClosedForm_adjacency
#print axioms ProbMetricDimProof.Counting.graphWitnessCount_eq_scaledAdjacencyPdim
#print axioms ProbMetricDimProof.Counting.scaledAdjacencyPdim_mem_SharpP

open ProbMetricDimProof.Counting

example : verifyDistances [[false, true], [true, false]] [[0, 1], [1, 0]] = true := by decide
example : verifyDistances [[false, true], [true, false]] [[0, 1], [2, 0]] = false := by decide
example : verifyDistanceWord [[false, true], [true, false]]
    [false, false, false, true, true, false, false, false] = false := by decide
example : verifyDistanceWord [[false, true, false], [true, false, true], [false, true, false]]
    (encodeDistanceTable 3 [[0, 1, 2], [1, 0, 1], [2, 1, 0]]) = true := by decide
example : graphWitnessCount [] = 0 := by decide
example : graphWitnessCount [[false]] = 0 := by decide
set_option maxRecDepth 4096 in
example : graphWitnessCount [[false, true], [true, false]] = 1 := by decide
set_option maxRecDepth 4096 in
example : graphWitnessCount [[false, false], [false, false]] = 0 := by decide
