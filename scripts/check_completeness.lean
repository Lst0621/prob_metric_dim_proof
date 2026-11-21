import ProbMetricDimProof.Complexity.Completeness
import ProbMetricDimProof.Complexity.Expectation

open ProbMetricDimProof ProbMetricDimProof.Counting ProbMetricDimProof.Hardness
open Turing.MultiTapeTM Cslib Cslib.Complexity

#print axioms batchReduction_polyTimeOracleProgram
#print axioms connected_polyTimeOracleProgram_of
#print axioms permanentQueries_connected
#print axioms permanent_connected_polyTimeOracleProgram
#print axioms sizedPartialMatchingCount_eq_permanent
#print axioms matrixCellEquiv
#print axioms conflictCover_iff
#print axioms permanent_eq_conflictProfile
#print axioms permanent_eq_zero_of_lt
#print axioms permanentReduction_correct
#print axioms polyTime_permanentCoverInput
#print axioms polyTime_permanentQueries
#print axioms polyTime_permanentDecode
#print axioms zeroOnePermanent_sharpPMetricComplete
#print axioms sharpPHard_of_permanentOracleProgram
#print axioms scaledAdjacencyPdim_sharpPHard
#print axioms scaledAdjacencyPdim_sharpPHard_connected
#print axioms scaledAdjacencyPdim_sharpPComplete
#print axioms scaledAdjacencyPdim_eq_integral
#print axioms scaledAdjacencyEdgeMixedPdim_eq_integral
#print axioms scaledInfinityAdjacencyPdim_eq_integral

-- The oracle decoder reads little-endian blocks and retains the actual batch shape.
example : decodeBatch encBool (Polynomial.C 2) false [[true, false]]
    [true, true, false, false, true, false] = [[3, 2]] := by
  simp only [decodeBatch, batchWidth, Polynomial.eval_C]
  decide +kernel
example : decodeBatch encBool (Polynomial.C 2) false [] [true, false] = [] := by decide +kernel
example : OracleComp.interpret (m := Id)
    (fun q : Unit × List Bool => [q.2.length % 2 == 1])
    (readBitsProgram (fun (_ : Unit) i => List.replicate (i + 1) true) (fun _ => 4) ()) =
      [true, false, true, false] := by rfl

-- Empty, zero, ragged, and diagonal Boolean tables follow the library's total semantics.
example : trueCells [] = [] := by decide +kernel
example : trueCells [[false, true]] = [] := by decide +kernel
example : trueCells [[true, true]] = [0] := by decide +kernel

-- Conflicts are distinct cells sharing a row or a column; one query row is generated.
example : (permanentCoverInput [[true, true], [true, true]]).v = 4 ∧
    (permanentCoverInput [[true, true], [true, true]]).e = 4 := by decide +kernel
example : (permanentCoverInput [[true, false], [false, true]]).e = 0 := by decide +kernel
example : (permanentQueries [[true, true], [true, true]]).map List.length = [16] := by
  decide +kernel
example : permanentQueries [] = [[]] := by decide +kernel
