import ProbMetricDimProof.Complexity.Completeness
import ProbMetricDimProof.Complexity.Expectation
import ProbMetricDimProof.AxiomAudit

open ProbMetricDimProof ProbMetricDimProof.Counting ProbMetricDimProof.Hardness
open Turing.MultiTapeTM Cslib Cslib.Complexity

#assert_standard_axioms batchReduction_polyTimeOracleProgram
#assert_standard_axioms connected_polyTimeOracleProgram_of
#assert_standard_axioms permanentQueries_connected
#assert_standard_axioms permanent_connected_polyTimeOracleProgram
#assert_standard_axioms sizedPartialMatchingCount_eq_permanent
#assert_standard_axioms matrixCellEquiv
#assert_standard_axioms conflictCover_iff
#assert_standard_axioms permanent_eq_conflictProfile
#assert_standard_axioms permanent_eq_zero_of_lt
#assert_standard_axioms permanentReduction_correct
#assert_standard_axioms polyTime_permanentCoverInput
#assert_standard_axioms polyTime_permanentQueries
#assert_standard_axioms polyTime_permanentDecode
#assert_standard_axioms zeroOnePermanent_sharpPMetricComplete
#assert_standard_axioms sharpPHard_of_permanentOracleProgram
#assert_standard_axioms scaledAdjacencyPdim_sharpPHard
#assert_standard_axioms scaledAdjacencyPdim_sharpPHard_connected
#assert_standard_axioms scaledAdjacencyPdim_sharpPComplete
#assert_standard_axioms scaledAdjacencyPdim_eq_integral
#assert_standard_axioms scaledAdjacencyEdgeMixedPdim_eq_integral
#assert_standard_axioms scaledInfinityAdjacencyPdim_eq_integral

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
