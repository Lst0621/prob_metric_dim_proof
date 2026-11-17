import ProbMetricDimProof.Complexity.Completeness

open ProbMetricDimProof ProbMetricDimProof.Counting ProbMetricDimProof.Hardness
open Turing.MultiTapeTM Cslib Cslib.Complexity

#print axioms batch_polyTimeOracleProgram
#print axioms coverCount_polyTimeOracleProgram
#print axioms coverCount_computableInPolyTimeWithOracle
#print axioms coverQueries_connected
#print axioms coverCount_connected_polyTimeOracleProgram
#print axioms card_cloneFilter
#print axioms weightedSubsetCount_div
#print axioms sizedPartialMatchingCount_eq_permanent
#print axioms matrixCellEquiv
#print axioms coverCount_graphCoverInput
#print axioms permanentCoverReduction_correct
#print axioms polyTime_permanentCoverInput
#print axioms polyTime_permanentCoverDecode
#print axioms metricReducible_permanent_coverCount
#print axioms zeroOnePermanent_sharpPMetricComplete
#print axioms coverCount_sharpPMetricHard
#print axioms scaledAdjacencyPdim_sharpPHard
#print axioms scaledAdjacencyPdim_sharpPHard_connected
#print axioms scaledAdjacencyPdim_sharpPComplete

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

-- Cloning and integer division extract the top coefficient without interpolation.
example : cloneWidth 4 = 6 ∧ cloneBase 4 = 63 := by decide +kernel
example : weightedSubsetCount (fun _ : Finset (Fin 2) => True) 7 = 64 := by decide +kernel
example : weightedSubsetCount (fun I : Finset (Fin 2) => I.card ≤ 1) 7 / 7 = 2 := by decide +kernel
example : sizedSubsetCount (IsPartialMatching (A := [[true, true], [true, true]])) 2 = 2 := by
  decide +kernel

-- Empty, zero, ragged, and diagonal Boolean tables follow the library's total semantics.
example : trueCells [] = [] := by decide +kernel
example : trueCells [[false, true]] = [] := by decide +kernel
example : trueCells [[true, true]] = [0] := by decide +kernel
example : permanentCoverDecode [] (coverCount (permanentCoverInput [])) = 1 := by decide +kernel
example : permanentCoverDecode [[false]] (coverCount (permanentCoverInput [[false]])) = 0 := by
  decide +kernel
example : permanentCoverDecode [[true]] (coverCount (permanentCoverInput [[true]])) = 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
example : permanentCoverDecode [[true, false], [false, true]]
    (coverCount (permanentCoverInput [[true, false], [false, true]])) = 1 := by decide +kernel

example : (permanentCoverInput [[true, true], [true, true]]).v = 24 := by decide +kernel
example : (permanentCoverInput [[true, true], [true, true]]).e = 144 := by decide +kernel
example : validCoverInput (permanentCoverInput [[true, true], [true, true]]) = true := by decide +kernel
example : permanentCoverDecode [[true, true], [true, true]] 8191 = 2 := by decide +kernel
