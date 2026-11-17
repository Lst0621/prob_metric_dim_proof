import ProbMetricDimProof.Complexity.CoverReduction

open ProbMetricDimProof ProbMetricDimProof.Hardness

#print axioms solveRequiredProfile_eq
#print axioms polyTime_solveRequiredProfile
#print axioms rationalSum_eq_sum
#print axioms polyTime_rationalSum
#print axioms recoverTopCoefficient_coverConstraint
#print axioms polyTime_recoverTopCoefficient
#print axioms recoverVertexCover_eq
#print axioms polyTime_recoverVertexCover
#print axioms canonicalQueryCode
#print axioms rawGadgetAdj_correct
#print axioms gadgetQueryIso
#print axioms scaledAdjacencyPdim_gadget
#print axioms recoverVertexCover_gadgetAnswers
#print axioms coverReduction_correct
#print axioms polyTime_coverQueries
#print axioms polyTime_coverDecode
#print axioms polyTime_coverCount_of_scaledAdjacencyPdim

-- Empty profiles, signed rational arithmetic, and a nontrivial linear solve.
example : solveRequiredProfile 0 2 [] = [] := by decide +kernel
example : rationalSum [(1 / 2 : Rat), -(3 / 4), 5 / 6] = 7 / 12 := by decide +kernel
example : rationalProduct [(2 / 3 : Rat), -(9 / 4)] = -(3 / 2) := by decide +kernel
example : solveRequiredProfile 2 3 [33 / 4, 8] = [5, 7] := by decide +kernel

-- Interpolation includes degree zero and an actual degree below the supplied bound.
example : recoverTopCoefficient 0 [7] = 7 := by decide +kernel
example : recoverTopCoefficient 2 [13, 41, 145] = 2 := by decide +kernel
example : recoverTopCoefficient 2 [7, 7, 7] = 0 := by decide +kernel

-- Source conventions: isolated vertices, a single edge, and rejected invalid inputs.
example : coverCount ⟨0, 0, [], []⟩ = 1 := by decide +kernel
example : coverCount ⟨2, 0, [], []⟩ = 4 := by decide +kernel
example : coverCount ⟨2, 1, [0], [1]⟩ = 3 := by decide +kernel
example : coverCount ⟨2, 1, [1], [1]⟩ = 0 := by decide +kernel
example : coverCount ⟨2, 1, [0], [2]⟩ = 0 := by decide +kernel
example : coverQueries ⟨2, 1, [1], [1]⟩ = [] := by decide +kernel

-- A single edge uses three queries for r=1 and four for r=2.
example : ((coverQueries ⟨2, 1, [0], [1]⟩).map List.length) = [3, 4] := by decide +kernel

-- Independent exact-arithmetic values for all seven factorial-scaled gadget answers.
-- This checks normalization, both profile solves, and interpolation together.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
example : recoverVertexCover 2 1
    [[35157157323741573120000, 21952111313307945369600000,
      15952921965957777363763200000],
     [21106045310944437043200000, 15416727636959903961907200000,
      12957821062179024606717542400000, 12422759145991684630763470848000000]] = 3 := by
  decide +kernel
