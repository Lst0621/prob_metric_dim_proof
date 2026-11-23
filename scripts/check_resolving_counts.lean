import ProbMetricDimProof.Complexity.CountReduction

open ProbMetricDimProof.Counting ProbMetricDimProof.Hardness

-- Membership: coefficients and the number of resolving sets, for every notion.
#print axioms resolvingCoefficient_mem_SharpP
#print axioms resolvingSetCount_mem_SharpP
-- The coefficients of the resolving polynomial are #P-complete.
#print axioms pdimFromCoefficients_eq
#print axioms coefficientPermanent_polyTimeOracleProgram
#print axioms resolvingCoefficient_sharpPComplete
-- Counting resolving sets is #P-complete.
#print axioms card_filter_blocksHit
#print axioms card_resolving_gadget
#print axioms card_edgeResolving_fork
#print axioms card_mixedResolving_fork
#print axioms coverWeight_pendantList
#print axioms coverWeight_pendant_div
#print axioms coverWeight_pendantInput
#print axioms solveCoverCounts_eq
#print axioms countDecode_correct
#print axioms countPermanent_polyTimeOracleProgram
#print axioms resolvingSetCount_sharpPComplete

-- `K_3`: `R = (0, 0, 3)` gives `(n - 1)! pdim = 2 · 5/2 = 5`.
example : pdimFromCoefficients [0, 0, 3] = 5 := by decide +kernel

-- The values `2 + 5 y_t` at `y_0 = 3` and `y_1 = 16/5` determine `(2, 5)`.
example : solveCoverCounts 1 [17, 18] = [2, 5] := by decide +kernel

-- One edge `0 -- 1`, repeated twice, with one pendant on each vertex.
example : (pendantInput ⟨2, 1, [0], [1]⟩ 2 1).v = 4 ∧ (pendantInput ⟨2, 1, [0], [1]⟩ 2 1).e = 4 ∧
    (pendantInput ⟨2, 1, [0], [1]⟩ 2 1).src = [0, 0, 0, 1] ∧
    (pendantInput ⟨2, 1, [0], [1]⟩ 2 1).dst = [1, 1, 2, 3] := by decide +kernel

-- A single vertex and no edges: cover weight `1 + 3 = 4`, so the value at `t = 0` is `4`.
example : countValue 1 0 0 2 8 = 4 := by decide +kernel
example : pendantCopies 2 1 = 31 := by decide +kernel
