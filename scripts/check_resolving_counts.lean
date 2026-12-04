import ProbMetricDimProof.Complexity.CountReduction
import ProbMetricDimProof.Complexity.CoverCountSource
import ProbMetricDimProof.Complexity.UnifiedReduction
import ProbMetricDimProof.Complexity.MinimumReduction
import ProbMetricDimProof.Complexity.PermutationMembership
import ProbMetricDimProof.Complexity.ManuscriptMinimum
import ProbMetricDimProof.Complexity.ManuscriptExpectation
import ProbMetricDimProof.AxiomAudit

open ProbMetricDimProof.Counting ProbMetricDimProof.Hardness

-- Membership: coefficients and the number of resolving sets, for every notion.
#assert_standard_axioms resolvingCoefficient_mem_SharpP
#assert_standard_axioms resolvingSetCount_mem_SharpP

-- The paper's subset and ordering witnesses, with deterministic distances.
#assert_standard_axioms breadthDistanceTable_eq
#assert_standard_axioms polyTime_breadthDistanceTable
#assert_standard_axioms verifyWitnessOrder_perm
#assert_standard_axioms verifyWitnessOrder_last
#assert_standard_axioms card_witnessOrders_ofFn
#assert_standard_axioms polyTime_verifyPermutationWitness
#assert_standard_axioms permutationWitnessCount_eq
#assert_standard_axioms scaledInfinityAdjacencyPdim_mem_SharpP_permutation
#assert_standard_axioms resolvingCoefficient_mem_SharpP_breadthFirst
#assert_standard_axioms resolvingSetCount_mem_SharpP_breadthFirst

example : verifyPermutationWitness .vertex [[false, true], [true, false]]
    [false, false, false, false, true, false] = true := by decide +kernel

example : verifyPermutationWitness .vertex [[false, true], [true, false]]
    [false, false, true, false, false, false] = false := by decide +kernel

-- The coefficients of the resolving polynomial are #P-complete.
#assert_standard_axioms pdimFromCoefficients_eq
#assert_standard_axioms coefficientPermanent_polyTimeOracleProgram
#assert_standard_axioms resolvingCoefficient_sharpPComplete
-- Counting resolving sets is #P-complete.
#assert_standard_axioms card_filter_blocksHit
#assert_standard_axioms card_resolving_gadget
#assert_standard_axioms card_edgeResolving_fork
#assert_standard_axioms card_mixedResolving_fork
#assert_standard_axioms coverWeight_pendantList
#assert_standard_axioms coverWeight_pendant_div
#assert_standard_axioms coverWeight_pendantInput
#assert_standard_axioms solveCoverCounts_eq
#assert_standard_axioms countDecode_correct
#assert_standard_axioms countPermanent_polyTimeOracleProgram
#assert_standard_axioms resolvingSetCount_sharpPComplete

-- Shared graph and resolving constraints for the new construction.
#assert_standard_axioms Unified.probe_vertex_dist_ne_iff
#assert_standard_axioms Unified.probe_edge_dist_ne_iff
#assert_standard_axioms Unified.vertex_resolving_iff
#assert_standard_axioms Unified.edge_resolving_iff
#assert_standard_axioms Unified.mixed_resolving_iff
#assert_standard_axioms Unified.card_resolves
#assert_standard_axioms Unified.pdim_resolves
#assert_standard_axioms Unified.edge_hits_leaf_pairs
#assert_standard_axioms Unified.edge_hits_probes
#assert_standard_axioms Unified.mixed_contains_leaves
#assert_standard_axioms Unified.mixed_hits_probes

-- Verified source and the three reductions, each quantified over all notions.
#assert_standard_axioms Cslib.Complexity.zeroOnePermanent_sharpPMetricComplete
#assert_standard_axioms CoverSource.coverCount_sharpPMetricComplete
#assert_standard_axioms Unified.countOracleProgram
#assert_standard_axioms Unified.coefficientOracleProgram
#assert_standard_axioms Unified.pdimOracleProgram
#assert_standard_axioms Unified.resolvingSetCount_sharpPComplete
#assert_standard_axioms Unified.resolvingCoefficient_sharpPComplete
#assert_standard_axioms Unified.scaledPdim_sharpPComplete

-- Counting minimum resolving sets for all three notions.
#assert_standard_axioms card_min_pendantCovers
#assert_standard_axioms Unified.minimumQuery_coefficient
#assert_standard_axioms Unified.permanentMinimumQuery_promise
#assert_standard_axioms Unified.resolvingCoefficient_sharpPHard_at_minimum
#assert_standard_axioms Unified.resolvingBasisCount_sharpPMetricHard
#assert_standard_axioms Unified.resolvingBasisCount_sharpPHard

-- The paper's single-choice reductions in Sections 7.3–7.5.
#assert_standard_axioms Unified.singleQueryIso
#assert_standard_axioms singleChoiceCoverCount_copies_div
#assert_standard_axioms Unified.manuscriptTotalDecode_correct
#assert_standard_axioms Unified.manuscriptTotalQuery_connected
#assert_standard_axioms Unified.manuscriptTotal_sharpPMetricComplete
#assert_standard_axioms coronaCover_original
#assert_standard_axioms Unified.twoTestGraph_attains
#assert_standard_axioms Unified.twoTestGraph_count
#assert_standard_axioms Unified.manuscriptMinimum_isMinimum
#assert_standard_axioms Unified.manuscriptCoefficient_hardAtMinimum
#assert_standard_axioms Unified.manuscriptCoefficient_sharpPMetricComplete
#assert_standard_axioms Unified.manuscriptBasis_sharpPMetricHard
#assert_standard_axioms Unified.coefficientAverage_bernstein
#assert_standard_axioms Unified.manuscriptMatrix_injective
#assert_standard_axioms Unified.manuscriptCountFromPdim_correct
#assert_standard_axioms Unified.manuscriptPdimOracleProgram
#assert_standard_axioms Unified.manuscriptPdim_sharpPComplete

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
