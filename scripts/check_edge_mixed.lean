import ProbMetricDimProof.Complexity.EdgeMixedMembership
import ProbMetricDimProof.Complexity.EdgeMixedCompleteness
import ProbMetricDimProof.AxiomAudit

/-! Completeness audits and exact graph-counting and decoder regressions. -/

open ProbMetricDimProof ProbMetricDimProof.Counting

#assert_standard_axioms rectangularNonresolving_ofFn
#assert_standard_axioms factorial_mul_pdimClosedForm_rectangular
#assert_standard_axioms rectangularTableCount_mem_SharpP
#assert_standard_axioms adjacencyEdgeEnds_complete
#assert_standard_axioms adjacencyEdgeEnds_unique
#assert_standard_axioms edge_rows_resolving_iff
#assert_standard_axioms mixed_rows_resolving_iff
#assert_standard_axioms edgeMixedWitnessCount_eq
#assert_standard_axioms factorial_mul_edgeMixed_pdimClosedForm_adjacency
#assert_standard_axioms scaledAdjacencyEdgePdim_mem_SharpP
#assert_standard_axioms scaledAdjacencyMixedPdim_mem_SharpP
#assert_standard_axioms ProbMetricDimProof.Graph.edge_resolving_hits_leaf_pair
#assert_standard_axioms ProbMetricDimProof.Hardness.forkGraph_connected
#assert_standard_axioms ProbMetricDimProof.Hardness.fork_core_eq_of_missing_iff
#assert_standard_axioms ProbMetricDimProof.Hardness.fork_centre_arm_missing
#assert_standard_axioms ProbMetricDimProof.Hardness.fork_mixed_contains_leaves
#assert_standard_axioms ProbMetricDimProof.Hardness.fork_edge_hits_leaf_pairs
#assert_standard_axioms ProbMetricDimProof.Hardness.card_forkVertex

open ProbMetricDimProof.Hardness

#assert_standard_axioms fork_edge_collision_classification
#assert_standard_axioms fork_edge_resolving_iff
#assert_standard_axioms fork_mixed_resolving_iff
#assert_standard_axioms fork_edge_pdimClosedForm
#assert_standard_axioms fork_mixed_pdimClosedForm
#assert_standard_axioms fork_mixed_free_polynomial
#assert_standard_axioms requiredMatrixAt_det_ne_zero
#assert_standard_axioms solveStrideRequiredProfile_eq
#assert_standard_axioms resolvingPolynomial_pairs
#assert_standard_axioms collapsePairResolvingProfile
#assert_standard_axioms recoverForkCoverProfile_edge_eq
#assert_standard_axioms recoverForkCoverProfile_mixed_eq
#assert_standard_axioms polyTime_forkAdjacencyTable
#assert_standard_axioms forkQueryIso
#assert_standard_axioms scaledAdjacencyEdgePdim_fork
#assert_standard_axioms scaledAdjacencyMixedPdim_fork
#assert_standard_axioms recoverForkCoverProfile_forkAnswers
#assert_standard_axioms polyTime_forkProfileRow
#assert_standard_axioms polyTime_forkPermanentQueries
#assert_standard_axioms polyTime_forkPermanentDecode
#assert_standard_axioms forkPermanentReduction_correct
#assert_standard_axioms forkPermanent_connected_polyTimeOracleProgram
#assert_standard_axioms scaledAdjacencyEdgeMixedPdim_sharpPHard_connected
#assert_standard_axioms scaledAdjacencyEdgePdim_sharpPComplete
#assert_standard_axioms scaledAdjacencyMixedPdim_sharpPComplete

private def singleEdge : List (List Bool) := [[false, true], [true, false]]
private def singleEdgeD : List (List Nat) := [[0, 1], [1, 0]]

-- A single edge is already edge resolved at time zero, whereas mixed
-- resolution requires collecting both vertices. Scaling is by (n-1)!, not
-- by the number of edge or mixed objects.
example : scaledAdjacencyEdgePdim singleEdge = 0 := by
  unfold scaledAdjacencyEdgePdim
  rw [← edgeMixedTableCount_eq_scaled .edge singleEdge singleEdgeD (by decide +kernel)]
  decide +kernel

example : scaledAdjacencyMixedPdim singleEdge = 3 := by
  unfold scaledAdjacencyMixedPdim
  rw [← edgeMixedTableCount_eq_scaled .mixed singleEdge singleEdgeD (by decide +kernel)]
  decide +kernel

private def pathThree : List (List Bool) :=
  [[false, true, false], [true, false, true], [false, true, false]]
private def pathThreeD : List (List Nat) := [[0, 1, 2], [1, 0, 1], [2, 1, 0]]

example : scaledAdjacencyEdgePdim pathThree = 3 := by
  unfold scaledAdjacencyEdgePdim
  rw [← edgeMixedTableCount_eq_scaled .edge pathThree pathThreeD (by decide +kernel)]
  decide +kernel

example : scaledAdjacencyMixedPdim pathThree = 9 := by
  unfold scaledAdjacencyMixedPdim
  rw [← edgeMixedTableCount_eq_scaled .mixed pathThree pathThreeD (by decide +kernel)]
  decide +kernel

private def triangle : List (List Bool) :=
  [[false, true, true], [true, false, true], [true, true, false]]
private def triangleD : List (List Nat) := [[0, 1, 1], [1, 0, 1], [1, 1, 0]]

example : scaledAdjacencyEdgePdim triangle = 5 := by
  unfold scaledAdjacencyEdgePdim
  rw [← edgeMixedTableCount_eq_scaled .edge triangle triangleD (by decide +kernel)]
  decide +kernel

example : scaledAdjacencyMixedPdim triangle = 11 := by
  unfold scaledAdjacencyMixedPdim
  rw [← edgeMixedTableCount_eq_scaled .mixed triangle triangleD (by decide +kernel)]
  decide +kernel

-- Ragged rows, reverse-only adjacency, and diagonal entries retain the same
-- total graph interpretation as the standard counting function.
example : scaledAdjacencyMixedPdim [[true], [true, true]] = 3 := by
  unfold scaledAdjacencyMixedPdim
  rw [← edgeMixedTableCount_eq_scaled .mixed [[true], [true, true]] singleEdgeD
    (by decide +kernel)]
  decide +kernel

-- No edge objects and one mixed vertex object are both resolved by the empty set.
example (notion : EdgeMixedNotion) : scaledAdjacencyEdgeMixedPdim notion [[false]] = 0 := by
  rw [← edgeMixedTableCount_eq_scaled notion [[false]] [[0]] (by decide +kernel)]
  cases notion <;> decide +kernel

example (notion : EdgeMixedNotion) : scaledAdjacencyEdgeMixedPdim notion [] = 0 := by
  classical
  have h : ¬ (adjacencyGraph []).Connected := by
    intro h
    obtain ⟨v⟩ := h.nonempty
    exact v.elim0
  simp [scaledAdjacencyEdgeMixedPdim, h]

example (notion : EdgeMixedNotion) :
    scaledAdjacencyEdgeMixedPdim notion [[false, false], [false, false]] = 0 := by
  classical
  have heq : adjacencyGraph [[false, false], [false, false]] = ⊥ := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [adjacencyGraph, adjacent]
  have h := SimpleGraph.not_connected_bot (V := Fin 2)
  simp [scaledAdjacencyEdgeMixedPdim, heq, h]

-- The shared hardness gadget has 56 vertices for one source edge.
example : Fintype.card (ProbMetricDimProof.Hardness.ForkVertex (Fin 2) (Fin 1) 0) = 56 := by
  rw [ProbMetricDimProof.Hardness.card_forkVertex]
  decide +kernel

-- Independent profile data for a single source edge with one or two copies.
-- The first mixed profile is (1+X)^6-1; the second is obtained by counting
-- subsets of the eight individual choices satisfying the two cover clauses.
private def exampleProfile (d r : Nat) : List Nat :=
  if d = 1 then (if r = 0 then [0, 3, 3] else [0, 2, 6, 4])
  else if r = 0 then [0, 6, 15, 20, 15, 6] else [0, 4, 26, 56, 70, 56, 28, 8]

private def exampleForkAnswer (d r j : Nat) : Nat :=
  let f := r + 1
  let K := forkBlocks 2 f j
  let N := forkOrder 2 f j
  let deficit := rationalSum ((List.range (d * (2 + f))).map fun k =>
    (exampleProfile d r |>.getD k 0 : Rat) /
      (Nat.choose (d * K - 1) (d * (forkBase 2 f + j) + k) : Rat))
  let mean := (N : Rat) / ((2 * K : Nat) : Rat) *
    (((d * K : Nat) : Rat) * harmonicAlgorithm (d * K) - deficit)
  (((N - 1).factorial : Rat) * mean).num.toNat

private def exampleForkRow (d r : Nat) : List Nat :=
  (List.range (d * (3 + r))).map (exampleForkAnswer d r)

-- Both decoders return the pair-level cover profile, for one and for two copies of the edge.
example (notion : EdgeMixedNotion) : recoverForkCoverProfile notion 0 0 [] = [] := by
  cases notion <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
example : recoverForkCoverProfile .edge 2 1 (exampleForkRow 1 0) = [0, 3, 3] := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
example : recoverForkCoverProfile .edge 2 2 (exampleForkRow 1 1) = [0, 2, 6, 4] := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
example : recoverForkCoverProfile .mixed 2 1 (exampleForkRow 2 0) = [0, 3, 3] := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
example : recoverForkCoverProfile .mixed 2 2 (exampleForkRow 2 1) = [0, 2, 6, 4] := by
  decide +kernel

-- Mixed queries use twice as many landmark offsets as edge queries.
example : (forkPermanentQueries .edge [[true, true], [true, false]]).map List.length = [7] := by
  decide +kernel
example : (forkPermanentQueries .mixed [[true, true], [true, false]]).map List.length = [14] := by
  decide +kernel

example (notion : EdgeMixedNotion) (answers : List (List Nat)) :
    forkPermanentDecode notion [[false]] answers = 0 := by
  simp [forkPermanentDecode, decodePermanent, trueCells]
