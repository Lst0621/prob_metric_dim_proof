import ProbMetricDimProof.Complexity.InfinityCompleteness

/-! Infinity-aware completeness, unique certificate audits, and exact disconnected regressions. -/

open ProbMetricDimProof ProbMetricDimProof.Counting ProbMetricDimProof.Hardness

#print axioms Graph.decode_infinityDist
#print axioms Graph.decode_infinityEdgeDist
#print axioms Graph.decode_infinityMixedDist
#print axioms Graph.infinity_mixed_codes_injective
#print axioms Graph.full_infinity_mixed_resolving
#print axioms Graph.InfinityDistanceCertificate.finite_iff_reachable
#print axioms Graph.InfinityDistanceCertificate.dist_eq
#print axioms Graph.InfinityDistanceCertificate.unique
#print axioms Graph.infinityDistanceCertificate
#print axioms verifyInfinityDistances_iff
#print axioms decode_encode_infinityGraphDistanceTable
#print axioms verifyInfinityDistanceWord_unique
#print axioms polyTime_verifyInfinityDistances
#print axioms infinityResolving_iff_extended
#print axioms infinityResolving_iff_extendedSystem
#print axioms infinitySystem_resolving_univ
#print axioms infinityRows_resolving_iff
#print axioms infinityWitnessCount_eq
#print axioms factorial_mul_infinity_pdimClosedForm_adjacency
#print axioms factorial_mul_extended_pdimClosedForm_adjacency
#print axioms scaledInfinityAdjacencyPdim_eq_connected
#print axioms scaledInfinityAdjacencyPdim_mem_SharpP
#print axioms scaledInfinityAdjacencyPdim_sharpPHard_connected
#print axioms scaledInfinityVertexPdim_sharpPComplete
#print axioms scaledInfinityEdgePdim_sharpPComplete
#print axioms scaledInfinityMixedPdim_sharpPComplete

private def isolatesTwo : List (List Bool) := [[false, false], [false, false]]
private def isolatesTwoD : List (List Nat) := [[0, 2], [2, 0]]

example : verifyInfinityDistances isolatesTwo isolatesTwoD = true := by decide +kernel

-- One sample separates two isolated vertices. There are no edge objects.
example : scaledInfinityVertexPdim isolatesTwo = 1 := by
  unfold scaledInfinityVertexPdim
  rw [← infinityTableCount_eq_scaled .vertex isolatesTwo isolatesTwoD (by decide +kernel)]
  decide +kernel

example : scaledInfinityEdgePdim isolatesTwo = 0 := by
  unfold scaledInfinityEdgePdim
  rw [← infinityTableCount_eq_scaled .edge isolatesTwo isolatesTwoD (by decide +kernel)]
  decide +kernel

example : scaledInfinityMixedPdim isolatesTwo = 1 := by
  unfold scaledInfinityMixedPdim
  rw [← infinityTableCount_eq_scaled .mixed isolatesTwo isolatesTwoD (by decide +kernel)]
  decide +kernel

-- Unreachable pairs decode to actual extended distance infinity.
example : (adjacencyGraph isolatesTwo).edist ⟨0, by decide⟩ ⟨1, by decide⟩ = ⊤ := by
  have hd := infinityDist_eq_of_verify
    (show verifyInfinityDistances isolatesTwo isolatesTwoD = true by decide +kernel)
    ⟨0, by decide⟩ ⟨1, by decide⟩
  have hh := Graph.decode_infinityDist (adjacencyGraph isolatesTwo) ⟨0, by decide⟩ ⟨1, by decide⟩
  rw [← hd] at hh
  exact hh.symm

private def edgeAndIsolate : List (List Bool) :=
  [[false, true, false], [true, false, false], [false, false, false]]
private def edgeAndIsolateD : List (List Nat) := [[0, 1, 3], [1, 0, 3], [3, 3, 0]]

-- Expectations 3/2, 0, 9/2, scaled by 2!.
example : scaledInfinityVertexPdim edgeAndIsolate = 3 := by
  unfold scaledInfinityVertexPdim
  rw [← infinityTableCount_eq_scaled .vertex edgeAndIsolate edgeAndIsolateD (by decide +kernel)]
  decide +kernel

example : scaledInfinityEdgePdim edgeAndIsolate = 0 := by
  unfold scaledInfinityEdgePdim
  rw [← infinityTableCount_eq_scaled .edge edgeAndIsolate edgeAndIsolateD (by decide +kernel)]
  decide +kernel

example : scaledInfinityMixedPdim edgeAndIsolate = 9 := by
  unfold scaledInfinityMixedPdim
  rw [← infinityTableCount_eq_scaled .mixed edgeAndIsolate edgeAndIsolateD (by decide +kernel)]
  decide +kernel

private def twoEdges : List (List Bool) :=
  [[false, true, false, false], [true, false, false, false],
   [false, false, false, true], [false, false, true, false]]
private def twoEdgesD : List (List Nat) :=
  [[0, 1, 4, 4], [1, 0, 4, 4], [4, 4, 0, 1], [4, 4, 1, 0]]

-- Expectations 3, 1, 25/3, scaled by 3!.
example : scaledInfinityVertexPdim twoEdges = 18 := by
  unfold scaledInfinityVertexPdim
  rw [← infinityTableCount_eq_scaled .vertex twoEdges twoEdgesD (by decide +kernel)]
  decide +kernel

example : scaledInfinityEdgePdim twoEdges = 6 := by
  unfold scaledInfinityEdgePdim
  rw [← infinityTableCount_eq_scaled .edge twoEdges twoEdgesD (by decide +kernel)]
  decide +kernel

example : scaledInfinityMixedPdim twoEdges = 50 := by
  unfold scaledInfinityMixedPdim
  rw [← infinityTableCount_eq_scaled .mixed twoEdges twoEdgesD (by decide +kernel)]
  decide +kernel

example (notion : PdimNotion) : scaledInfinityAdjacencyPdim notion [] = 0 := by
  rw [← infinityTableCount_eq_scaled notion [] [] (by decide +kernel)]
  cases notion <;> decide +kernel

example (notion : PdimNotion) : scaledInfinityAdjacencyPdim notion [[false]] = 0 := by
  rw [← infinityTableCount_eq_scaled notion [[false]] [[0]] (by decide +kernel)]
  cases notion <;> decide +kernel

-- False claims of reachability or infinity must both be rejected.
example : verifyInfinityDistances isolatesTwo [[0, 1], [1, 0]] = false := by decide +kernel
example : verifyInfinityDistances [[false, true], [true, false]] isolatesTwoD = false := by decide +kernel
example : verifyInfinityDistances isolatesTwo [[0, 3], [3, 0]] = false := by decide +kernel

-- Connected inputs retain the previous three values.
example : scaledInfinityVertexPdim [[false, true], [true, false]] = 1 := by
  unfold scaledInfinityVertexPdim
  rw [← infinityTableCount_eq_scaled .vertex _ [[0, 1], [1, 0]] (by decide +kernel)]
  decide +kernel

example : scaledInfinityMixedPdim [[false, true], [true, false]] = 3 := by
  unfold scaledInfinityMixedPdim
  rw [← infinityTableCount_eq_scaled .mixed _ [[0, 1], [1, 0]] (by decide +kernel)]
  decide +kernel
