import ProbMetricDimProof.Complexity.BatchOracle
import ProbMetricDimProof.Complexity.CoverReduction

/-!
# Vertex-cover counting in polynomial time with the graph-pdim oracle

The previously verified query generator and decoder now form one strict
polynomial-time bit-oracle program in CSLib's machine model. The same program
works against every language answering the bits of the scaled graph function.
-/

namespace ProbMetricDimProof.Hardness

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open ProbMetricDimProof.Counting

/-- A uniform machine-based Turing reduction, with correctness for every bit-answering oracle. -/
theorem coverCount_polyTimeOracleProgram :
    PolyTimeOracleProgram CoverInput.enc encNat
      (AnswersBits adjacencyEncoding scaledAdjacencyPdim) (· = coverCount) := by
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow scaledAdjacencyPdim_mem_SharpP
  obtain ⟨program, hprogram, hcorrect⟩ := batch_polyTimeOracleProgram adjacencyEncoding p
    [[false]] scaledAdjacencyPdim hp
  have hqueries := hprogram.preprocess' polyTime_coverQueries
  refine ⟨fun s => coverDecode s <$> program (coverQueries s), ?_, ?_⟩
  · simpa only [OracleComp.interpret_map] using hqueries.map_with' polyTime_coverDecode
  · intro A hA
    funext s
    rw [OracleComp.interpret_map, congrFun (hcorrect A hA) (coverQueries s)]
    exact coverReduction_correct s

/-- The standard bit-graph formulation: `#VertexCover` is in `FP^(scaled graph pdim)`. -/
theorem coverCount_computableInPolyTimeWithOracle :
    ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding scaledAdjacencyPdim)
      coverCount CoverInput.enc encNat := by
  obtain ⟨_, hprogram, rfl⟩ :=
    coverCount_polyTimeOracleProgram.exists_computableInPolyTimeWithOracle
      (answersBits_bitGraph adjacencyEncoding scaledAdjacencyPdim)
  exact hprogram

/-- Every actual graph in the generated query family is connected. -/
theorem coverQueries_connected (s : CoverInput) :
    ∀ row ∈ coverQueries s, ∀ G ∈ row, (adjacencyGraph G).Connected := by
  intro row hrow G hG
  by_cases h : validCoverInput s = true
  · simp only [coverQueries, h, ↓reduceIte] at hrow
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hG
    rw [coverQueryParameters_eq s h]
    exact gadgetQuery_connected (edgeListOfInput s h) (r + 1) j
      (by have := List.mem_range.mp hr; omega)
  · simp [coverQueries, h] at hrow

theorem coverQueries_getD_connected (s : CoverInput) (dummy : List (List Bool))
    {r j : Nat} (hr : r < (coverQueries s).length)
    (hj : j < ((coverQueries s).getD r []).length) :
    (adjacencyGraph (((coverQueries s).getD r []).getD j dummy)).Connected := by
  apply coverQueries_connected s ((coverQueries s).getD r []) ?_
    (((coverQueries s).getD r []).getD j dummy) ?_
  · rw [List.getD_eq_getElem _ _ hr]
    exact List.getElem_mem hr
  · rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj

/-- The oracle is constrained only on connected graph inputs. -/
def AnswersConnectedPdimBits (A : Set (List Bool)) : Prop :=
  ∀ G : List (List Bool), (adjacencyGraph G).Connected → ∀ i,
    encPair adjacencyEncoding encNat (G, i) ∈ A ↔ (scaledAdjacencyPdim G).testBit i

/-- The same reduction remains correct when all answers on disconnected graphs are arbitrary. -/
theorem coverCount_connected_polyTimeOracleProgram :
    PolyTimeOracleProgram CoverInput.enc encNat AnswersConnectedPdimBits (· = coverCount) := by
  classical
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow scaledAdjacencyPdim_mem_SharpP
  let dummy : List (List Bool) := [[false]]
  let program := readBitsProgram (batchRequest adjacencyEncoding p dummy)
    (batchBitCount adjacencyEncoding p dummy)
  let decode := decodeBatch adjacencyEncoding p dummy
  have hread := isOraclePPTOn_readBitsProgram (polyTime_batchRequest adjacencyEncoding p dummy)
    (polyTime_batchBitCount adjacencyEncoding p dummy)
  have hbatch := hread.map_with' (polyTime_decodeBatch adjacencyEncoding p dummy)
  have hcert : IsOraclePPTOn (batchEncoding adjacencyEncoding) (encList (encList encNat))
      (fun qs => OracleComp.interpret ProbOracleComp.query (decode qs <$> program qs)) := by
    simpa only [OracleComp.interpret_map] using hbatch
  have hqueries := hcert.preprocess' polyTime_coverQueries
  refine ⟨fun s => coverDecode s <$> (decode (coverQueries s) <$> program (coverQueries s)), ?_, ?_⟩
  · simpa only [OracleComp.interpret_map] using hqueries.map_with' polyTime_coverDecode
  · intro A hA
    funext s
    simp only [OracleComp.interpret_map]
    change coverDecode s (decodeBatch adjacencyEncoding p dummy (coverQueries s)
      (OracleComp.interpret (m := Id) (languageOracle A) (program (coverQueries s)))) = _
    rw [interpret_readBitsProgram]
    rw [decodeBatch_correct adjacencyEncoding p dummy scaledAdjacencyPdim hp (coverQueries s) A
      (fun r hr j hj i => hA _ (coverQueries_getD_connected s dummy hr hj) i)]
    exact coverReduction_correct s

end ProbMetricDimProof.Hardness
