import ProbMetricDimProof.Complexity.BatchOracle
import ProbMetricDimProof.Complexity.ForkCoverReduction

/-! Strict polynomial-time bit-oracle reductions for edge and mixed means. -/

namespace ProbMetricDimProof.Hardness

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open ProbMetricDimProof.Counting

/-- A uniform machine-based Turing reduction, with correctness for every bit-answering oracle. -/
theorem forkCoverCount_polyTimeOracleProgram (notion : EdgeMixedNotion) :
    PolyTimeOracleProgram CoverInput.enc encNat
      (AnswersBits adjacencyEncoding (scaledAdjacencyEdgeMixedPdim notion)) (· = coverCount) := by
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow (scaledAdjacencyEdgeMixedPdim_mem_SharpP notion)
  obtain ⟨program, hprogram, hcorrect⟩ := batch_polyTimeOracleProgram adjacencyEncoding p
    [[false]] (scaledAdjacencyEdgeMixedPdim notion) hp
  have hqueries := hprogram.preprocess' (polyTime_forkCoverQueries notion)
  refine ⟨fun s => (forkCoverDecode notion) s <$> program ((forkCoverQueries notion) s), ?_, ?_⟩
  · simpa only [OracleComp.interpret_map] using hqueries.map_with' (polyTime_forkCoverDecode notion)
  · intro A hA
    funext s
    rw [OracleComp.interpret_map, congrFun (hcorrect A hA) ((forkCoverQueries notion) s)]
    exact (forkCoverReduction_correct notion) s

/-- The standard bit-graph formulation: `#VertexCover` is in `FP^(scaled graph pdim)`. -/
theorem forkCoverCount_computableInPolyTimeWithOracle (notion : EdgeMixedNotion) :
    ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding (scaledAdjacencyEdgeMixedPdim notion))
      coverCount CoverInput.enc encNat := by
  obtain ⟨_, hprogram, rfl⟩ :=
    (forkCoverCount_polyTimeOracleProgram notion).exists_computableInPolyTimeWithOracle
      (answersBits_bitGraph adjacencyEncoding (scaledAdjacencyEdgeMixedPdim notion))
  exact hprogram

theorem forkCoverQueries_getD_connected (notion : EdgeMixedNotion) (s : CoverInput) (dummy : List (List Bool))
    {r j : Nat} (hr : r < ((forkCoverQueries notion) s).length)
    (hj : j < (((forkCoverQueries notion) s).getD r []).length) :
    (adjacencyGraph ((((forkCoverQueries notion) s).getD r []).getD j dummy)).Connected := by
  apply (forkCoverQueries_connected notion) s (((forkCoverQueries notion) s).getD r []) ?_
    ((((forkCoverQueries notion) s).getD r []).getD j dummy) ?_
  · rw [List.getD_eq_getElem _ _ hr]
    exact List.getElem_mem hr
  · rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj

/-- The oracle is constrained only on connected graph inputs. -/
def AnswersConnectedEdgeMixedPdimBits (notion : EdgeMixedNotion) (A : Set (List Bool)) : Prop :=
  ∀ G : List (List Bool), (adjacencyGraph G).Connected → ∀ i,
    encPair adjacencyEncoding encNat (G, i) ∈ A ↔ ((scaledAdjacencyEdgeMixedPdim notion) G).testBit i

/-- The same reduction remains correct when all answers on disconnected graphs are arbitrary. -/
theorem forkCoverCount_connected_polyTimeOracleProgram (notion : EdgeMixedNotion) :
    PolyTimeOracleProgram CoverInput.enc encNat (AnswersConnectedEdgeMixedPdimBits notion) (· = coverCount) := by
  classical
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow (scaledAdjacencyEdgeMixedPdim_mem_SharpP notion)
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
  have hqueries := hcert.preprocess' (polyTime_forkCoverQueries notion)
  refine ⟨fun s => (forkCoverDecode notion) s <$> (decode ((forkCoverQueries notion) s) <$> program ((forkCoverQueries notion) s)), ?_, ?_⟩
  · simpa only [OracleComp.interpret_map] using hqueries.map_with' (polyTime_forkCoverDecode notion)
  · intro A hA
    funext s
    simp only [OracleComp.interpret_map]
    change (forkCoverDecode notion) s (decodeBatch adjacencyEncoding p dummy ((forkCoverQueries notion) s)
      (OracleComp.interpret (m := Id) (languageOracle A) (program ((forkCoverQueries notion) s)))) = _
    rw [interpret_readBitsProgram]
    rw [decodeBatch_correct adjacencyEncoding p dummy (scaledAdjacencyEdgeMixedPdim notion) hp ((forkCoverQueries notion) s) A
      (fun r hr j hj i => hA _ ((forkCoverQueries_getD_connected notion) s dummy hr hj) i)]
    exact (forkCoverReduction_correct notion) s

end ProbMetricDimProof.Hardness
