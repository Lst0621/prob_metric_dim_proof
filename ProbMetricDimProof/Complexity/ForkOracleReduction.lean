import ProbMetricDimProof.Complexity.OracleReduction
import ProbMetricDimProof.Complexity.ForkCoverReduction

/-! Strict polynomial-time bit-oracle reductions for edge and mixed means. -/

namespace ProbMetricDimProof.Hardness

open Cslib.Complexity Turing.MultiTapeTM
open ProbMetricDimProof.Counting

theorem forkCoverQueries_getD_connected (notion : EdgeMixedNotion) (s : CoverInput) (dummy : List (List Bool))
    {r j : Nat} (hr : r < ((forkCoverQueries notion) s).length)
    (hj : j < (((forkCoverQueries notion) s).getD r []).length) :
    (adjacencyGraph ((((forkCoverQueries notion) s).getD r []).getD j dummy)).Connected :=
  connected_batch_entry (forkCoverQueries_connected notion s) dummy hr hj

/-- The oracle is constrained only on connected graph inputs. -/
def AnswersConnectedEdgeMixedPdimBits (notion : EdgeMixedNotion) (A : Set (List Bool)) : Prop :=
  AnswersConnectedGraphBits (scaledAdjacencyEdgeMixedPdim notion) A

/-- The reduction is correct with arbitrary replies on disconnected graphs. -/
theorem forkCoverCount_connected_polyTimeOracleProgram (notion : EdgeMixedNotion) :
    PolyTimeOracleProgram CoverInput.enc encNat (AnswersConnectedEdgeMixedPdimBits notion) (· = coverCount) :=
  coverCount_connected_polyTimeOracleProgram_of (scaledAdjacencyEdgeMixedPdim_mem_SharpP notion)
    (polyTime_forkCoverQueries notion) (polyTime_forkCoverDecode notion)
    (forkCoverReduction_correct notion) (forkCoverQueries_connected notion)

/-- A uniform machine-based Turing reduction, with correctness for every bit-answering oracle. -/
theorem forkCoverCount_polyTimeOracleProgram (notion : EdgeMixedNotion) :
    PolyTimeOracleProgram CoverInput.enc encNat
      (AnswersBits adjacencyEncoding (scaledAdjacencyEdgeMixedPdim notion)) (· = coverCount) :=
  coverCount_polyTimeOracleProgram_of_connected (forkCoverCount_connected_polyTimeOracleProgram notion)

/-- The standard bit-graph formulation: `#VertexCover` is in `FP^(scaled graph pdim)`. -/
theorem forkCoverCount_computableInPolyTimeWithOracle (notion : EdgeMixedNotion) :
    ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding (scaledAdjacencyEdgeMixedPdim notion))
      coverCount CoverInput.enc encNat :=
  computableInPolyTimeWithGraphOracle (forkCoverCount_connected_polyTimeOracleProgram notion)

end ProbMetricDimProof.Hardness
