import ProbMetricDimProof.Complexity.Completeness
import ProbMetricDimProof.Complexity.ForkOracleReduction

/-!
# #P-completeness of factorial-scaled edge and mixed graph means

Completeness uses polynomial-time Turing reductions through the bit graph of
the natural-valued oracle. Hardness already holds for connected query graphs.
-/

namespace ProbMetricDimProof.Hardness

open Cslib.Complexity Turing.MultiTapeTM ProbMetricDimProof.Counting

theorem scaledAdjacencyEdgeMixedPdim_sharpPHard_connected (notion : EdgeMixedNotion)
    {α : Type} {enc : α ↪ List Bool} {f : α → Nat} (hf : f ∈ SharpP enc) :
    PolyTimeOracleProgram enc encNat (AnswersConnectedEdgeMixedPdimBits notion) (· = f) :=
  sharpPHard_of_coverCountOracleProgram hf (forkCoverCount_connected_polyTimeOracleProgram notion)

theorem scaledAdjacencyEdgeMixedPdim_sharpPHard (notion : EdgeMixedNotion)
    {α : Type} {enc : α ↪ List Bool} {f : α → Nat} (hf : f ∈ SharpP enc) :
    ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding (scaledAdjacencyEdgeMixedPdim notion))
      f enc encNat :=
  computableInPolyTimeWithGraphOracle (scaledAdjacencyEdgeMixedPdim_sharpPHard_connected notion hf)

theorem scaledAdjacencyEdgeMixedPdim_sharpPComplete (notion : EdgeMixedNotion) :
    scaledAdjacencyEdgeMixedPdim notion ∈ SharpP adjacencyEncoding ∧
      ∀ (α : Type) (enc : α ↪ List Bool) (f : α → Nat), f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle
          (bitGraph adjacencyEncoding (scaledAdjacencyEdgeMixedPdim notion)) f enc encNat :=
  ⟨scaledAdjacencyEdgeMixedPdim_mem_SharpP notion,
    fun _ _ _ hf => scaledAdjacencyEdgeMixedPdim_sharpPHard notion hf⟩

theorem scaledAdjacencyEdgePdim_sharpPComplete :
    scaledAdjacencyEdgePdim ∈ SharpP adjacencyEncoding ∧
      ∀ (α : Type) (enc : α ↪ List Bool) (f : α → Nat), f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding scaledAdjacencyEdgePdim)
          f enc encNat :=
  scaledAdjacencyEdgeMixedPdim_sharpPComplete .edge

theorem scaledAdjacencyMixedPdim_sharpPComplete :
    scaledAdjacencyMixedPdim ∈ SharpP adjacencyEncoding ∧
      ∀ (α : Type) (enc : α ↪ List Bool) (f : α → Nat), f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding scaledAdjacencyMixedPdim)
          f enc encNat :=
  scaledAdjacencyEdgeMixedPdim_sharpPComplete .mixed

end ProbMetricDimProof.Hardness
