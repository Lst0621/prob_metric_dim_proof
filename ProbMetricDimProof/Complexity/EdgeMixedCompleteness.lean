import ProbMetricDimProof.Complexity.PermanentCoverReduction
import ProbMetricDimProof.Complexity.ForkOracleReduction

/-!
# #P-completeness of factorial-scaled edge and mixed graph means

Completeness uses polynomial-time Turing reductions through the bit graph of
the natural-valued oracle. Hardness already holds for connected query graphs.
-/

namespace ProbMetricDimProof.Hardness

open Cslib.Complexity Turing.MultiTapeTM ProbMetricDimProof.Counting

theorem scaledAdjacencyEdgeMixedPdim_sharpPHard (notion : EdgeMixedNotion)
    {α : Type} {enc : α ↪ List Bool} {f : α → Nat} (hf : f ∈ SharpP enc) :
    ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding (scaledAdjacencyEdgeMixedPdim notion))
      f enc encNat := by
  obtain ⟨r, post, hr, hpost, heq⟩ := coverCount_sharpPMetricHard enc f hf
  have hcover := (forkCoverCount_computableInPolyTimeWithOracle notion).preprocess hr
  have hresult := hcover.map_with (g := fun a value => post (a, value)) hpost
  have hf_eq : (fun a => post (a, coverCount (r a))) = f :=
    funext fun a => (heq a).symm
  simpa only [hf_eq] using hresult

theorem scaledAdjacencyEdgeMixedPdim_sharpPHard_connected (notion : EdgeMixedNotion)
    {α : Type} {enc : α ↪ List Bool} {f : α → Nat} (hf : f ∈ SharpP enc) :
    PolyTimeOracleProgram enc encNat (AnswersConnectedEdgeMixedPdimBits notion) (· = f) := by
  obtain ⟨r, post, hr, hpost, heq⟩ := coverCount_sharpPMetricHard enc f hf
  obtain ⟨program, hprogram, hcorrect⟩ := forkCoverCount_connected_polyTimeOracleProgram notion
  have hqueries := hprogram.preprocess' hr
  refine ⟨fun a => (fun value => post (a, value)) <$> program (r a), ?_, ?_⟩
  · simpa only [Cslib.OracleComp.interpret_map] using hqueries.map_with' hpost
  · intro A hA
    funext a
    rw [Cslib.OracleComp.interpret_map, congrFun (hcorrect A hA) (r a)]
    exact (heq a).symm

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
