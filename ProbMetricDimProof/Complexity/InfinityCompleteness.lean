import ProbMetricDimProof.Complexity.InfinityMembership
import ProbMetricDimProof.Complexity.Completeness
import ProbMetricDimProof.Complexity.EdgeMixedCompleteness

set_option backward.isDefEq.respectTransparency false

/-! All three genuine infinity-aware graph functions are #P-complete.
Connected-query hardness transfers from the existing constructions unchanged. -/

namespace ProbMetricDimProof.Counting

open Turing.MultiTapeTM Cslib.Complexity
attribute [local instance] Classical.propDecidable

noncomputable def connectedScaledPdim (notion : PdimNotion) : List (List Bool) → Nat :=
  match notion with
  | .vertex => scaledAdjacencyPdim
  | .edge => scaledAdjacencyEdgePdim
  | .mixed => scaledAdjacencyMixedPdim

theorem scaledInfinityAdjacencyPdim_eq_connected (notion : PdimNotion)
    (A : List (List Bool)) (hc : (adjacencyGraph A).Connected) :
    scaledInfinityAdjacencyPdim notion A = connectedScaledPdim notion A := by
  apply Nat.cast_injective (R := Rat)
  have hh := factorial_mul_infinity_pdimClosedForm_adjacency notion A
  cases notion with
  | vertex =>
    change _ * pdimClosedForm _ (Graph.infinityVertexSystem _).Resolving = _ at hh
    rw [Graph.infinityVertexSystem_eq hc] at hh
    exact hh.symm.trans (factorial_mul_pdimClosedForm_adjacency A hc)
  | edge =>
    change _ * pdimClosedForm _ (Graph.infinityEdgeSystem _).Resolving = _ at hh
    rw [Graph.infinityEdgeSystem_eq hc] at hh
    exact hh.symm.trans (factorial_mul_edgeMixed_pdimClosedForm_adjacency .edge A hc)
  | mixed =>
    change _ * pdimClosedForm _ (Graph.infinityMixedSystem _).Resolving = _ at hh
    rw [Graph.infinityMixedSystem_eq hc] at hh
    exact hh.symm.trans (factorial_mul_edgeMixed_pdimClosedForm_adjacency .mixed A hc)

end ProbMetricDimProof.Counting

namespace ProbMetricDimProof.Hardness

open Turing.MultiTapeTM Cslib.Complexity ProbMetricDimProof.Counting

def AnswersConnectedInfinityPdimBits (notion : PdimNotion) (A : Set (List Bool)) : Prop :=
  ∀ G : List (List Bool), (adjacencyGraph G).Connected → ∀ i,
    encPair adjacencyEncoding encNat (G, i) ∈ A ↔ (scaledInfinityAdjacencyPdim notion G).testBit i

/-- The old connected-query programs also prove hardness of the infinity-aware function. -/
theorem scaledInfinityAdjacencyPdim_sharpPHard_connected (notion : PdimNotion)
    {α : Type} {enc : α ↪ List Bool} {f : α → Nat} (hf : f ∈ SharpP enc) :
    PolyTimeOracleProgram enc encNat (AnswersConnectedInfinityPdimBits notion) (· = f) := by
  cases notion with
  | vertex =>
    obtain ⟨program, hprogram, hcorrect⟩ := scaledAdjacencyPdim_sharpPHard_connected hf
    refine ⟨program, hprogram, fun A hA => hcorrect A ?_⟩
    intro G hc i
    have hh := hA G hc i
    rw [scaledInfinityAdjacencyPdim_eq_connected .vertex G hc] at hh
    exact hh
  | edge =>
    obtain ⟨program, hprogram, hcorrect⟩ := scaledAdjacencyEdgeMixedPdim_sharpPHard_connected .edge hf
    refine ⟨program, hprogram, fun A hA => hcorrect A ?_⟩
    intro G hc i
    have hh := hA G hc i
    rw [scaledInfinityAdjacencyPdim_eq_connected .edge G hc] at hh
    exact hh
  | mixed =>
    obtain ⟨program, hprogram, hcorrect⟩ := scaledAdjacencyEdgeMixedPdim_sharpPHard_connected .mixed hf
    refine ⟨program, hprogram, fun A hA => hcorrect A ?_⟩
    intro G hc i
    have hh := hA G hc i
    rw [scaledInfinityAdjacencyPdim_eq_connected .mixed G hc] at hh
    exact hh

theorem scaledInfinityAdjacencyPdim_sharpPHard (notion : PdimNotion)
    {α : Type} {enc : α ↪ List Bool} {f : α → Nat} (hf : f ∈ SharpP enc) :
    ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding (scaledInfinityAdjacencyPdim notion))
      f enc encNat := by
  have hA : AnswersConnectedInfinityPdimBits notion
      (bitGraph adjacencyEncoding (scaledInfinityAdjacencyPdim notion)) :=
    fun G _ i => answersBits_bitGraph adjacencyEncoding (scaledInfinityAdjacencyPdim notion) G i
  obtain ⟨_, hprogram, rfl⟩ :=
    (scaledInfinityAdjacencyPdim_sharpPHard_connected notion hf).exists_computableInPolyTimeWithOracle hA
  exact hprogram

theorem scaledInfinityAdjacencyPdim_sharpPComplete (notion : PdimNotion) :
    scaledInfinityAdjacencyPdim notion ∈ SharpP adjacencyEncoding ∧
      ∀ (α : Type) (enc : α ↪ List Bool) (f : α → Nat), f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle
          (bitGraph adjacencyEncoding (scaledInfinityAdjacencyPdim notion)) f enc encNat :=
  ⟨scaledInfinityAdjacencyPdim_mem_SharpP notion,
    fun _ _ _ hf => scaledInfinityAdjacencyPdim_sharpPHard notion hf⟩

theorem scaledInfinityVertexPdim_sharpPComplete :
    scaledInfinityVertexPdim ∈ SharpP adjacencyEncoding ∧
      ∀ (α : Type) (enc : α ↪ List Bool) (f : α → Nat), f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding scaledInfinityVertexPdim) f enc encNat :=
  scaledInfinityAdjacencyPdim_sharpPComplete .vertex

theorem scaledInfinityEdgePdim_sharpPComplete :
    scaledInfinityEdgePdim ∈ SharpP adjacencyEncoding ∧
      ∀ (α : Type) (enc : α ↪ List Bool) (f : α → Nat), f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding scaledInfinityEdgePdim) f enc encNat :=
  scaledInfinityAdjacencyPdim_sharpPComplete .edge

theorem scaledInfinityMixedPdim_sharpPComplete :
    scaledInfinityMixedPdim ∈ SharpP adjacencyEncoding ∧
      ∀ (α : Type) (enc : α ↪ List Bool) (f : α → Nat), f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding scaledInfinityMixedPdim) f enc encNat :=
  scaledInfinityAdjacencyPdim_sharpPComplete .mixed

end ProbMetricDimProof.Hardness
