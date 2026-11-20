import ProbMetricDimProof.Complexity.PermanentCoverReduction
import ProbMetricDimProof.Complexity.OracleReduction

/-!
# #P-completeness of the factorial-scaled graph-pdim function

Every #P function has a polynomial-time metric reduction to the permanent,
then to vertex-cover counting. The verified bit-oracle reduction computes the
cover count from scaled graph-pdim queries. The conclusion below explicitly
uses Turing reductions; no parsimonious or single-query hardness is claimed.
-/

namespace ProbMetricDimProof.Hardness

open Cslib.Complexity Turing.MultiTapeTM
open ProbMetricDimProof.Counting

/-- Compose the permanent-to-cover reduction with a certified cover oracle program. -/
theorem sharpPHard_of_coverCountOracleProgram {α : Type} {enc : α ↪ List Bool} {f : α → Nat}
    {Admissible : Set (List Bool) → Prop} (hf : f ∈ SharpP enc)
    (h : PolyTimeOracleProgram CoverInput.enc encNat Admissible (· = coverCount)) :
    PolyTimeOracleProgram enc encNat Admissible (· = f) := by
  obtain ⟨r, post, hr, hpost, heq⟩ := coverCount_sharpPMetricHard enc f hf
  obtain ⟨program, hprogram, hcorrect⟩ := h
  refine ⟨fun a => (fun value => post (a, value)) <$> program (r a), ?_, ?_⟩
  · simpa only [Cslib.OracleComp.interpret_map] using (hprogram.preprocess' hr).map_with' hpost
  · intro A hA
    funext a
    rw [Cslib.OracleComp.interpret_map, congrFun (hcorrect A hA) (r a)]
    exact (heq a).symm

/-- Hardness already holds with an oracle specified only on connected graph inputs. -/
theorem scaledAdjacencyPdim_sharpPHard_connected {α : Type} {enc : α ↪ List Bool} {f : α → Nat}
    (hf : f ∈ SharpP enc) :
    PolyTimeOracleProgram enc encNat AnswersConnectedPdimBits (· = f) :=
  sharpPHard_of_coverCountOracleProgram hf coverCount_connected_polyTimeOracleProgram

theorem scaledAdjacencyPdim_sharpPHard {α : Type} {enc : α ↪ List Bool} {f : α → Nat}
    (hf : f ∈ SharpP enc) :
    ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding scaledAdjacencyPdim) f enc encNat :=
  computableInPolyTimeWithGraphOracle (scaledAdjacencyPdim_sharpPHard_connected hf)

/-- #P membership together with hardness under CSLib's polynomial-time bit-oracle reductions. -/
theorem scaledAdjacencyPdim_sharpPComplete :
    scaledAdjacencyPdim ∈ SharpP adjacencyEncoding ∧
      ∀ (α : Type) (enc : α ↪ List Bool) (f : α → Nat), f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding scaledAdjacencyPdim)
          f enc encNat :=
  ⟨scaledAdjacencyPdim_mem_SharpP, fun _ _ _ hf => scaledAdjacencyPdim_sharpPHard hf⟩

end ProbMetricDimProof.Hardness
