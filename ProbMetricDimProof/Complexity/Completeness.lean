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

/-- Every #P function is computable in polynomial time with the scaled graph-pdim bit oracle. -/
theorem scaledAdjacencyPdim_sharpPHard {α : Type} {enc : α ↪ List Bool} {f : α → Nat}
    (hf : f ∈ SharpP enc) :
    ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding scaledAdjacencyPdim) f enc encNat := by
  obtain ⟨r, post, hr, hpost, heq⟩ := coverCount_sharpPMetricHard enc f hf
  have hcover := coverCount_computableInPolyTimeWithOracle.preprocess hr
  have hresult := hcover.map_with (g := fun a value => post (a, value)) hpost
  have hf_eq : (fun a => post (a, coverCount (r a))) = f :=
    funext fun a => (heq a).symm
  simpa only [hf_eq] using hresult

/-- Hardness already holds with an oracle specified only on connected graph inputs. -/
theorem scaledAdjacencyPdim_sharpPHard_connected {α : Type} {enc : α ↪ List Bool} {f : α → Nat}
    (hf : f ∈ SharpP enc) :
    PolyTimeOracleProgram enc encNat AnswersConnectedPdimBits (· = f) := by
  obtain ⟨r, post, hr, hpost, heq⟩ := coverCount_sharpPMetricHard enc f hf
  obtain ⟨program, hprogram, hcorrect⟩ := coverCount_connected_polyTimeOracleProgram
  have hqueries := hprogram.preprocess' hr
  refine ⟨fun a => (fun value => post (a, value)) <$> program (r a), ?_, ?_⟩
  · simpa only [Cslib.OracleComp.interpret_map] using hqueries.map_with' hpost
  · intro A hA
    funext a
    rw [Cslib.OracleComp.interpret_map, congrFun (hcorrect A hA) (r a)]
    exact (heq a).symm

/-- #P membership together with hardness under CSLib's polynomial-time bit-oracle reductions. -/
theorem scaledAdjacencyPdim_sharpPComplete :
    scaledAdjacencyPdim ∈ SharpP adjacencyEncoding ∧
      ∀ (α : Type) (enc : α ↪ List Bool) (f : α → Nat), f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding scaledAdjacencyPdim)
          f enc encNat :=
  ⟨scaledAdjacencyPdim_mem_SharpP, fun _ _ _ hf => scaledAdjacencyPdim_sharpPHard hf⟩

end ProbMetricDimProof.Hardness
