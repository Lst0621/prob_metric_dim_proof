import ProbMetricDimProof.Complexity.ForkQuery
import ProbMetricDimProof.Complexity.CoverReduction

set_option backward.isDefEq.respectTransparency false

/-! Rows of fork-gadget queries recovering the cover-constraint profile for edge and mixed means. -/

namespace ProbMetricDimProof.Hardness

open Turing.MultiTapeTM ProbMetricDimProof.Counting
open scoped CoverInput GadgetParameters

def forkCoverQueryParameters (s : CoverInput) (r j : Nat) : GadgetParameters :=
  { coverQueryParameters s r j with m := j }

/-- One row of fork queries for edge multiplicity `r`; mixed queries use twice as many offsets. -/
def forkProfileRow (notion : EdgeMixedNotion) (s : CoverInput) (r : Nat) :
    List (List (List Bool)) :=
  profileQueryRow (fun t r => forkProfileFactor notion * (t.v + t.e * r))
    (fun t r j => forkAdjacencyTable (forkCoverQueryParameters t r j)) s r

theorem forkCoverQueryParameters_eq (s : CoverInput) (h : validCoverInput s = true)
    (r j : Nat) :
    forkCoverQueryParameters s r j = forkQueryParameters (edgeListOfInput s h) r j := by
  rw [forkCoverQueryParameters, forkQueryParameters, coverQueryParameters_eq s h]

theorem forkProfileRow_answers (notion : EdgeMixedNotion) (s : CoverInput)
    (h : validCoverInput s = true) (r : Nat) :
    (forkProfileRow notion s r).map (scaledAdjacencyEdgeMixedPdim notion) =
      forkAnswers notion (edgeListOfInput s h) r := by
  simp [forkProfileRow, profileQueryRow, forkAnswers, forkCoverQueryParameters_eq s h]

theorem forkProfileRow_connected (notion : EdgeMixedNotion) (s : CoverInput)
    (h : validCoverInput s = true) (r : Nat) :
    ∀ G ∈ forkProfileRow notion s r, (adjacencyGraph G).Connected := by
  intro G hG
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hG
  change (adjacencyGraph (forkAdjacencyTable (forkCoverQueryParameters s r j))).Connected
  rw [forkCoverQueryParameters_eq s h]
  exact forkQuery_connected (edgeListOfInput s h) r j

@[fun_prop] theorem polyTime_forkCoverQueryParameters :
    ComputableInPolyTime (fun p : CoverInput × (Nat × Nat) =>
      forkCoverQueryParameters p.1 p.2.1 p.2.2)
      (encProd CoverInput.enc (encProd encUnary encUnary)) GadgetParameters.enc := by
  unfold forkCoverQueryParameters coverQueryParameters landmarkBase
  fun_prop

theorem polyTime_forkProfileRow (notion : EdgeMixedNotion) :
    ComputableInPolyTime (fun p : CoverInput × Nat => forkProfileRow notion p.1 p.2)
      (encProd CoverInput.enc encUnary) (encList adjacencyEncoding) :=
  polyTime_profileQueryRow (by fun_prop)
    (polyTime_forkAdjacencyTable.comp polyTime_forkCoverQueryParameters)

end ProbMetricDimProof.Hardness
