import ProbMetricDimProof.Complexity.ForkQuery
import ProbMetricDimProof.Complexity.CoverReduction

set_option backward.isDefEq.respectTransparency false

/-! Polynomial-time reductions from vertex-cover counting to edge and mixed means. -/

namespace ProbMetricDimProof.Hardness

open Turing.MultiTapeTM ProbMetricDimProof.Counting
open scoped CoverInput GadgetParameters

def forkCoverQueryParameters (s : CoverInput) (r j : Nat) : GadgetParameters :=
  { coverQueryParameters s r j with m := j }

def forkCoverQueries (notion : EdgeMixedNotion) (s : CoverInput) :
    List (List (List (List Bool))) :=
  coverQueryBatch (fun t r => forkProfileFactor notion * (t.v + t.e * r))
    (fun t r j => forkAdjacencyTable (forkCoverQueryParameters t r j)) s

def forkCoverDecode (notion : EdgeMixedNotion) (s : CoverInput)
    (answers : List (List Nat)) : Nat :=
  decodeCoverBatch (recoverForkVertexCover notion) s answers

theorem forkCoverQueryParameters_eq (s : CoverInput) (h : validCoverInput s = true)
    (r j : Nat) :
    forkCoverQueryParameters s r j = forkQueryParameters (edgeListOfInput s h) r j := by
  rw [forkCoverQueryParameters, forkQueryParameters, coverQueryParameters_eq s h]

theorem forkCoverReduction_correct (notion : EdgeMixedNotion) (s : CoverInput) :
    forkCoverDecode notion s
      ((forkCoverQueries notion s).map (List.map (scaledAdjacencyEdgeMixedPdim notion))) =
        coverCount s := by
  by_cases h : validCoverInput s = true
  · have hans : (forkCoverQueries notion s).map (List.map (scaledAdjacencyEdgeMixedPdim notion)) =
        forkAnswers notion (edgeListOfInput s h) := by
      simp [forkCoverQueries, coverQueryBatch, h, forkAnswers, List.map_map, Function.comp_def,
        forkCoverQueryParameters_eq s h]
    simp [forkCoverDecode, decodeCoverBatch, h, hans, recoverForkVertexCover_forkAnswers, coverCount]
  · simp [forkCoverDecode, decodeCoverBatch, coverCount, h]

@[fun_prop] theorem polyTime_forkCoverQueryParameters :
    ComputableInPolyTime (fun p : CoverInput × (Nat × Nat) =>
      forkCoverQueryParameters p.1 p.2.1 p.2.2)
      (encPair CoverInput.enc (encPair encUnary encUnary)) GadgetParameters.enc := by
  unfold forkCoverQueryParameters coverQueryParameters landmarkBase
  fun_prop

@[fun_prop] theorem polyTime_forkCoverQueryParameters' {X : Type} {enc : X ↪ List Bool}
    {s : X → CoverInput} {r j : X → Nat}
    (hs : ComputableInPolyTime s enc CoverInput.enc)
    (hr : ComputableInPolyTime r enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => forkCoverQueryParameters (s x) (r x) (j x))
      enc GadgetParameters.enc :=
  polyTime_forkCoverQueryParameters.comp (g := fun x => (s x, (r x, j x)))
    (hs.prod (hr.prod hj))

theorem polyTime_forkCoverQueries (notion : EdgeMixedNotion) :
    ComputableInPolyTime (forkCoverQueries notion) CoverInput.enc
      (encList (encList adjacencyEncoding)) :=
  polyTime_coverQueryBatch (size := fun s r => forkProfileFactor notion * (s.v + s.e * r))
    (by fun_prop) (polyTime_forkAdjacencyTable.comp polyTime_forkCoverQueryParameters)

theorem polyTime_forkCoverDecode (notion : EdgeMixedNotion) :
    ComputableInPolyTime (fun p : CoverInput × List (List Nat) => forkCoverDecode notion p.1 p.2)
      (encPair CoverInput.enc (encList (encList encNat))) encNat :=
  polyTime_decodeCoverBatch (polyTime_recoverForkVertexCover notion)

theorem forkCoverQueries_connected (notion : EdgeMixedNotion) (s : CoverInput) :
    ∀ row ∈ forkCoverQueries notion s, ∀ G ∈ row, (adjacencyGraph G).Connected := by
  apply coverQueryBatch_connected
  intro h r _ j _
  rw [forkCoverQueryParameters_eq s h]
  exact forkQuery_connected (edgeListOfInput s h) (r + 1) j

end ProbMetricDimProof.Hardness
