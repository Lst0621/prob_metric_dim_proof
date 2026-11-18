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
  if validCoverInput s then
    (List.range (s.e + 1)).map fun r =>
      (List.range (forkProfileFactor notion * (s.v + s.e * (r + 1)))).map fun j =>
        forkAdjacencyTable (forkCoverQueryParameters s (r + 1) j)
  else []

def forkCoverDecode (notion : EdgeMixedNotion) (s : CoverInput)
    (answers : List (List Nat)) : Nat :=
  if validCoverInput s then (recoverForkVertexCover notion s.v s.e answers).num.toNat else 0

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
      simp [forkCoverQueries, h, forkAnswers, List.map_map, Function.comp_def,
        forkCoverQueryParameters_eq s h]
    simp [forkCoverDecode, h, hans, recoverForkVertexCover_forkAnswers, coverCount]
  · simp [forkCoverDecode, coverCount, h]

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
      (encList (encList adjacencyEncoding)) := by
  unfold forkCoverQueries
  apply polyTime_validCoverInput.ite
  · apply ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop)
    apply ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop)
    apply polyTime_forkAdjacencyTable.comp
    fun_prop
  · exact ComputableInPolyTime.const []

theorem polyTime_forkCoverDecode (notion : EdgeMixedNotion) :
    ComputableInPolyTime (fun p : CoverInput × List (List Nat) => forkCoverDecode notion p.1 p.2)
      (encPair CoverInput.enc (encList (encList encNat))) encNat := by
  unfold forkCoverDecode
  have hrec : ComputableInPolyTime (fun p : CoverInput × List (List Nat) =>
      recoverForkVertexCover notion p.1.v p.1.e p.2)
      (encPair CoverInput.enc (encList (encList encNat))) encRat :=
    (polyTime_recoverForkVertexCover notion).comp (g := fun p : CoverInput × List (List Nat) =>
      ((p.1.v, p.1.e), p.2)) (by fun_prop)
  fun_prop

theorem forkCoverQueries_connected (notion : EdgeMixedNotion) (s : CoverInput) :
    ∀ row ∈ forkCoverQueries notion s, ∀ G ∈ row, (adjacencyGraph G).Connected := by
  intro row hrow G hG
  by_cases h : validCoverInput s = true
  · simp only [forkCoverQueries, h, ↓reduceIte] at hrow
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hG
    rw [forkCoverQueryParameters_eq s h]
    exact forkQuery_connected (edgeListOfInput s h) (r + 1) j
  · simp [forkCoverQueries, h] at hrow

end ProbMetricDimProof.Hardness
