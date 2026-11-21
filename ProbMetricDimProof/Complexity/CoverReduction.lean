import ProbMetricDimProof.Complexity.GadgetQuery

/-!
# Edge-list inputs and rows of graph-pdim queries

An edge-list input names a source graph by vertex and edge counts and endpoint arrays. For a valid
input and an edge multiplicity `r`, one row of encoded gadget queries indexed by the landmark offset
`j` determines the whole cover-constraint profile of the repeated edge list. The query generator
has a machine-based time certificate, and every query graph is connected.
`Complexity.OracleReduction` applies this to the conflict graph of a 0/1 matrix.
-/

namespace ProbMetricDimProof.Hardness

open Turing.MultiTapeTM ProbMetricDimProof.Counting

structure CoverInput where
  v : Nat
  e : Nat
  src : List Nat
  dst : List Nat

namespace CoverInput

enc_structure enc : CoverInput where
  v : encUnary,
  e : encUnary,
  src : (encList encUnary),
  dst : (encList encUnary)

end CoverInput

open scoped CoverInput GadgetParameters

def validCoverInput (s : CoverInput) : Bool :=
  (List.range s.e).all fun g =>
    decide (s.src.getD g 0 < s.v ∧ s.dst.getD g 0 < s.v ∧
      s.src.getD g 0 ≠ s.dst.getD g 0)

theorem validCoverInput_spec (s : CoverInput) : validCoverInput s = true ↔
    ∀ g : Fin s.e, s.src.getD g.val 0 < s.v ∧ s.dst.getD g.val 0 < s.v ∧
      s.src.getD g.val 0 ≠ s.dst.getD g.val 0 := by
  simp only [validCoverInput, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  constructor
  · intro h g
    exact h g.val g.isLt
  · intro h g hg
    exact h ⟨g, hg⟩

def edgeListOfInput (s : CoverInput) (h : validCoverInput s = true) :
    EdgeList (Fin s.v) (Fin s.e) where
  src g := ⟨s.src.getD g.val 0, (validCoverInput_spec s).mp h g |>.1⟩
  dst g := ⟨s.dst.getD g.val 0, (validCoverInput_spec s).mp h g |>.2.1⟩
  src_ne_dst g hh := ((validCoverInput_spec s).mp h g).2.2 (congrArg Fin.val hh)

/-- Normalize endpoint arrays to the declared edge count. -/
def coverQueryParameters (s : CoverInput) (r j : Nat) : GadgetParameters where
  v := s.v
  e := s.e
  r := r
  m := landmarkBase s.v s.e r + j
  src := (List.range s.e).map fun g => s.src.getD g 0
  dst := (List.range s.e).map fun g => s.dst.getD g 0

theorem coverQueryParameters_eq (s : CoverInput) (h : validCoverInput s = true)
    (r j : Nat) :
    coverQueryParameters s r j = queryParameters (edgeListOfInput s h) r j := by
  simp only [coverQueryParameters, queryParameters, map_range_eq_ofFn, edgeListOfInput]

/-- One row of queries for edge multiplicity `r`, indexed by the landmark offset `j`. -/
def profileQueryRow (size : CoverInput → Nat → Nat)
    (query : CoverInput → Nat → Nat → List (List Bool)) (s : CoverInput) (r : Nat) :
    List (List (List Bool)) :=
  (List.range (size s r)).map (query s r)

/-- The vertex-gadget row: `v + er` queries recover the profile on `v + er` coupons. -/
def coverProfileRow (s : CoverInput) (r : Nat) : List (List (List Bool)) :=
  profileQueryRow (fun t r => t.v + t.e * r)
    (fun t r j => gadgetAdjacencyTable (coverQueryParameters t r j)) s r

theorem coverProfileRow_answers (s : CoverInput) (h : validCoverInput s = true) (r : Nat) :
    (coverProfileRow s r).map scaledAdjacencyPdim = gadgetAnswers (edgeListOfInput s h) r := by
  simp [coverProfileRow, profileQueryRow, gadgetAnswers, coverQueryParameters_eq s h]

theorem coverProfileRow_connected (s : CoverInput) (h : validCoverInput s = true) (r : Nat) :
    ∀ G ∈ coverProfileRow s r, (adjacencyGraph G).Connected := by
  intro G hG
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hG
  change (adjacencyGraph (gadgetAdjacencyTable (coverQueryParameters s r j))).Connected
  rw [coverQueryParameters_eq s h]
  exact gadgetQuery_connected (edgeListOfInput s h) r j

@[fun_prop]
theorem polyTime_coverQueryParameters :
    ComputableInPolyTime (fun p : CoverInput × (Nat × Nat) =>
      coverQueryParameters p.1 p.2.1 p.2.2)
      (encPair CoverInput.enc (encPair encUnary encUnary)) GadgetParameters.enc := by
  unfold coverQueryParameters landmarkBase
  fun_prop

theorem polyTime_profileQueryRow {size : CoverInput → Nat → Nat}
    {query : CoverInput → Nat → Nat → List (List Bool)}
    (hsize : ComputableInPolyTime (fun p : CoverInput × Nat => size p.1 p.2)
      (encPair CoverInput.enc encUnary) encUnary)
    (hquery : ComputableInPolyTime (fun p : CoverInput × (Nat × Nat) => query p.1 p.2.1 p.2.2)
      (encPair CoverInput.enc (encPair encUnary encUnary)) adjacencyEncoding) :
    ComputableInPolyTime (fun p : CoverInput × Nat => profileQueryRow size query p.1 p.2)
      (encPair CoverInput.enc encUnary) (encList adjacencyEncoding) := by
  unfold profileQueryRow
  apply ComputableInPolyTime.mapWithInput (encA := encUnary)
  · exact ComputableInPolyTime.unary_range' hsize
  · exact hquery.comp (g := fun p : (CoverInput × Nat) × Nat => (p.1.1, (p.1.2, p.2)))
      (by fun_prop)

/-- Polynomial-time construction of the dense query tables. -/
theorem polyTime_coverProfileRow :
    ComputableInPolyTime (fun p : CoverInput × Nat => coverProfileRow p.1 p.2)
      (encPair CoverInput.enc encUnary) (encList adjacencyEncoding) :=
  polyTime_profileQueryRow (by fun_prop)
    (polyTime_gadgetAdjacencyTable.comp polyTime_coverQueryParameters)

end ProbMetricDimProof.Hardness
