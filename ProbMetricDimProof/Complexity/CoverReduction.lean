import ProbMetricDimProof.Complexity.GadgetQuery

/-!
# A uniform reduction from vertex-cover counting to the graph-pdim oracle

The query generator and answer decoder are certified polynomial-time machines
on explicit encodings. Their composition with `scaledAdjacencyPdim` is proved
equal to the vertex-cover count on every input. Invalid endpoints or loops
return zero and issue no queries. `Complexity.PermanentCoverReduction` proves
source hardness, `Complexity.OracleReduction` supplies strict bit-oracle
composition, and `Complexity.Completeness` gives the final theorem.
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

def coverCount (s : CoverInput) : Nat :=
  if h : validCoverInput s = true then (edgeListOfInput s h).vertexCoverCount else 0

/-- Normalize endpoint arrays to the declared edge count. -/
def coverQueryParameters (s : CoverInput) (r j : Nat) : GadgetParameters where
  v := s.v
  e := s.e
  r := r
  m := landmarkBase s.v s.e + j
  src := (List.range s.e).map fun g => s.src.getD g 0
  dst := (List.range s.e).map fun g => s.dst.getD g 0

/-- Generate one row of queries for each source-edge multiplicity. -/
def coverQueryBatch (size : CoverInput → Nat → Nat)
    (query : CoverInput → Nat → Nat → List (List Bool)) (s : CoverInput) :
    List (List (List (List Bool))) :=
  if validCoverInput s then
    (List.range (s.e + 1)).map fun r =>
      (List.range (size s (r + 1))).map fun j => query s (r + 1) j
  else []

/-- Decode binary oracle answers to a natural count, returning zero for invalid source inputs. -/
def decodeCoverBatch (recover : Nat → Nat → List (List Nat) → Rat)
    (s : CoverInput) (answers : List (List Nat)) : Nat :=
  if validCoverInput s then (recover s.v s.e answers).num.toNat else 0

/-- Nonadaptive graph queries, grouped by edge multiplicity. -/
def coverQueries (s : CoverInput) : List (List (List (List Bool))) :=
  coverQueryBatch (fun t r => t.v + t.e * r)
    (fun t r j => gadgetAdjacencyTable (coverQueryParameters t r j)) s

def coverDecode (s : CoverInput) (answers : List (List Nat)) : Nat :=
  decodeCoverBatch recoverVertexCover s answers

theorem coverQueryParameters_eq (s : CoverInput) (h : validCoverInput s = true)
    (r j : Nat) :
    coverQueryParameters s r j = queryParameters (edgeListOfInput s h) r j := by
  simp only [coverQueryParameters, queryParameters, map_range_eq_ofFn, edgeListOfInput]

/-- End-to-end correctness for the actual graph oracle, including invalid and empty inputs. -/
theorem coverReduction_correct (s : CoverInput) :
    coverDecode s ((coverQueries s).map (List.map scaledAdjacencyPdim)) = coverCount s := by
  by_cases h : validCoverInput s = true
  · have hans : (coverQueries s).map (List.map scaledAdjacencyPdim) =
        gadgetAnswers (edgeListOfInput s h) := by
      simp [coverQueries, coverQueryBatch, h, gadgetAnswers, List.map_map, Function.comp_def,
        coverQueryParameters_eq s h]
    simp [coverDecode, decodeCoverBatch, h, hans, recoverVertexCover_gadgetAnswers, coverCount]
  · simp [coverDecode, decodeCoverBatch, coverCount, h]

@[fun_prop]
theorem polyTime_validCoverInput :
    ComputableInPolyTime validCoverInput CoverInput.enc encBool := by
  unfold validCoverInput
  fun_prop

@[fun_prop]
theorem polyTime_coverQueryParameters :
    ComputableInPolyTime (fun p : CoverInput × (Nat × Nat) =>
      coverQueryParameters p.1 p.2.1 p.2.2)
      (encPair CoverInput.enc (encPair encUnary encUnary)) GadgetParameters.enc := by
  unfold coverQueryParameters landmarkBase
  fun_prop

@[fun_prop]
theorem polyTime_coverQueryParameters' {X : Type} {enc : X ↪ List Bool}
    {s : X → CoverInput} {r j : X → Nat}
    (hs : ComputableInPolyTime s enc CoverInput.enc)
    (hr : ComputableInPolyTime r enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => coverQueryParameters (s x) (r x) (j x))
      enc GadgetParameters.enc :=
  polyTime_coverQueryParameters.comp (g := fun x => (s x, (r x, j x)))
    (hs.prod (hr.prod hj))

theorem polyTime_coverQueryBatch {size : CoverInput → Nat → Nat}
    {query : CoverInput → Nat → Nat → List (List Bool)}
    (hsize : ComputableInPolyTime (fun p : CoverInput × Nat => size p.1 p.2)
      (encPair CoverInput.enc encUnary) encUnary)
    (hquery : ComputableInPolyTime (fun p : CoverInput × (Nat × Nat) => query p.1 p.2.1 p.2.2)
      (encPair CoverInput.enc (encPair encUnary encUnary)) adjacencyEncoding) :
    ComputableInPolyTime (coverQueryBatch size query) CoverInput.enc
      (encList (encList adjacencyEncoding)) := by
  unfold coverQueryBatch
  apply polyTime_validCoverInput.ite
  · apply ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop)
    apply ComputableInPolyTime.mapWithInput (encA := encUnary)
    · apply ComputableInPolyTime.unary_range'
      exact hsize.comp (g := fun p : CoverInput × Nat => (p.1, p.2 + 1)) (by fun_prop)
    · exact hquery.comp (g := fun p : (CoverInput × Nat) × Nat => (p.1.1, (p.1.2 + 1, p.2)))
        (by fun_prop)
  · exact ComputableInPolyTime.const []

theorem polyTime_decodeCoverBatch {recover : Nat → Nat → List (List Nat) → Rat}
    (h : ComputableInPolyTime (fun p : (Nat × Nat) × List (List Nat) => recover p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encList encNat))) encRat) :
    ComputableInPolyTime (fun p : CoverInput × List (List Nat) => decodeCoverBatch recover p.1 p.2)
      (encPair CoverInput.enc (encList (encList encNat))) encNat := by
  unfold decodeCoverBatch
  have hrec : ComputableInPolyTime (fun p : CoverInput × List (List Nat) => recover p.1.v p.1.e p.2)
      (encPair CoverInput.enc (encList (encList encNat))) encRat :=
    h.comp (g := fun p : CoverInput × List (List Nat) => ((p.1.v, p.1.e), p.2)) (by fun_prop)
  exact (polyTime_validCoverInput.comp (ComputableInPolyTime.fst _ _)).ite
    (ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.rat_num.comp hrec))
    (ComputableInPolyTime.const 0)

theorem coverQueryBatch_connected {size : CoverInput → Nat → Nat}
    {query : CoverInput → Nat → Nat → List (List Bool)} (s : CoverInput)
    (hquery : validCoverInput s = true → ∀ r < s.e + 1, ∀ j < size s (r + 1),
      (adjacencyGraph (query s (r + 1) j)).Connected) :
    ∀ row ∈ coverQueryBatch size query s, ∀ G ∈ row, (adjacencyGraph G).Connected := by
  intro row hrow G hG
  by_cases h : validCoverInput s = true
  · simp only [coverQueryBatch, h, ↓reduceIte] at hrow
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hG
    exact hquery h r (List.mem_range.mp hr) j (List.mem_range.mp hj)
  · simp [coverQueryBatch, h] at hrow

/-- Polynomial-time construction of every query, including the dense output tables. -/
theorem polyTime_coverQueries :
    ComputableInPolyTime coverQueries CoverInput.enc
      (encList (encList adjacencyEncoding)) :=
  polyTime_coverQueryBatch (size := fun s r => s.v + s.e * r) (by fun_prop)
    (polyTime_gadgetAdjacencyTable.comp polyTime_coverQueryParameters)

/-- Polynomial-time decoding with respect to the input and the binary oracle answers. -/
theorem polyTime_coverDecode :
    ComputableInPolyTime (fun p : CoverInput × List (List Nat) => coverDecode p.1 p.2)
      (encPair CoverInput.enc (encList (encList encNat))) encNat :=
  polyTime_decodeCoverBatch polyTime_recoverVertexCover

/-- An efficient graph-pdim algorithm would yield an efficient vertex-cover counter.
Both sides use the library's machine-based polynomial-time definition. -/
theorem polyTime_coverCount_of_scaledAdjacencyPdim
    (hg : ComputableInPolyTime scaledAdjacencyPdim adjacencyEncoding encNat) :
    ComputableInPolyTime coverCount CoverInput.enc encNat := by
  have hans : ComputableInPolyTime
      (fun s => (coverQueries s).map (List.map scaledAdjacencyPdim))
      CoverInput.enc (encList (encList encNat)) :=
    (hg.map.map).comp polyTime_coverQueries
  have hcomp := polyTime_coverDecode.comp
    (g := fun s => (s, (coverQueries s).map (List.map scaledAdjacencyPdim)))
    (ComputableInPolyTime.id'.prod hans)
  have heq : (fun s => coverDecode s
      ((coverQueries s).map (List.map scaledAdjacencyPdim))) = coverCount :=
    funext coverReduction_correct
  change ComputableInPolyTime _ _ _ at hcomp
  simpa only [Function.comp_def, heq] using hcomp

end ProbMetricDimProof.Hardness
