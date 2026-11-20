import ProbMetricDimProof.Complexity.MatrixMembership
import ProbMetricDimProof.Complexity.AdjacencyTable
import ProbMetricDimProof.Graph.Isomorphism
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Counting from graph adjacency input

A distance entry is guessed in a canonical unary block of width `n`. There
are `n²` blocks, so the complete certificate uses `n³` bits. Local shortest-
distance checks and canonical encoding permit exactly one distance certificate
for a connected graph, and none for a disconnected or empty graph.
-/

namespace ProbMetricDimProof.Counting

open Turing.MultiTapeTM Cslib.Complexity
open scoped BigOperators

/-- Framed rows of Boolean adjacency entries; ragged input has the total interpretation
`adjacencyGraph`. Vertices are the row indices and either orientation supplies an edge. -/
abbrev adjacencyEncoding : List (List Bool) ↪ List Bool := encList (encList encBool)

/-- An adjacency input paired with raw certificate bits. -/
abbrev adjacencyWordEncoding := encPair adjacencyEncoding encBits

/-- Read one unary block by counting its true bits. -/
def readDistance (n : Nat) (word : List Bool) (a : Nat) : Nat :=
  (List.range n).countP fun c => word.getD (n * a + c) false

/-- Decode the `n × n` distance table from blocks in row-major order. -/
def decodeDistanceTable (n : Nat) (word : List Bool) : List (List Nat) :=
  (List.range n).map fun u => (List.range n).map fun v => readDistance n word (n * u + v)

/-- Write each entry as a prefix of true bits followed by false bits, in `n³` bits total. -/
def encodeDistanceTable (n : Nat) (D : List (List Nat)) : List Bool :=
  Cslib.Complexity.unaryBlocks n (n * n * n) fun a => entry D (a / n) (a % n)

/-- Canonical encoding prevents multiplicities from rearranged bits in a distance block. -/
def verifyDistanceWord (A : List (List Bool)) (word : List Bool) : Bool :=
  (word == encodeDistanceTable A.length (decodeDistanceTable A.length word)) &&
    verifyDistances A (decodeDistanceTable A.length word)

/-- Count subset witnesses only for an accepted distance word. -/
def distanceWitnessContribution (verify : List (List Bool) → List Bool → Bool)
    (count : List (List Bool) → List (List Nat) → Nat)
    (A : List (List Bool)) (word : List Bool) : Nat :=
  if verify A word then count A (decodeDistanceTable A.length word) else 0

def distanceWitnessCount (verify : List (List Bool) → List Bool → Bool)
    (count : List (List Bool) → List (List Nat) → Nat) (A : List (List Bool)) : Nat :=
  ∑ w : Fin (A.length * A.length * A.length) → Bool,
    distanceWitnessContribution verify count A (List.ofFn w)

/-- The contribution of one distance certificate, including the subset witness count. -/
def graphWitnessContribution (A : List (List Bool)) (word : List Bool) : Nat :=
  distanceWitnessContribution verifyDistanceWord (fun _ => tableCount) A word

/-- The total count over distance certificates. -/
def graphWitnessCount (A : List (List Bool)) : Nat :=
  distanceWitnessCount verifyDistanceWord (fun _ => tableCount) A

@[simp]
theorem length_decodeDistanceTable (n : Nat) (word : List Bool) :
    (decodeDistanceTable n word).length = n := by simp [decodeDistanceTable]

@[simp]
theorem length_encodeDistanceTable (n : Nat) (D : List (List Nat)) :
    (encodeDistanceTable n D).length = n * n * n := by simp [encodeDistanceTable]

theorem entry_decodeDistanceTable (n : Nat) (word : List Bool) {u v : Nat}
    (hu : u < n) (hv : v < n) :
    entry (decodeDistanceTable n word) u v = readDistance n word (n * u + v) := by
  simp [entry, decodeDistanceTable, List.getD, hu, hv]

/-- Two decoded tables with the same entries have the same canonical shape. -/
theorem decodeDistanceTable_eq_of_entries {n : Nat} {word word' : List Bool}
    (h : ∀ u < n, ∀ v < n, entry (decodeDistanceTable n word) u v =
      entry (decodeDistanceTable n word') u v) :
    decodeDistanceTable n word = decodeDistanceTable n word' := by
  unfold decodeDistanceTable
  apply List.map_congr_left
  intro u hu
  apply List.map_congr_left
  intro v hv
  have hu' := List.mem_range.mp hu
  have hv' := List.mem_range.mp hv
  simpa only [entry_decodeDistanceTable _ _ hu' hv'] using h u hu' v hv'

theorem decodeDistanceTable_eq_of_verify {A : List (List Bool)} {word word' : List Bool}
    (h : verifyDistances A (decodeDistanceTable A.length word) = true)
    (h' : verifyDistances A (decodeDistanceTable A.length word') = true) :
    decodeDistanceTable A.length word = decodeDistanceTable A.length word' :=
  decodeDistanceTable_eq_of_entries fun u hu v hv =>
    (dist_eq_of_verifyDistances h ⟨u, hu⟩ ⟨v, hv⟩).symm.trans
      (dist_eq_of_verifyDistances h' ⟨u, hu⟩ ⟨v, hv⟩)

/-- There is at most one accepted distance word, so distances never multiply the count. -/
theorem verifyDistanceWord_unique {A : List (List Bool)} {word word' : List Bool}
    (h : verifyDistanceWord A word = true) (h' : verifyDistanceWord A word' = true) :
    word = word' := by
  simp only [verifyDistanceWord, Bool.and_eq_true, beq_iff_eq] at h h'
  rw [h.1, h'.1, decodeDistanceTable_eq_of_verify h.2 h'.2]

private theorem read_encodeDistanceTable (n a : Nat) (D : List (List Nat))
    (hvalue : entry D (a / n) (a % n) ≤ n) (hfit : n * (a + 1) ≤ n * n * n) :
    readDistance n (encodeDistanceTable n D) a = entry D (a / n) (a % n) :=
  Cslib.Complexity.countP_unaryBlocks hvalue hfit

/-- Encoding and decoding a bounded table preserves its declared square of entries. -/
theorem decode_encodeDistanceTable (n : Nat) (D : List (List Nat))
    (hbound : ∀ u < n, ∀ v < n, entry D u v ≤ n) :
    decodeDistanceTable n (encodeDistanceTable n D) =
      (List.range n).map (fun u => (List.range n).map fun v => entry D u v) := by
  unfold decodeDistanceTable
  apply List.map_congr_left
  intro u hu
  apply List.map_congr_left
  intro v hv
  have hu' := List.mem_range.mp hu
  have hv' := List.mem_range.mp hv
  have hn : 0 < n := by omega
  have hflat : n * u + v < n * n := by
    have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hu')
    nlinarith
  have hdiv : (n * u + v) / n = u := by
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hv', Nat.add_zero]
  have hmod : (n * u + v) % n = v := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv']
  have hfit : n * (n * u + v + 1) ≤ n * n * n := by
    have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hflat)
    simpa only [Nat.mul_assoc] using this
  rw [read_encodeDistanceTable _ _ _ (by simpa only [hdiv, hmod] using hbound u hu' v hv') hfit,
    hdiv, hmod]

/-- A connected graph's actual distances fit into the fixed unary blocks and decode exactly. -/
theorem decode_encode_graphDistanceTable {A : List (List Bool)}
    (hconn : (adjacencyGraph A).Connected) :
    decodeDistanceTable A.length (encodeDistanceTable A.length (graphDistanceTable A)) =
      graphDistanceTable A := by
  have hh := decode_encodeDistanceTable A.length (graphDistanceTable A) (by
    intro u hu v hv
    rw [entry_graphDistanceTable]
    simp only [graphDistance, dite_eq_left hu, dite_eq_left hv]
    simpa using (Graph.dist_lt_card hconn ⟨u, hu⟩ ⟨v, hv⟩).le)
  change _ = (List.range A.length).map (fun u => (List.range A.length).map fun v => graphDistance A u v)
  simpa only [entry_graphDistanceTable] using hh

theorem verify_encoded_graphDistanceTable {A : List (List Bool)}
    (hconn : (adjacencyGraph A).Connected) :
    verifyDistanceWord A (encodeDistanceTable A.length (graphDistanceTable A)) = true := by
  simp [verifyDistanceWord, decode_encode_graphDistanceTable hconn, verify_graphDistanceTable hconn]

/-- Scaled graph pdim under adjacency encoding, totalized by zero on disconnected input. -/
noncomputable def scaledAdjacencyPdim (A : List (List Bool)) : Nat := by
  classical
  exact if (adjacencyGraph A).Connected then
    (((A.length - 1).factorial : Rat) *
      pdimClosedForm (Fin A.length) (Graph.vertexSystem (adjacencyGraph A)).Resolving).num.toNat
  else 0

open Classical in
/-- The canonical actual-distance table counts the graph expression, with no encoding hypothesis. -/
theorem graphDistanceTable_count (A : List (List Bool)) :
    (tableCount (graphDistanceTable A) : Rat) =
      ((A.length - 1).factorial : Rat) *
        pdimClosedForm (Fin A.length) (Graph.vertexSystem (adjacencyGraph A)).Resolving := by
  classical
  let e : Fin (graphDistanceTable A).length ≃ Fin A.length :=
    finCongr (length_graphDistanceTable A)
  have hd : ∀ s x, (Graph.vertexSystem (adjacencyGraph A)).dist (e s) (e x) =
      (observationSystem (graphDistanceTable A)).dist s x := by
    intro s x
    have hs : s.val < A.length := by simpa only [length_graphDistanceTable] using s.isLt
    have hx : x.val < A.length := by simpa only [length_graphDistanceTable] using x.isLt
    change (adjacencyGraph A).dist (e s) (e x) = entry (graphDistanceTable A) x.val s.val
    rw [entry_graphDistanceTable]
    simp only [graphDistance, dite_eq_left hx, dite_eq_left hs]
    rw [SimpleGraph.dist_comm]
    rfl
  have hres := ResolverSystem.resolving_equiv (observationSystem (graphDistanceTable A))
    (Graph.vertexSystem (adjacencyGraph A)) e e hd
  have hp : pdimClosedForm (Fin (graphDistanceTable A).length)
        (observationSystem (graphDistanceTable A)).Resolving =
      pdimClosedForm (Fin A.length) (Graph.vertexSystem (adjacencyGraph A)).Resolving := by
    rw [pdimClosedForm_eq_harmonic_sub_functional, pdimClosedForm_eq_harmonic_sub_functional,
      resolvingPolynomial_equiv e _ _ hres, Fintype.card_congr e]
  have h := factorial_mul_pdimClosedForm_observationSystem (graphDistanceTable A)
  rw [hp, length_graphDistanceTable] at h
  exact h.symm

theorem graphDistanceTable_count_eq {A : List (List Bool)}
    (hconn : (adjacencyGraph A).Connected) :
    tableCount (graphDistanceTable A) = scaledAdjacencyPdim A := by
  classical
  rw [scaledAdjacencyPdim, ite_eq_left hconn, ← graphDistanceTable_count]
  simp

open Classical in
/-- On connected adjacency input, the natural output is exactly the original graph expression. -/
theorem factorial_mul_pdimClosedForm_adjacency (A : List (List Bool))
    (hconn : (adjacencyGraph A).Connected) :
    ((A.length - 1).factorial : Rat) *
        pdimClosedForm (Fin A.length) (Graph.vertexSystem (adjacencyGraph A)).Resolving =
      (scaledAdjacencyPdim A : Rat) := by
  rw [← graphDistanceTable_count, ← graphDistanceTable_count_eq hconn]

/-- An accepted canonical word contributes once when the verifier has unique answers. -/
theorem distanceWitnessCount_eq_of_unique {verify : List (List Bool) → List Bool → Bool}
    (count : List (List Bool) → List (List Nat) → Nat) (A : List (List Bool)) (D : List (List Nat))
    (hvalid : verify A (encodeDistanceTable A.length D) = true)
    (hdecode : decodeDistanceTable A.length (encodeDistanceTable A.length D) = D)
    (hunique : ∀ {w w'}, verify A w = true → verify A w' = true → w = w') :
    distanceWitnessCount verify count A = count A D := by
  classical
  let word := encodeDistanceTable A.length D
  let w := Cslib.BitString.ofList (A.length * A.length * A.length) word
  have hw : List.ofFn w = word := Cslib.BitString.ofFn_ofList (by simp [word])
  unfold distanceWitnessCount
  rw [Finset.sum_eq_single w]
  · simp [distanceWitnessContribution, hw, word, hvalid, hdecode]
  · intro w' _ hne
    unfold distanceWitnessContribution
    by_cases h : verify A (List.ofFn w') = true
    · exact (hne (List.ofFn_injective ((hunique h hvalid).trans hw.symm))).elim
    · simp [h]
  · simp

/-- The finite-distance verifier contributes no witnesses on disconnected inputs. -/
theorem finiteDistanceWitnessCount_eq (count : List (List Bool) → List (List Nat) → Nat)
    (A : List (List Bool)) (value : Nat)
    (hconnected : (adjacencyGraph A).Connected → count A (graphDistanceTable A) = value)
    (hdisconnected : ¬ (adjacencyGraph A).Connected → value = 0) :
    distanceWitnessCount verifyDistanceWord count A = value := by
  classical
  by_cases hc : (adjacencyGraph A).Connected
  · exact (distanceWitnessCount_eq_of_unique count A _ (verify_encoded_graphDistanceTable hc)
      (decode_encode_graphDistanceTable hc) verifyDistanceWord_unique).trans (hconnected hc)
  · rw [hdisconnected hc]
    apply Finset.sum_eq_zero
    intro w _
    have hn : verifyDistanceWord A (List.ofFn w) ≠ true := by
      intro hw
      simp only [verifyDistanceWord, Bool.and_eq_true] at hw
      exact hc (connected_of_verifyDistances hw.2)
    simp [distanceWitnessContribution, hn]

/-- The unique distance certificate preserves the exact graph count. -/
theorem graphWitnessCount_eq_scaledAdjacencyPdim (A : List (List Bool)) :
    graphWitnessCount A = scaledAdjacencyPdim A :=
  finiteDistanceWitnessCount_eq (fun _ => tableCount) A _
    graphDistanceTable_count_eq (by intro h; simp [scaledAdjacencyPdim, h])

@[fun_prop]
theorem polyTime_decodeDistanceTable :
    ComputableInPolyTime (fun p : Nat × List Bool => decodeDistanceTable p.1 p.2)
      (encPair encUnary encBits) tableEncoding := by
  unfold decodeDistanceTable readDistance tableEncoding
  fun_prop

@[fun_prop]
theorem polyTime_encodeDistanceTable :
    ComputableInPolyTime (fun p : Nat × List (List Nat) => encodeDistanceTable p.1 p.2)
      (encPair encUnary tableEncoding) encBits := by
  unfold encodeDistanceTable Cslib.Complexity.unaryBlocks entry tableEncoding
  fun_prop

@[fun_prop]
theorem polyTime_tableEntry {α : Type} {enc : α ↪ List Bool}
    {D : α → List (List Nat)} {u v : α → Nat}
    (hD : ComputableInPolyTime D enc tableEncoding)
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun a => entry (D a) (u a) (v a)) enc encUnary := by
  unfold entry tableEncoding at *
  fun_prop

@[fun_prop]
theorem polyTime_adjacent {α : Type} {enc : α ↪ List Bool}
    {A : α → List (List Bool)} {u v : α → Nat}
    (hA : ComputableInPolyTime A enc adjacencyEncoding)
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun a => adjacent (A a) (u a) (v a)) enc encBool := by
  unfold adjacent adjacencyEncoding at *
  fun_prop

@[fun_prop]
theorem polyTime_adjacencyOrder {α : Type} {enc : α ↪ List Bool} {A : α → List (List Bool)}
    (hA : ComputableInPolyTime A enc adjacencyEncoding) :
    ComputableInPolyTime (fun x => (A x).length) enc encUnary :=
  (ComputableInPolyTime.length_list (encList encBool)).comp (g := A) hA

@[fun_prop]
theorem polyTime_verifyDistances :
    ComputableInPolyTime (fun p : List (List Bool) × List (List Nat) => verifyDistances p.1 p.2)
      (encPair adjacencyEncoding tableEncoding) encBool := by
  unfold verifyDistances
  fun_prop (config := { maxSteps := 1024 })

@[fun_prop]
theorem polyTime_verifyDistanceWord :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => verifyDistanceWord p.1 p.2)
      adjacencyWordEncoding encBool := by
  unfold verifyDistanceWord adjacencyWordEncoding adjacencyEncoding
  fun_prop

theorem distanceWitnessContribution_mem_SharpP {X : Type} {enc : X ↪ List Bool}
    {verify : List (List Bool) → List Bool → Bool} {count : X → Nat}
    {prepare : List (List Bool) → List (List Nat) → X}
    (hverify : ComputableInPolyTime (fun p : List (List Bool) × List Bool => verify p.1 p.2)
      adjacencyWordEncoding encBool)
    (hcount : count ∈ SharpP enc)
    (hprepare : ComputableInPolyTime (fun p : List (List Bool) × List (List Nat) => prepare p.1 p.2)
      (encPair adjacencyEncoding tableEncoding) enc) :
    (fun p : List (List Bool) × List Bool => distanceWitnessContribution verify
      (fun A D => count (prepare A D)) p.1 p.2) ∈ SharpP adjacencyWordEncoding := by
  unfold distanceWitnessContribution
  apply SharpP.ite_mem hverify _ SharpP.zero_mem
  apply SharpP.comp_mem hcount
  exact hprepare.comp (g := fun p : List (List Bool) × List Bool =>
    (p.1, decodeDistanceTable p.1.length p.2)) (by
    unfold adjacencyWordEncoding adjacencyEncoding
    fun_prop)

theorem distanceWitnessCount_mem_SharpP
    {verify : List (List Bool) → List Bool → Bool} {count : List (List Bool) → List (List Nat) → Nat}
    (h : (fun p : List (List Bool) × List Bool => distanceWitnessContribution verify count p.1 p.2) ∈
      SharpP adjacencyWordEncoding) :
    distanceWitnessCount verify count ∈ SharpP adjacencyEncoding :=
  SharpP.sum_bits_mem h (by unfold adjacencyEncoding; fun_prop)

theorem graphWitnessContribution_mem_SharpP :
    (fun p : List (List Bool) × List Bool => graphWitnessContribution p.1 p.2) ∈
      SharpP adjacencyWordEncoding :=
  distanceWitnessContribution_mem_SharpP (prepare := fun _ D => D)
    polyTime_verifyDistanceWord tableCount_mem_SharpP (ComputableInPolyTime.snd _ _)

theorem graphWitnessCount_mem_SharpP : graphWitnessCount ∈ SharpP adjacencyEncoding :=
  distanceWitnessCount_mem_SharpP graphWitnessContribution_mem_SharpP

/-- Actual #P membership for the scaled graph problem under Boolean adjacency-table input.
Disconnected and empty inputs return zero; connected inputs give `(n - 1)! * pdim(G)`. -/
theorem scaledAdjacencyPdim_mem_SharpP : scaledAdjacencyPdim ∈ SharpP adjacencyEncoding := by
  have h : graphWitnessCount = scaledAdjacencyPdim := funext graphWitnessCount_eq_scaledAdjacencyPdim
  rw [← h]
  exact graphWitnessCount_mem_SharpP

end ProbMetricDimProof.Counting
