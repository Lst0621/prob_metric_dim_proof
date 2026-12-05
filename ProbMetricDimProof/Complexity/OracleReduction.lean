import ProbMetricDimProof.Complexity.BatchOracle
import ProbMetricDimProof.Complexity.CoverReduction
import ProbMetricDimProof.Complexity.PermanentProfile

/-!
# The 0/1 permanent in polynomial time with the graph-pdim oracle

One row of connected gadget queries for the conflict graph of the true cells recovers the whole
cover-constraint profile, and `decodePermanent` reads the permanent off one of its entries. The
query generator and decoder form one strict polynomial-time bit-oracle program in CSLib's machine
model. The program is correct against every language answering the bits of the scaled graph
function on connected graphs.
-/

namespace ProbMetricDimProof.Hardness

open Cslib.Complexity Turing.MultiTapeTM
open ProbMetricDimProof.Counting
open scoped CoverInput

theorem connected_batch_entry {qs : List (List (List (List Bool)))}
    (h : ∀ row ∈ qs, ∀ G ∈ row, (adjacencyGraph G).Connected)
    (dummy : List (List Bool)) {r j : Nat} (hr : r < qs.length)
    (hj : j < (qs.getD r []).length) :
    (adjacencyGraph ((qs.getD r []).getD j dummy)).Connected := by
  apply h (qs.getD r []) ?_ ((qs.getD r []).getD j dummy) ?_
  · rw [List.getD_eq_getElem _ _ hr]
    exact List.getElem_mem hr
  · rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj

/-- Only bits of connected graph values are constrained. -/
def AnswersConnectedGraphBits (g : List (List Bool) → Nat) (A : Set (List Bool)) : Prop :=
  ∀ G : List (List Bool), (adjacencyGraph G).Connected → ∀ i,
    encProd adjacencyEncoding encNat (G, i) ∈ A ↔ (g G).testBit i

/-- Assemble a connected-query reduction from its generator, decoder, and certificates. -/
theorem connected_polyTimeOracleProgram_of {α : Type} {enc : α ↪ List Bool} {f : α → Nat}
    {g : List (List Bool) → Nat} {queries : α → List (List (List (List Bool)))}
    {decode : α → List (List Nat) → Nat}
    (hg : g ∈ SharpP adjacencyEncoding)
    (hqueries : ComputableInPolyTime queries enc (batchEncoding adjacencyEncoding))
    (hdecode : ComputableInPolyTime (fun p : α × List (List Nat) => decode p.1 p.2)
      (encProd enc (encList (encList encNat))) encNat)
    (hcorrect : ∀ a, decode a ((queries a).map (List.map g)) = f a)
    (hconnected : ∀ a, ∀ row ∈ queries a, ∀ G ∈ row, (adjacencyGraph G).Connected) :
    PolyTimeOracleProgram enc encNat (AnswersConnectedGraphBits g) (· = f) := by
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow hg
  apply batchReduction_polyTimeOracleProgram adjacencyEncoding p [[false]] g hp hqueries hdecode hcorrect
  intro A hA s r hr j hj i
  exact hA _ (connected_batch_entry (hconnected s) [[false]] hr hj) i

/-- The complete bit graph supplies every answer required by a connected-query program. -/
theorem computableInPolyTimeWithGraphOracle {α : Type} {enc : α ↪ List Bool} {f : α → Nat}
    {g : List (List Bool) → Nat}
    (h : PolyTimeOracleProgram enc encNat (AnswersConnectedGraphBits g) (· = f)) :
    ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding g) f enc encNat := by
  obtain ⟨_, hprogram, rfl⟩ := h.exists_computableInPolyTimeWithOracle
    (fun G _ i => answersBits_bitGraph adjacencyEncoding g G i)
  exact hprogram

/-- One row of vertex-gadget queries for the repeated conflict graph of a matrix. -/
def permanentQueries (A : List (List Bool)) : List (List (List (List Bool))) :=
  List.replicate 1 (coverProfileRow (permanentCoverInput A) (permanentCopies A))

/-- Recover the cover-constraint profile from the answer row and read off the permanent. -/
def permanentDecode (A : List (List Bool)) (answers : List (List Nat)) : Nat :=
  decodePermanent A (recoverCoverProfile
    ((permanentCoverInput A).v + (permanentCoverInput A).e * permanentCopies A)
    (landmarkBase (permanentCoverInput A).v (permanentCoverInput A).e (permanentCopies A))
    (answers.getD 0 []))

/-- End-to-end correctness for the actual graph oracle, on every Boolean table. -/
theorem permanentReduction_correct (A : List (List Bool)) :
    permanentDecode A ((permanentQueries A).map (List.map scaledAdjacencyPdim)) =
      ZeroOnePermanent A := by
  apply decodePermanent_eq
  simp only [permanentQueries, List.replicate_succ, List.replicate_zero, List.map_cons,
    List.map_nil, List.getD_cons_zero]
  rw [coverProfileRow_answers (permanentCoverInput A)
    (graphCoverInput_valid (trueCells A).length (cellConflictAdj A)),
    recoverCoverProfile_gadgetAnswers]
  rfl

theorem permanentQueries_connected (A : List (List Bool)) :
    ∀ row ∈ permanentQueries A, ∀ G ∈ row, (adjacencyGraph G).Connected := by
  intro row hrow
  rw [permanentQueries, List.mem_replicate] at hrow
  rw [hrow.2]
  exact coverProfileRow_connected _ (graphCoverInput_valid _ _) _

theorem polyTime_permanentQueries :
    ComputableInPolyTime permanentQueries encBoolTable (batchEncoding adjacencyEncoding) := by
  have hrow := polyTime_coverProfileRow.comp
    (polyTime_permanentCoverInput.prod polyTime_permanentCopies)
  unfold permanentQueries
  exact ComputableInPolyTime.replicate (ComputableInPolyTime.const 1) hrow

theorem polyTime_permanentDecode :
    ComputableInPolyTime (fun p : List (List Bool) × List (List Nat) => permanentDecode p.1 p.2)
      (encProd encBoolTable (encList (encList encNat))) encNat := by
  have hA := ComputableInPolyTime.fst encBoolTable (encList (encList encNat))
  have hs := polyTime_permanentCoverInput.comp hA
  have hr := polyTime_permanentCopies.comp hA
  unfold permanentDecode
  apply polyTime_decodePermanent.comp
    (g := fun p : List (List Bool) × List (List Nat) => (p.1, recoverCoverProfile
      ((permanentCoverInput p.1).v + (permanentCoverInput p.1).e * permanentCopies p.1)
      (landmarkBase (permanentCoverInput p.1).v (permanentCoverInput p.1).e (permanentCopies p.1))
      (p.2.getD 0 [])))
  apply hA.prod
  apply polyTime_recoverCoverProfile'
  · fun_prop
  · exact polyTime_landmarkBase.comp
      (g := fun p : List (List Bool) × List (List Nat) =>
        (((permanentCoverInput p.1).v, (permanentCoverInput p.1).e), permanentCopies p.1))
      (by fun_prop)
  · fun_prop

/-- The oracle is constrained only on connected graph inputs. -/
def AnswersConnectedPdimBits (A : Set (List Bool)) : Prop :=
  AnswersConnectedGraphBits scaledAdjacencyPdim A

/-- The reduction is correct with arbitrary replies on disconnected graphs. -/
theorem permanent_connected_polyTimeOracleProgram :
    PolyTimeOracleProgram encBoolTable encNat AnswersConnectedPdimBits (· = ZeroOnePermanent) :=
  connected_polyTimeOracleProgram_of scaledAdjacencyPdim_mem_SharpP
    polyTime_permanentQueries polyTime_permanentDecode permanentReduction_correct
    permanentQueries_connected

end ProbMetricDimProof.Hardness
