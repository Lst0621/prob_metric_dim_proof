import ProbMetricDimProof.Complexity.BatchOracle
import ProbMetricDimProof.Complexity.CoverReduction

/-!
# Vertex-cover counting in polynomial time with the graph-pdim oracle

The previously verified query generator and decoder now form one strict
polynomial-time bit-oracle program in CSLib's machine model. The same program
works against every language answering the bits of the scaled graph function.
-/

namespace ProbMetricDimProof.Hardness

open Cslib.Complexity Turing.MultiTapeTM
open ProbMetricDimProof.Counting

/-- Every actual graph in the generated query family is connected. -/
theorem coverQueries_connected (s : CoverInput) :
    ∀ row ∈ coverQueries s, ∀ G ∈ row, (adjacencyGraph G).Connected := by
  apply coverQueryBatch_connected
  intro h r hr j _
  rw [coverQueryParameters_eq s h]
  exact gadgetQuery_connected (edgeListOfInput s h) (r + 1) j (by omega)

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

theorem coverQueries_getD_connected (s : CoverInput) (dummy : List (List Bool))
    {r j : Nat} (hr : r < (coverQueries s).length)
    (hj : j < ((coverQueries s).getD r []).length) :
    (adjacencyGraph (((coverQueries s).getD r []).getD j dummy)).Connected :=
  connected_batch_entry (coverQueries_connected s) dummy hr hj

/-- Only bits of connected graph values are constrained. -/
def AnswersConnectedGraphBits (g : List (List Bool) → Nat) (A : Set (List Bool)) : Prop :=
  ∀ G : List (List Bool), (adjacencyGraph G).Connected → ∀ i,
    encPair adjacencyEncoding encNat (G, i) ∈ A ↔ (g G).testBit i

/-- Assemble a connected-query reduction from its generator, decoder, and certificates. -/
theorem coverCount_connected_polyTimeOracleProgram_of
    {g : List (List Bool) → Nat} {queries : CoverInput → List (List (List (List Bool)))}
    {decode : CoverInput → List (List Nat) → Nat}
    (hg : g ∈ SharpP adjacencyEncoding)
    (hqueries : ComputableInPolyTime queries CoverInput.enc (batchEncoding adjacencyEncoding))
    (hdecode : ComputableInPolyTime (fun p : CoverInput × List (List Nat) => decode p.1 p.2)
      (encPair CoverInput.enc (encList (encList encNat))) encNat)
    (hcorrect : ∀ s, decode s ((queries s).map (List.map g)) = coverCount s)
    (hconnected : ∀ s, ∀ row ∈ queries s, ∀ G ∈ row, (adjacencyGraph G).Connected) :
    PolyTimeOracleProgram CoverInput.enc encNat (AnswersConnectedGraphBits g) (· = coverCount) := by
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow hg
  apply batchReduction_polyTimeOracleProgram adjacencyEncoding p [[false]] g hp hqueries hdecode hcorrect
  intro A hA s r hr j hj i
  exact hA _ (connected_batch_entry (hconnected s) [[false]] hr hj) i

theorem coverCount_polyTimeOracleProgram_of_connected {g : List (List Bool) → Nat}
    (h : PolyTimeOracleProgram CoverInput.enc encNat (AnswersConnectedGraphBits g) (· = coverCount)) :
    PolyTimeOracleProgram CoverInput.enc encNat (AnswersBits adjacencyEncoding g) (· = coverCount) := by
  obtain ⟨program, hprogram, hcorrect⟩ := h
  exact ⟨program, hprogram, fun A hA => hcorrect A (fun G _ i => hA G i)⟩

/-- The complete bit graph supplies every answer required by a connected-query program. -/
theorem computableInPolyTimeWithGraphOracle {α : Type} {enc : α ↪ List Bool} {f : α → Nat}
    {g : List (List Bool) → Nat}
    (h : PolyTimeOracleProgram enc encNat (AnswersConnectedGraphBits g) (· = f)) :
    ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding g) f enc encNat := by
  obtain ⟨_, hprogram, rfl⟩ := h.exists_computableInPolyTimeWithOracle
    (fun G _ i => answersBits_bitGraph adjacencyEncoding g G i)
  exact hprogram

/-- The oracle is constrained only on connected graph inputs. -/
def AnswersConnectedPdimBits (A : Set (List Bool)) : Prop :=
  AnswersConnectedGraphBits scaledAdjacencyPdim A

/-- The reduction is correct with arbitrary replies on disconnected graphs. -/
theorem coverCount_connected_polyTimeOracleProgram :
    PolyTimeOracleProgram CoverInput.enc encNat AnswersConnectedPdimBits (· = coverCount) :=
  coverCount_connected_polyTimeOracleProgram_of scaledAdjacencyPdim_mem_SharpP
    polyTime_coverQueries polyTime_coverDecode coverReduction_correct coverQueries_connected

/-- A uniform machine-based Turing reduction, with correctness for every bit-answering oracle. -/
theorem coverCount_polyTimeOracleProgram :
    PolyTimeOracleProgram CoverInput.enc encNat
      (AnswersBits adjacencyEncoding scaledAdjacencyPdim) (· = coverCount) :=
  coverCount_polyTimeOracleProgram_of_connected coverCount_connected_polyTimeOracleProgram

/-- The standard bit-graph formulation: `#VertexCover` is in `FP^(scaled graph pdim)`. -/
theorem coverCount_computableInPolyTimeWithOracle :
    ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding scaledAdjacencyPdim)
      coverCount CoverInput.enc encNat :=
  computableInPolyTimeWithGraphOracle coverCount_connected_polyTimeOracleProgram

end ProbMetricDimProof.Hardness
