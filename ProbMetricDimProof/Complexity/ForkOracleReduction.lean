import ProbMetricDimProof.Complexity.OracleReduction
import ProbMetricDimProof.Complexity.ForkCoverReduction

/-! The 0/1 permanent in polynomial time with an edge or mixed graph-pdim oracle. -/

namespace ProbMetricDimProof.Hardness

open Cslib.Complexity Turing.MultiTapeTM
open ProbMetricDimProof.Counting
open scoped CoverInput

/-- One row of fork queries for the repeated conflict graph of a matrix. -/
def forkPermanentQueries (notion : EdgeMixedNotion) (A : List (List Bool)) :
    List (List (List (List Bool))) :=
  List.replicate 1 (forkProfileRow notion (permanentCoverInput A) (permanentCopies A))

/-- Recover the cover-constraint profile from the answer row and read off the permanent. -/
def forkPermanentDecode (notion : EdgeMixedNotion) (A : List (List Bool))
    (answers : List (List Nat)) : Nat :=
  decodePermanent A (recoverForkCoverProfile notion (permanentCoverInput A).v
    ((permanentCoverInput A).e * permanentCopies A) (answers.getD 0 []))

/-- End-to-end correctness for the actual edge or mixed graph oracle, on every Boolean table. -/
theorem forkPermanentReduction_correct (notion : EdgeMixedNotion) (A : List (List Bool)) :
    forkPermanentDecode notion A
      ((forkPermanentQueries notion A).map (List.map (scaledAdjacencyEdgeMixedPdim notion))) =
        ZeroOnePermanent A := by
  apply decodePermanent_eq
  simp only [forkPermanentQueries, List.replicate_succ, List.replicate_zero, List.map_cons,
    List.map_nil, List.getD_cons_zero]
  rw [forkProfileRow_answers notion (permanentCoverInput A)
    (graphCoverInput_valid (trueCells A).length (cellConflictAdj A))]
  convert recoverForkCoverProfile_forkAnswers notion (conflictEdgeList A) (permanentCopies A)
    using 5
  rfl

theorem forkPermanentQueries_connected (notion : EdgeMixedNotion) (A : List (List Bool)) :
    ∀ row ∈ forkPermanentQueries notion A, ∀ G ∈ row, (adjacencyGraph G).Connected := by
  intro row hrow
  rw [forkPermanentQueries, List.mem_replicate] at hrow
  rw [hrow.2]
  exact forkProfileRow_connected notion _ (graphCoverInput_valid _ _) _

theorem polyTime_forkPermanentQueries (notion : EdgeMixedNotion) :
    ComputableInPolyTime (forkPermanentQueries notion) encBoolTable
      (batchEncoding adjacencyEncoding) := by
  have hrow := (polyTime_forkProfileRow notion).comp
    (polyTime_permanentCoverInput.prod polyTime_permanentCopies)
  unfold forkPermanentQueries
  exact ComputableInPolyTime.replicate (ComputableInPolyTime.const 1) hrow

theorem polyTime_forkPermanentDecode (notion : EdgeMixedNotion) :
    ComputableInPolyTime
      (fun p : List (List Bool) × List (List Nat) => forkPermanentDecode notion p.1 p.2)
      (encProd encBoolTable (encList (encList encNat))) encNat := by
  have hA := ComputableInPolyTime.fst encBoolTable (encList (encList encNat))
  have hs := polyTime_permanentCoverInput.comp hA
  have hr := polyTime_permanentCopies.comp hA
  unfold forkPermanentDecode
  apply polyTime_decodePermanent.comp
    (g := fun p : List (List Bool) × List (List Nat) => (p.1, recoverForkCoverProfile notion
      (permanentCoverInput p.1).v ((permanentCoverInput p.1).e * permanentCopies p.1)
      (p.2.getD 0 [])))
  apply hA.prod
  exact (polyTime_recoverForkCoverProfile notion).comp
    (g := fun p : List (List Bool) × List (List Nat) =>
      (((permanentCoverInput p.1).v, (permanentCoverInput p.1).e * permanentCopies p.1),
        p.2.getD 0 []))
    (by fun_prop)

/-- The oracle is constrained only on connected graph inputs. -/
def AnswersConnectedEdgeMixedPdimBits (notion : EdgeMixedNotion) (A : Set (List Bool)) : Prop :=
  AnswersConnectedGraphBits (scaledAdjacencyEdgeMixedPdim notion) A

/-- The reduction is correct with arbitrary replies on disconnected graphs. -/
theorem forkPermanent_connected_polyTimeOracleProgram (notion : EdgeMixedNotion) :
    PolyTimeOracleProgram encBoolTable encNat (AnswersConnectedEdgeMixedPdimBits notion)
      (· = ZeroOnePermanent) :=
  connected_polyTimeOracleProgram_of (scaledAdjacencyEdgeMixedPdim_mem_SharpP notion)
    (polyTime_forkPermanentQueries notion) (polyTime_forkPermanentDecode notion)
    (forkPermanentReduction_correct notion) (forkPermanentQueries_connected notion)

end ProbMetricDimProof.Hardness
