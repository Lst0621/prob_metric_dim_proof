import ProbMetricDimProof.Complexity.UnifiedEncoding
import ProbMetricDimProof.Complexity.UnifiedRecovery
import ProbMetricDimProof.Complexity.CountReduction
import ProbMetricDimProof.Complexity.CoefficientReduction

set_option backward.isDefEq.respectTransparency false

/-! Certified permanent reductions using the shared resolving gadget for all
three notions. The source is CSLib's verified 0/1 permanent theorem. -/

namespace ProbMetricDimProof.Hardness.Unified

open Cslib.Complexity Turing.MultiTapeTM
open ProbMetricDimProof.Counting ProbMetricDimProof.Graph
open scoped CoverInput
attribute [local instance] Classical.propDecidable

private theorem query_count (notion : PdimNotion) (s : CoverInput) (h : validCoverInput s = true) :
    resolvingSetCount notion (query s 1 0) = countConst notion s.v s.e * coverWeight (edgeListOfInput s h) := by
  classical
  let D := edgeListOfInput s h
  let A := adjacencyTable (forkQueryParameters D 1 0)
  let G := graph (m := 0) (Source.paired (D.copies 1))
  have iso : adjacencyGraph A ≃g G := queryIso D 1 0
  have hc := iso.connected_iff.mpr (connected (Source.paired (D.copies 1)))
  rw [query_eq s h]
  change resolvingSetCount notion A = countConst notion s.v s.e * coverWeight D
  have htotal : resolvingSetCount notion A =
      ((Finset.univ : Finset (Finset (PairedVertex (Fin s.v) (Fin s.e × Fin 1) 0))).filter
        (resolves notion (Source.paired (D.copies 1)))).card := by
    cases notion with
    | vertex =>
      rw [resolvingSetCount_vertex_of_connected A hc]
      exact card_filter_map_equiv iso.toEquiv _ _ (vertex_resolving_iso iso)
    | edge =>
      rw [resolvingSetCount_edge_of_connected A hc]
      exact card_filter_map_equiv iso.toEquiv _ _ (edge_resolving_iso iso)
    | mixed =>
      rw [resolvingSetCount_mixed_of_connected A hc]
      exact card_filter_map_equiv iso.toEquiv _ _ (mixed_resolving_iso iso)
  rw [htotal, card_resolves, coverWeight_copies_one]
  simp

private theorem polyTime_countConst (notion : PdimNotion) :
    ComputableInPolyTime (fun p : Nat × Nat => countConst notion p.1 p.2)
      (encPair encUnary encUnary) encNat := by
  cases notion <;> simp [countConst, centreCount] <;> fun_prop

theorem countOracleProgram (notion : PdimNotion) :
    PolyTimeOracleProgram encBoolTable encNat (AnswersConnectedGraphBits (resolvingSetCount notion))
      (· = ZeroOnePermanent) := by
  apply countPermanent_polyTimeOracleProgram_of notion query (countConst notion)
    polyTime_query (polyTime_countConst notion)
  · intro v f
    cases notion <;> simp [countConst]
  · exact query_count notion
  · intro s h
    exact query_connected s h 1 0

private theorem query_pdim (notion : PdimNotion) (s : CoverInput) (h : validCoverInput s = true)
    (r j : Nat) :
    ((Fintype.card (PairedVertex (Fin s.v) (Fin s.e × Fin r) j) - 1).factorial : Rat) *
      pdimClosedForm (PairedVertex (Fin s.v) (Fin s.e × Fin r) j)
        (resolves notion (Source.paired ((edgeListOfInput s h).copies r))) =
      (scaledInfinityAdjacencyPdim notion (query s r j) : Rat) := by
  classical
  rw [query_eq s h]
  let D := edgeListOfInput s h
  let A := adjacencyTable (forkQueryParameters D r j)
  let iso := queryIso D r j
  have hc : (adjacencyGraph A).Connected := iso.connected_iff.mpr (connected (Source.paired (D.copies r)))
  have hcard := Fintype.card_congr iso.toEquiv
  simp only [Fintype.card_fin] at hcard
  have hh := factorial_mul_infinity_pdimClosedForm_adjacency notion A
  cases notion with
  | vertex =>
    change _ * pdimClosedForm _ (infinityVertexSystem (adjacencyGraph A)).Resolving = _ at hh
    rw [infinityVertexSystem_eq hc, vertex_pdimClosedForm_iso iso, hcard] at hh
    exact hh
  | edge =>
    change _ * pdimClosedForm _ (infinityEdgeSystem (adjacencyGraph A)).Resolving = _ at hh
    rw [infinityEdgeSystem_eq hc, edge_pdimClosedForm_iso iso, hcard] at hh
    exact hh
  | mixed =>
    change _ * pdimClosedForm _ (infinityMixedSystem (adjacencyGraph A)).Resolving = _ at hh
    have hIso := mixedPDimClosedForm_iso iso
    change pdimClosedForm _ (mixedSystem (adjacencyGraph A)).Resolving =
      pdimClosedForm _ (mixedSystem (graph (Source.paired (D.copies r)))).Resolving at hIso
    rw [infinityMixedSystem_eq hc, hIso, hcard] at hh
    exact hh

def queryRow (notion : PdimNotion) (s : CoverInput) (r : Nat) : List (List (List Bool)) :=
  profileQueryRow (fun p t => profileFactor notion * (p.v + p.e * t)) query s r

private theorem polyTime_queryRow (notion : PdimNotion) :
    ComputableInPolyTime (fun p : CoverInput × Nat => queryRow notion p.1 p.2)
      (encPair CoverInput.enc encUnary) (encList adjacencyEncoding) :=
  polyTime_profileQueryRow (by fun_prop) polyTime_query

private theorem queryRow_correct (notion : PdimNotion) (s : CoverInput) (h : validCoverInput s = true)
    (r : Nat) :
    recoverCoverProfile notion s.v (s.e * r) ((queryRow notion s r).map (scaledInfinityAdjacencyPdim notion)) =
      (List.range (s.v + s.e * r)).map fun k =>
        (resolvingCount (Fin s.v ⊕ (Fin s.e × Fin r)) (coverConstraint ((edgeListOfInput s h).copies r)) k : Rat) := by
  have hh := recoverCoverProfile_eq notion ((edgeListOfInput s h).copies r)
    ((queryRow notion s r).map (scaledInfinityAdjacencyPdim notion)) (by
      intro j hj
      simp only [Fintype.card_fin, Fintype.card_prod] at hj
      rw [queryRow, profileQueryRow, List.map_map, List.getD_map_range _ _ hj]
      exact query_pdim notion s h r j)
  simp only [Fintype.card_fin, Fintype.card_prod] at hh
  rw [hh]
  apply List.map_congr_left
  intro k _
  apply congrArg (fun z : Nat => (z : Rat))
  unfold resolvingCount
  congr 1
  ext S
  simp [Finset.mem_powersetCard]

def permanentRow (notion : PdimNotion) (A : List (List Bool)) : List (List (List Bool)) :=
  queryRow notion (permanentCoverInput A) (permanentCopies A)

def permanentDecode (notion : PdimNotion) (A : List (List Bool)) (answers : List (List Nat)) : Nat :=
  decodePermanent A (recoverCoverProfile notion (permanentCoverInput A).v
    ((permanentCoverInput A).e * permanentCopies A) (answers.getD 0 []))

private theorem permanentRow_connected (notion : PdimNotion) (A : List (List Bool)) :
    ∀ G ∈ permanentRow notion A, (adjacencyGraph G).Connected := by
  intro G hG
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hG
  exact query_connected (permanentCoverInput A) (graphCoverInput_valid _ _) (permanentCopies A) j

private theorem permanentDecode_correct (notion : PdimNotion) (A : List (List Bool)) :
    permanentDecode notion A [(permanentRow notion A).map (scaledInfinityAdjacencyPdim notion)] =
      ZeroOnePermanent A := by
  apply decodePermanent_eq
  simp only [permanentRow, List.getD_cons_zero]
  exact queryRow_correct notion (permanentCoverInput A) (graphCoverInput_valid _ _) (permanentCopies A)

private theorem polyTime_permanentRow (notion : PdimNotion) :
    ComputableInPolyTime (permanentRow notion) encBoolTable (encList adjacencyEncoding) := by
  unfold permanentRow
  exact (polyTime_queryRow notion).comp
    (g := fun A => (permanentCoverInput A, permanentCopies A))
    (polyTime_permanentCoverInput.prod polyTime_permanentCopies)

private theorem polyTime_permanentDecode (notion : PdimNotion) :
    ComputableInPolyTime (fun p : List (List Bool) × List (List Nat) => permanentDecode notion p.1 p.2)
      (encPair encBoolTable (encList (encList encNat))) encNat := by
  have hA := ComputableInPolyTime.fst encBoolTable (encList (encList encNat))
  have hs := polyTime_permanentCoverInput.comp hA
  have hr := polyTime_permanentCopies.comp hA
  unfold permanentDecode
  apply polyTime_decodePermanent.comp
    (g := fun p : List (List Bool) × List (List Nat) => (p.1, recoverCoverProfile notion
      (permanentCoverInput p.1).v ((permanentCoverInput p.1).e * permanentCopies p.1)
      (p.2.getD 0 [])))
  apply hA.prod
  exact (polyTime_recoverCoverProfile notion).comp
    (g := fun p : List (List Bool) × List (List Nat) =>
      (((permanentCoverInput p.1).v, (permanentCoverInput p.1).e * permanentCopies p.1),
        p.2.getD 0 []))
    (by fun_prop)

theorem pdimOracleProgram (notion : PdimNotion) :
    PolyTimeOracleProgram encBoolTable encNat (AnswersConnectedInfinityPdimBits notion)
      (· = ZeroOnePermanent) := by
  refine connected_polyTimeOracleProgram_of (queries := fun A => [permanentRow notion A])
    (scaledInfinityAdjacencyPdim_mem_SharpP notion) ?_ (polyTime_permanentDecode notion) ?_ ?_
  · exact ComputableInPolyTime.cons' (polyTime_permanentRow notion) (ComputableInPolyTime.const [])
  · intro A
    simpa only [List.map_cons, List.map_nil] using permanentDecode_correct notion A
  · intro A row hrow
    have hh : row = permanentRow notion A := by simpa using hrow
    rw [hh]
    exact permanentRow_connected notion A

theorem coefficientOracleProgram (notion : PdimNotion) :
    PolyTimeOracleProgram encBoolTable encNat (AnswersConnectedCoefficientBits notion)
      (· = ZeroOnePermanent) :=
  coefficient_polyTimeOracleProgram_of notion (polyTime_permanentRow notion)
    (polyTime_permanentDecode notion) (permanentDecode_correct notion) (permanentRow_connected notion)

/-- The scaled expectation is #P-complete via the shared gadget. -/
theorem scaledPdim_sharpPComplete (notion : PdimNotion) :
    scaledInfinityAdjacencyPdim notion ∈ SharpP adjacencyEncoding ∧
      ∀ (α : Type) (enc : α ↪ List Bool) (f : α → Nat), f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle
          (bitGraph adjacencyEncoding (scaledInfinityAdjacencyPdim notion)) f enc encNat :=
  ⟨scaledInfinityAdjacencyPdim_mem_SharpP notion, fun _ _ _ hf =>
    computableInPolyTimeWithGraphOracle (sharpPHard_of_permanentOracleProgram hf (pdimOracleProgram notion))⟩

/-- The size-specific resolving count is #P-complete via the shared gadget. -/
theorem resolvingCoefficient_sharpPComplete (notion : PdimNotion) :
    resolvingCoefficient notion ∈ SharpP coefficientEncoding ∧
      ∀ (α : Type) (enc : α ↪ List Bool) (f : α → Nat), f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle (bitGraph coefficientEncoding (resolvingCoefficient notion))
          f enc encNat := by
  refine ⟨resolvingCoefficient_mem_SharpP notion, ?_⟩
  intro α enc f hf
  obtain ⟨_, hprogram, rfl⟩ :=
    (sharpPHard_of_permanentOracleProgram hf (coefficientOracleProgram notion)).exists_computableInPolyTimeWithOracle
      (fun G _ k i => answersBits_bitGraph coefficientEncoding _ (G, k) i)
  exact hprogram

/-- The total resolving count is #P-complete via the shared gadget. -/
theorem resolvingSetCount_sharpPComplete (notion : PdimNotion) :
    resolvingSetCount notion ∈ SharpP adjacencyEncoding ∧
      ∀ (α : Type) (enc : α ↪ List Bool) (f : α → Nat), f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding (resolvingSetCount notion))
          f enc encNat :=
  ⟨resolvingSetCount_mem_SharpP notion, fun _ _ _ hf =>
    computableInPolyTimeWithGraphOracle (sharpPHard_of_permanentOracleProgram hf (countOracleProgram notion))⟩

end ProbMetricDimProof.Hardness.Unified
