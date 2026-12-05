import ProbMetricDimProof.Complexity.ResolvingCounts
import ProbMetricDimProof.Complexity.InfinityCompleteness

set_option backward.isDefEq.respectTransparency false

/-!
# The coefficients of the resolving polynomial are #P-complete

The scaled expectation is a fixed linear combination of the coefficients of the resolving
polynomial: `(n - 1)! pdim = Σ_k k! (n - 1 - k)! (C(n, k) - R_k)`. So every pdim query of the
existing reductions can be replaced by the `n` coefficient queries `(G, 0), …, (G, n - 1)`, followed
by this combination. CSLib substitutes oracles only for Boolean outputs, so the program is built
directly: each pdim query row becomes one row of coefficient queries per graph.
-/

namespace ProbMetricDimProof.Counting

open Turing.MultiTapeTM Cslib.Complexity
open scoped BigOperators Nat

attribute [local instance] Classical.propDecidable

/-- `Σ_{k<n} k! (n - 1 - k)! (C(n, k) - R_k)` for the list `R_0, …, R_{n-1}`. -/
def pdimFromCoefficients (cs : List Nat) : Nat :=
  ((List.range cs.length).map fun k =>
    k ! * (cs.length - 1 - k)! * (cs.length.choose k - cs.getD k 0)).sum

theorem list_sum_map_range (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]

theorem pdimFromCoefficients_eq (notion : PdimNotion) (A : List (List Bool)) :
    pdimFromCoefficients ((List.range A.length).map fun k => resolvingCoefficient notion (A, k)) =
      scaledInfinityAdjacencyPdim notion A := by
  apply Nat.cast_injective (R := Rat)
  have hfac := factorial_mul_pdimClosedForm (extendedSystem notion A).Resolving
  rw [Fintype.card_fin] at hfac
  rw [← factorial_mul_extended_pdimClosedForm_adjacency, hfac]
  congr 1
  rw [pdimFromCoefficients, List.length_map, List.length_range, list_sum_map_range,
    scaledProfileSum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map, List.getElem_range]
  congr 1
  have h := resolvingCount_add_nonResolvingCount (extendedSystem notion A).Resolving k
  rw [Fintype.card_fin] at h
  rw [resolvingCoefficient]
  convert Nat.sub_eq_of_eq_add' h.symm using 2

@[fun_prop]
theorem polyTime_pdimFromCoefficients :
    ComputableInPolyTime pdimFromCoefficients (encList encNat) encNat := by
  unfold pdimFromCoefficients
  fun_prop

end ProbMetricDimProof.Counting

namespace ProbMetricDimProof.Hardness

open Cslib.Complexity Turing.MultiTapeTM
open ProbMetricDimProof.Counting

/-- Only bits of coefficients of connected graphs are constrained. -/
def AnswersConnectedCoefficientBits (notion : PdimNotion) (O : Set (List Bool)) : Prop :=
  ∀ G : List (List Bool), (adjacencyGraph G).Connected → ∀ k i,
    encProd coefficientEncoding encNat ((G, k), i) ∈ O ↔
      (resolvingCoefficient notion (G, k)).testBit i

/-- One row of coefficient queries per graph of a pdim query row. -/
def coefficientQueries (row : List (List (List Bool))) : List (List (List (List Bool) × Nat)) :=
  row.map fun G => (List.range G.length).map fun k => (G, k)

/-- The single pdim answer row rebuilt from the coefficient answers. -/
def coefficientAnswerRow (answers : List (List Nat)) : List (List Nat) :=
  [answers.map pdimFromCoefficients]

theorem coefficientQueries_entry (row : List (List (List Bool))) {r j : Nat}
    (hr : r < (coefficientQueries row).length)
    (hj : j < ((coefficientQueries row).getD r []).length) (dummy : List (List Bool) × Nat) :
    ∃ G ∈ row, ((coefficientQueries row).getD r []).getD j dummy = (G, j) := by
  have hr' : r < row.length := by simpa [coefficientQueries] using hr
  refine ⟨row[r], List.getElem_mem hr', ?_⟩
  have hrow : (coefficientQueries row).getD r [] =
      (List.range row[r].length).map fun k => (row[r], k) := by
    rw [List.getD_eq_getElem _ _ hr]
    simp only [coefficientQueries, List.getElem_map]
  rw [hrow] at hj ⊢
  rw [List.getD_eq_getElem _ _ hj, List.getElem_map, List.getElem_range]

/-- Replace the pdim queries of a one-row connected program by coefficient queries. -/
theorem coefficient_polyTimeOracleProgram_of (notion : PdimNotion) {α : Type}
    {enc : α ↪ List Bool} {f : α → Nat} {row : α → List (List (List Bool))}
    {decode : α → List (List Nat) → Nat}
    (hrow : ComputableInPolyTime row enc (encList adjacencyEncoding))
    (hdecode : ComputableInPolyTime (fun p : α × List (List Nat) => decode p.1 p.2)
      (encProd enc (encList (encList encNat))) encNat)
    (hcorrect : ∀ a, decode a [(row a).map (scaledInfinityAdjacencyPdim notion)] = f a)
    (hconnected : ∀ a, ∀ G ∈ row a, (adjacencyGraph G).Connected) :
    PolyTimeOracleProgram enc encNat (AnswersConnectedCoefficientBits notion) (· = f) := by
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow (resolvingCoefficient_mem_SharpP notion)
  refine batchReduction_polyTimeOracleProgram (queries := fun a => coefficientQueries (row a))
    (decode := fun a answers => decode a (coefficientAnswerRow answers))
    coefficientEncoding p ([[false]], 0) (resolvingCoefficient notion) hp ?_ ?_ ?_ ?_
  · unfold coefficientQueries coefficientEncoding adjacencyEncoding at *
    fun_prop
  · unfold coefficientAnswerRow
    exact hdecode.comp (g := fun x : α × List (List Nat) =>
      (x.1, [x.2.map pdimFromCoefficients])) (by fun_prop)
  · intro a
    rw [← hcorrect a]
    congr 1
    simp only [coefficientAnswerRow, coefficientQueries, List.map_map, List.cons.injEq, and_true]
    apply List.map_congr_left
    intro G _
    simp only [Function.comp_def, List.map_map]
    exact pdimFromCoefficients_eq notion G
  · intro O hO a r hr j hj i
    obtain ⟨G, hG, hentry⟩ := coefficientQueries_entry (row a) hr hj ([[false]], 0)
    rw [hentry]
    exact hO G (hconnected a G hG) j i

theorem scaledInfinity_map_eq_of_connected (notion : PdimNotion) {row : List (List (List Bool))}
    (h : ∀ G ∈ row, (adjacencyGraph G).Connected) :
    row.map (scaledInfinityAdjacencyPdim notion) = row.map (connectedScaledPdim notion) :=
  List.map_congr_left fun G hG => scaledInfinityAdjacencyPdim_eq_connected notion G (h G hG)

theorem polyTime_permanentRow :
    ComputableInPolyTime (fun A => coverProfileRow (permanentCoverInput A) (permanentCopies A))
      encBoolTable (encList adjacencyEncoding) := by
  have h := polyTime_coverProfileRow.comp
    (polyTime_permanentCoverInput.prod polyTime_permanentCopies)
  exact h

theorem polyTime_forkPermanentRow (notion : EdgeMixedNotion) :
    ComputableInPolyTime
      (fun A => forkProfileRow notion (permanentCoverInput A) (permanentCopies A))
      encBoolTable (encList adjacencyEncoding) := by
  have h := (polyTime_forkProfileRow notion).comp
    (polyTime_permanentCoverInput.prod polyTime_permanentCopies)
  exact h

theorem permanentDecode_infinityRow (A : List (List Bool)) :
    permanentDecode A [(coverProfileRow (permanentCoverInput A) (permanentCopies A)).map
      (scaledInfinityAdjacencyPdim .vertex)] = ZeroOnePermanent A := by
  rw [scaledInfinity_map_eq_of_connected .vertex
    (coverProfileRow_connected (permanentCoverInput A)
      (graphCoverInput_valid (trueCells A).length (cellConflictAdj A)) (permanentCopies A))]
  have h := permanentReduction_correct A
  simp only [permanentQueries, List.replicate_succ, List.replicate_zero, List.map_cons,
    List.map_nil] at h
  exact h

theorem forkPermanentDecode_infinityRow (notion : EdgeMixedNotion) (pn : PdimNotion)
    (hpn : connectedScaledPdim pn = scaledAdjacencyEdgeMixedPdim notion) (A : List (List Bool)) :
    forkPermanentDecode notion A [(forkProfileRow notion (permanentCoverInput A)
      (permanentCopies A)).map (scaledInfinityAdjacencyPdim pn)] = ZeroOnePermanent A := by
  rw [scaledInfinity_map_eq_of_connected pn
    (forkProfileRow_connected notion (permanentCoverInput A)
      (graphCoverInput_valid (trueCells A).length (cellConflictAdj A)) (permanentCopies A)), hpn]
  have h := forkPermanentReduction_correct notion A
  simp only [forkPermanentQueries, List.replicate_succ, List.replicate_zero, List.map_cons,
    List.map_nil] at h
  exact h

/-- The permanent with a coefficient oracle, for each notion. -/
theorem coefficientPermanent_polyTimeOracleProgram (notion : PdimNotion) :
    PolyTimeOracleProgram encBoolTable encNat (AnswersConnectedCoefficientBits notion)
      (· = ZeroOnePermanent) := by
  cases notion with
  | vertex =>
    exact coefficient_polyTimeOracleProgram_of .vertex polyTime_permanentRow
      polyTime_permanentDecode permanentDecode_infinityRow
      (fun _ => coverProfileRow_connected _ (graphCoverInput_valid _ _) _)
  | edge =>
    exact coefficient_polyTimeOracleProgram_of .edge (polyTime_forkPermanentRow .edge)
      (polyTime_forkPermanentDecode .edge) (forkPermanentDecode_infinityRow .edge .edge rfl)
      (fun _ => forkProfileRow_connected .edge _ (graphCoverInput_valid _ _) _)
  | mixed =>
    exact coefficient_polyTimeOracleProgram_of .mixed (polyTime_forkPermanentRow .mixed)
      (polyTime_forkPermanentDecode .mixed) (forkPermanentDecode_infinityRow .mixed .mixed rfl)
      (fun _ => forkProfileRow_connected .mixed _ (graphCoverInput_valid _ _) _)

theorem resolvingCoefficient_sharpPHard (notion : PdimNotion) {α : Type} {enc : α ↪ List Bool}
    {f : α → Nat} (hf : f ∈ SharpP enc) :
    ComputableInPolyTimeWithOracle (bitGraph coefficientEncoding (resolvingCoefficient notion))
      f enc encNat := by
  obtain ⟨_, hprogram, rfl⟩ :=
    (sharpPHard_of_permanentOracleProgram hf
      (coefficientPermanent_polyTimeOracleProgram notion)).exists_computableInPolyTimeWithOracle
      (fun G _ k i => answersBits_bitGraph coefficientEncoding _ (G, k) i)
  exact hprogram

/-- **The coefficients of the resolving polynomial are #P-complete**, for each notion, under
CSLib's polynomial-time bit-oracle reductions. -/
theorem resolvingCoefficient_sharpPComplete (notion : PdimNotion) :
    resolvingCoefficient notion ∈ SharpP coefficientEncoding ∧
      ∀ (α : Type) (enc : α ↪ List Bool) (f : α → Nat), f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle (bitGraph coefficientEncoding (resolvingCoefficient notion))
          f enc encNat :=
  ⟨resolvingCoefficient_mem_SharpP notion, fun _ _ _ hf => resolvingCoefficient_sharpPHard notion hf⟩

end ProbMetricDimProof.Hardness
