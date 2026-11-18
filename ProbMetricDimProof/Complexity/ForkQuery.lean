import ProbMetricDimProof.Complexity.ForkEncoding
import ProbMetricDimProof.Complexity.ForkRecovery

set_option backward.isDefEq.respectTransparency false

/-! The generated adjacency input is isomorphic to the actual connected fork graph. -/

namespace ProbMetricDimProof.Hardness

open ProbMetricDimProof.Counting ProbMetricDimProof.Graph SimpleGraph
attribute [local instance] Classical.propDecidable

def forkQueryParameters {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat) : GadgetParameters :=
  { queryParameters D r j with m := j }

theorem rawForkIncident_correct {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat)
    (c : ForkColour (Fin e × Fin r)) (u : ForkCore (Fin v) (Fin e × Fin r)) :
    rawForkIncident (forkQueryParameters D r j) (eraseForkColour c) (eraseForkCore u) = true ↔
      forkColourIncident (D.copies r) c u := by
  rcases c with ⟨g, t⟩ | ⟨⟨g, t⟩, b, c⟩ <;>
    rcases u with ⟨a, u⟩ | ⟨⟨h, s⟩, u⟩ | ⟨h, s⟩ <;> (try cases u) <;> (try cases b) <;>
    simp [rawForkIncident, eraseForkColour, eraseForkCore, rawForkEndpoint,
      forkQueryParameters, queryParameters, forkColourIncident, forkChoice, forkArm, forkCentre,
      EdgeList.endpoint, EdgeList.copies, Fin.ext_iff, decide_eq_true_eq]

theorem rawForkMissing_correct {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat)
    (i : ForkCoordinate (Fin v) (Fin e × Fin r) j) (u : ForkCore (Fin v) (Fin e × Fin r)) :
    rawForkMissing (forkQueryParameters D r j) (eraseForkCoordinate i) (eraseForkCore u) = true ↔
      forkMissing (D.copies r) i u := by
  rcases i with _ | (w | (c | s)) <;>
    simp [rawForkMissing, eraseForkCoordinate, forkMissing, rawForkIncident_correct]

theorem rawForkCoreSpoke_correct {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat)
    (u w : ForkCore (Fin v) (Fin e × Fin r)) :
    rawForkCoreSpoke (forkQueryParameters D r j) (eraseForkCore u) (eraseForkCore w) = true ↔
      forkCoreSpoke (D.copies r) u w := by
  rcases u with ⟨a, b⟩ | ⟨⟨g, t⟩, b⟩ | ⟨g, t⟩ <;>
    rcases w with ⟨a', c⟩ | ⟨⟨h, s⟩, c⟩ | ⟨h, s⟩ <;> (try cases b) <;>
    simp [rawForkCoreSpoke, eraseForkCore, rawForkEndpoint, forkQueryParameters,
      queryParameters, forkCoreSpoke, EdgeList.endpoint, EdgeList.copies, Fin.ext_iff,
      decide_eq_true_eq]

theorem rawForkSpoke_correct {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat)
    (u w : ForkVertex (Fin v) (Fin e × Fin r) j) :
    rawForkSpoke (forkQueryParameters D r j) (eraseForkVertex u) (eraseForkVertex w) = true ↔
      forkSpoke (D.copies r) u w := by
  rcases u with _ | (⟨i, _ | b⟩ | u) <;> rcases w with _ | (⟨k, _ | c⟩ | w) <;>
    simp [rawForkSpoke, eraseForkVertex, forkSpoke, rawForkMissing_correct,
      rawForkCoreSpoke_correct, Bool.eq_false_iff]

theorem rawForkAdj_correct {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat)
    (u w : ForkVertex (Fin v) (Fin e × Fin r) j) :
    rawForkAdj (forkQueryParameters D r j) (eraseForkVertex u) (eraseForkVertex w) = true ↔
      (forkGraph (D.copies r) j).Adj u w := by
  simp only [rawForkAdj, Bool.or_eq_true, rawForkSpoke_correct]
  rfl

noncomputable def forkEnumerationEquiv (p : GadgetParameters) :
    Fin (forkAdjacencyTable p).length ≃ ForkVertex (Fin p.v) (Fin p.e × Fin p.r) p.m :=
  (finCongr (by
    simp only [forkAdjacencyTable, List.length_map]
    rw [← map_eraseForkVertices p, List.length_map])).trans
    (List.Nodup.getEquivOfForallMemList (forkTypedVertices p) (forkTypedVertices_nodup p)
      (forkTypedVertices_complete p))

theorem erase_forkEnumerationEquiv (p : GadgetParameters) (i : Fin (forkAdjacencyTable p).length) :
    eraseForkVertex (forkEnumerationEquiv p i) =
      (rawForkVertices p).get ⟨i.val, by simpa [forkAdjacencyTable] using i.isLt⟩ := by
  change eraseForkVertex ((forkTypedVertices p).get ⟨i.val, _⟩) = _
  have hi : i.val < (rawForkVertices p).length := by simpa [forkAdjacencyTable] using i.isLt
  have ht : i.val < (forkTypedVertices p).length := by
    rw [← map_eraseForkVertices p, List.length_map] at hi
    exact hi
  have hh := congrArg (fun xs : List RawForkVertex => xs[i.val]?) (map_eraseForkVertices p)
  simpa [List.getElem?_map, List.getElem?_eq_getElem, hi, ht, List.get_eq_getElem] using hh

theorem forkAdjacencyTable_entry (p : GadgetParameters) {i j : Nat}
    (hi : i < (rawForkVertices p).length) (hj : j < (rawForkVertices p).length) :
    ((forkAdjacencyTable p).getD i []).getD j false =
      rawForkAdj p ((rawForkVertices p).get ⟨i, hi⟩) ((rawForkVertices p).get ⟨j, hj⟩) := by
  simp [forkAdjacencyTable, List.getD, hi, hj, List.get_eq_getElem]

noncomputable def forkQueryIso {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat) :
    adjacencyGraph (forkAdjacencyTable (forkQueryParameters D r j)) ≃g forkGraph (D.copies r) j where
  toEquiv := forkEnumerationEquiv (forkQueryParameters D r j)
  map_rel_iff' := by
    intro i k
    let p := forkQueryParameters D r j
    let E := forkEnumerationEquiv p
    have hi : i.val < (rawForkVertices p).length := by simpa [forkAdjacencyTable] using i.isLt
    have hk : k.val < (rawForkVertices p).length := by simpa [forkAdjacencyTable] using k.isLt
    change (forkGraph (D.copies r) j).Adj (E i) (E k) ↔
      adjacent (forkAdjacencyTable p) i.val k.val = true
    simp only [adjacent, forkAdjacencyTable_entry p hi hk, forkAdjacencyTable_entry p hk hi,
      ← erase_forkEnumerationEquiv p i, ← erase_forkEnumerationEquiv p k,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rw [rawForkAdj_correct D r j, rawForkAdj_correct D r j]
    constructor
    · intro h
      refine ⟨?_, Or.inl h⟩
      intro heq
      exact h.ne (congrArg E (Fin.ext heq))
    · rintro ⟨_, h | h⟩
      · exact h
      · exact h.symm

theorem forkQuery_connected {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat) :
    (adjacencyGraph (forkAdjacencyTable (forkQueryParameters D r j))).Connected :=
  (forkQueryIso D r j).connected_iff.mpr (forkGraph_connected (D.copies r) j)

theorem scaledAdjacencyEdgePdim_fork {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat) :
    ((Fintype.card (ForkVertex (Fin v) (Fin e × Fin r) j) - 1).factorial : Rat) *
      pdimClosedForm _ (edgeSystem (forkGraph (D.copies r) j)).Resolving =
        (scaledAdjacencyEdgePdim (forkAdjacencyTable (forkQueryParameters D r j)) : Rat) := by
  have hh := factorial_mul_edgeMixed_pdimClosedForm_adjacency .edge
    (forkAdjacencyTable (forkQueryParameters D r j)) (forkQuery_connected D r j)
  have hc := Fintype.card_congr (forkQueryIso D r j).toEquiv
  simp only [Fintype.card_fin] at hc
  change _ * pdimClosedForm _ (edgeSystem _).Resolving = _ at hh
  rw [edge_pdimClosedForm_iso (forkQueryIso D r j), hc] at hh
  exact hh

theorem scaledAdjacencyMixedPdim_fork {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat) :
    ((Fintype.card (ForkVertex (Fin v) (Fin e × Fin r) j) - 1).factorial : Rat) *
      pdimClosedForm _ (mixedSystem (forkGraph (D.copies r) j)).Resolving =
        (scaledAdjacencyMixedPdim (forkAdjacencyTable (forkQueryParameters D r j)) : Rat) := by
  have hh := factorial_mul_edgeMixed_pdimClosedForm_adjacency .mixed
    (forkAdjacencyTable (forkQueryParameters D r j)) (forkQuery_connected D r j)
  have hc := Fintype.card_congr (forkQueryIso D r j).toEquiv
  simp only [Fintype.card_fin] at hc
  change _ * pdimClosedForm _ (mixedSystem _).Resolving = _ at hh
  have hi := mixedPDimClosedForm_iso (forkQueryIso D r j)
  change pdimClosedForm _ (mixedSystem _).Resolving = pdimClosedForm _ (mixedSystem _).Resolving at hi
  rw [hi, hc] at hh
  exact hh

/-- Natural oracle answers for the complete family of fork queries. -/
noncomputable def forkAnswers {v e : Nat} (notion : EdgeMixedNotion)
    (D : EdgeList (Fin v) (Fin e)) : List (List Nat) :=
  (List.range (e + 1)).map fun r =>
    (List.range (forkProfileFactor notion * (v + e * (r + 1)))).map fun j =>
      scaledAdjacencyEdgeMixedPdim notion
        (forkAdjacencyTable (forkQueryParameters D (r + 1) j))

/-- Exact recovery from the actual adjacency-graph oracle. -/
theorem recoverForkVertexCover_forkAnswers {v e : Nat} (notion : EdgeMixedNotion)
    (D : EdgeList (Fin v) (Fin e)) :
    recoverForkVertexCover notion v e (forkAnswers notion D) = (D.vertexCoverCount : Rat) := by
  classical
  have hvalues : (List.range (e + 1)).map (fun r =>
      recoverForkConstraint notion v (e * (r + 1)) ((forkAnswers notion D).getD r [])) =
      List.ofFn (fun r : Fin (e + 1) =>
        (coverConstraintCount (D.copies (r.val + 1)) : Rat)) := by
    rw [map_range_eq_ofFn]
    congr 1
    funext r
    rw [forkAnswers, List.getD_map_range _ _ r.isLt]
    cases notion with
    | edge =>
      have hh := recoverForkConstraint_edge_eq (D.copies (r.val + 1))
        ((List.range (v + e * (r.val + 1))).map fun j => scaledAdjacencyEdgePdim
          (forkAdjacencyTable (forkQueryParameters D (r.val + 1) j))) (by
          intro j hj
          have hj' : j < v + e * (r.val + 1) := by simpa using hj
          rw [List.getD_map_range _ _ hj']
          convert scaledAdjacencyEdgePdim_fork D (r.val + 1) j using 1; congr!)
      simp only [forkProfileFactor, Nat.one_mul, Fintype.card_fin, Fintype.card_prod] at hh ⊢
      convert hh using 1; congr!
    | mixed =>
      have hh := recoverForkConstraint_mixed_eq (D.copies (r.val + 1))
        ((List.range (2 * (v + e * (r.val + 1)))).map fun j => scaledAdjacencyMixedPdim
          (forkAdjacencyTable (forkQueryParameters D (r.val + 1) j))) (by
          intro j hj
          have hj' : j < 2 * (v + e * (r.val + 1)) := by simpa using hj
          rw [List.getD_map_range _ _ hj']
          convert scaledAdjacencyMixedPdim_fork D (r.val + 1) j using 1; congr!)
      simp only [forkProfileFactor, Fintype.card_fin, Fintype.card_prod] at hh ⊢
      convert hh using 1; congr!
  rw [recoverForkVertexCover, hvalues]
  simpa using recoverTopCoefficient_coverConstraint D

end ProbMetricDimProof.Hardness
