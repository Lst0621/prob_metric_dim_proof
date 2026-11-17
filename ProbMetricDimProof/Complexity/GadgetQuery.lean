import ProbMetricDimProof.Complexity.GadgetEncoding
import ProbMetricDimProof.Complexity.GadgetRecovery

/-!
# Correctness of the encoded graph queries

An explicit relabeling identifies the Boolean adjacency table with the abstract
connected gadget. The decoder therefore recovers vertex-cover counts from
the actual `scaledAdjacencyPdim` oracle, with no distance-table promise.
-/

namespace ProbMetricDimProof.Hardness

open ProbMetricDimProof.Counting ProbMetricDimProof.Graph

noncomputable def gadgetQueryIso {v e : Nat} (D : EdgeList (Fin v) (Fin e))
    (r j : Nat) (hr : r ≤ e + 1) :
    gadgetGraph (D.copies r) (canonicalQueryCode v e r j hr) ≃g
      adjacencyGraph (gadgetAdjacencyTable (queryParameters D r j)) where
  toEquiv := gadgetVertexEquiv (queryParameters D r j)
  map_rel_iff' := by
    intro x y
    let p := queryParameters D r j
    have hx := gadgetVertexIndex_lt p x
    have hy := gadgetVertexIndex_lt p y
    change adjacent (gadgetAdjacencyTable p) (gadgetVertexIndex x) (gadgetVertexIndex y) = true ↔ _
    simp only [adjacent, gadgetAdjacencyTable_entry p hx hy,
      gadgetAdjacencyTable_entry p hy hx, decodeGadgetVertex_index,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rw [rawGadgetAdj_correct D r j hr, rawGadgetAdj_correct D r j hr]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact h.symm
    · intro h
      refine ⟨?_, Or.inl h⟩
      intro heq
      have heq' : gadgetVertexEquiv p x = gadgetVertexEquiv p y := Fin.ext heq
      exact h.ne ((gadgetVertexEquiv p).injective heq')

theorem gadgetQuery_connected {v e : Nat} (D : EdgeList (Fin v) (Fin e))
    (r j : Nat) (hr : r ≤ e + 1) :
    (adjacencyGraph (gadgetAdjacencyTable (queryParameters D r j))).Connected :=
  (gadgetQueryIso D r j hr).connected_iff.mp (gadgetGraph_connected _ _)

open Classical in
/-- The graph oracle returns precisely the factorial-scaled abstract gadget value. -/
theorem scaledAdjacencyPdim_gadget {v e : Nat} (D : EdgeList (Fin v) (Fin e))
    (r j : Nat) (hr : r ≤ e + 1) :
    ((2 * (landmarkBase v e + j + Fintype.card (Fin v ⊕ (Fin e × Fin r)))).factorial : Rat) *
        pdimClosedForm _ (vertexSystem
          (gadgetGraph (D.copies r) (canonicalQueryCode v e r j hr))).Resolving =
      (scaledAdjacencyPdim (gadgetAdjacencyTable (queryParameters D r j)) : Rat) := by
  have h := factorial_mul_pdimClosedForm_adjacency
    (gadgetAdjacencyTable (queryParameters D r j)) (gadgetQuery_connected D r j hr)
  rw [← vertex_pdimClosedForm_iso (gadgetQueryIso D r j hr)] at h
  simpa [gadgetOrder, queryParameters, Nat.add_assoc] using h

/-- The concrete family of natural answers to the actual adjacency-graph oracle. -/
noncomputable def gadgetAnswers {v e : Nat} (D : EdgeList (Fin v) (Fin e)) : List (List Nat) :=
  (List.range (e + 1)).map fun r => (List.range (v + e * (r + 1))).map fun j =>
    scaledAdjacencyPdim (gadgetAdjacencyTable (queryParameters D (r + 1) j))

/-- Executable postprocessing of graph-oracle answers returns the exact vertex-cover count. -/
theorem recoverVertexCover_gadgetAnswers {v e : Nat} (D : EdgeList (Fin v) (Fin e)) :
    recoverVertexCover v e (gadgetAnswers D) = (D.vertexCoverCount : Rat) := by
  have hvalues : (List.range (e + 1)).map (fun r =>
      recoverCoverConstraint (v + e * (r + 1)) (landmarkBase v e)
        ((gadgetAnswers D).getD r [])) =
      List.ofFn (fun r : Fin (e + 1) =>
        (coverConstraintCount (D.copies (r.val + 1)) : Rat)) := by
    rw [map_range_eq_ofFn]
    congr 1
    funext r
    have hrow := recoverCoverConstraint_eq (D.copies (r.val + 1)) (landmarkBase v e)
      (fun j => scaledAdjacencyPdim
        (gadgetAdjacencyTable (queryParameters D (r.val + 1) j.val))) (by
          intro j
          refine ⟨canonicalQueryCode v e (r.val + 1) j.val (by omega), ?_⟩
          exact scaledAdjacencyPdim_gadget D (r.val + 1) j.val (by omega))
    rw [gadgetAnswers, List.getD_map_range _ _ r.isLt]
    simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      map_range_eq_ofFn, Fin.val_cast] using hrow
  rw [recoverVertexCover, hvalues]
  simpa using recoverTopCoefficient_coverConstraint D

end ProbMetricDimProof.Hardness
