import ProbMetricDimProof.Complexity.GadgetEncoding
import ProbMetricDimProof.Complexity.GadgetRecovery

/-!
# Correctness of the encoded graph queries

An explicit relabeling identifies the Boolean adjacency table with the abstract
connected gadget. The decoder therefore recovers the cover-constraint profile from
the actual `scaledAdjacencyPdim` oracle, with no distance-table promise.
-/

namespace ProbMetricDimProof.Hardness

open ProbMetricDimProof.Counting ProbMetricDimProof.Graph

noncomputable def gadgetQueryIso {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat) :
    gadgetGraph (D.copies r) (canonicalQueryCode v e r j) ≃g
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
    rw [rawGadgetAdj_correct D r j, rawGadgetAdj_correct D r j]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact h.symm
    · intro h
      refine ⟨?_, Or.inl h⟩
      intro heq
      have heq' : gadgetVertexEquiv p x = gadgetVertexEquiv p y := Fin.ext heq
      exact h.ne ((gadgetVertexEquiv p).injective heq')

theorem gadgetQuery_connected {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat) :
    (adjacencyGraph (gadgetAdjacencyTable (queryParameters D r j))).Connected :=
  (gadgetQueryIso D r j).connected_iff.mp (gadgetGraph_connected _ _)

open Classical in
/-- The graph oracle returns precisely the factorial-scaled abstract gadget value. -/
theorem scaledAdjacencyPdim_gadget {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat) :
    ((2 * (landmarkBase v e r + j + (v + e * r))).factorial : Rat) *
        pdimClosedForm _ (vertexSystem
          (gadgetGraph (D.copies r) (canonicalQueryCode v e r j))).Resolving =
      (scaledAdjacencyPdim (gadgetAdjacencyTable (queryParameters D r j)) : Rat) := by
  have h := factorial_mul_pdimClosedForm_adjacency
    (gadgetAdjacencyTable (queryParameters D r j)) (gadgetQuery_connected D r j)
  rw [← vertex_pdimClosedForm_iso (gadgetQueryIso D r j)] at h
  simpa [gadgetOrder, queryParameters, Nat.add_assoc] using h

/-- The natural answers of the actual graph oracle to one row of gadget queries. -/
noncomputable def gadgetAnswers {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r : Nat) : List Nat :=
  (List.range (v + e * r)).map fun j =>
    scaledAdjacencyPdim (gadgetAdjacencyTable (queryParameters D r j))

/-- Postprocessing the graph-oracle answers returns the exact cover-constraint profile. -/
theorem recoverCoverProfile_gadgetAnswers {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r : Nat) :
    recoverCoverProfile (v + e * r) (landmarkBase v e r) (gadgetAnswers D r) =
      (List.range (v + e * r)).map fun k =>
        (resolvingCount (Fin v ⊕ (Fin e × Fin r)) (coverConstraint (D.copies r)) k : Rat) :=
  recoverCoverProfile_eq (D.copies r) (M := v + e * r) (by simp) (landmarkBase v e r) _
    (fun j _ => ⟨canonicalQueryCode v e r j, scaledAdjacencyPdim_gadget D r j⟩)

end ProbMetricDimProof.Hardness
