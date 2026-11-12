import ProbMetricDimProof.Graph.MatrixData
import ProbMetricDimProof.Graph.MatrixObjects
import ProbMetricDimProof.Graph.DisjointUnion
import ProbMetricDimProof.Graph.Isomorphism

/-!
# Soundness of finite distance-matrix certificates

The predecessor and edge-Lipschitz checks identify the vertex block with
actual shortest-path distances. The edge enumeration and minimum-distance
checks then identify the entire mixed observation system with the table.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph

attribute [local instance] Classical.propDecidable

variable {n m : Nat} {G : SimpleGraph (Fin n)}
  {ends : Fin m → Fin n × Fin n} {D : Fin (n + m) → Fin n → Nat}

theorem certified_edist (C : DistanceMatrixCertificate G ends D) (u v : Fin n) :
    G.edist u v = (D (Fin.castAdd m u) v : ℕ∞) :=
  disjointUnion_edist_eq_table G (fun u v => D (Fin.castAdd m u) v)
    C.zero C.predecessor C.edge_lipschitz u v

theorem certified_connected (C : DistanceMatrixCertificate G ends D) : G.Connected := by
  letI : Nonempty (Fin n) := ⟨⟨0, C.positive⟩⟩
  refine ⟨fun u v => ?_⟩
  apply SimpleGraph.reachable_of_edist_ne_top
  rw [certified_edist C]
  simp

/-- Every proposed vertex-distance entry is certified against Mathlib's
shortest-path distance, rather than assumed as an observation definition. -/
theorem certified_vertex_dist (C : DistanceMatrixCertificate G ends D) (u v : Fin n) :
    G.dist u v = D (Fin.castAdd m u) v := by
  have h := ((certified_connected C) u v).coe_dist_eq_edist.trans (certified_edist C u v)
  exact_mod_cast h

theorem certified_vertex_observation (C : DistanceMatrixCertificate G ends D)
    (s v : Fin n) : (vertexSystem G).dist s v = D (Fin.castAdd m v) s := by
  change G.dist s v = _
  rw [SimpleGraph.dist_comm]
  exact certified_vertex_dist C v s

theorem certified_edge_observation (C : DistanceMatrixCertificate G ends D)
    (s : Fin n) (e : Fin m) :
    edgeDist G s (edgeOfAdj G (C.edge_valid e)) = D (Fin.natAdd n e) s := by
  rw [edgeDist_edgeOfAdj, C.edge_distances]
  change min ((vertexSystem G).dist s (ends e).1) ((vertexSystem G).dist s (ends e).2) = _
  rw [certified_vertex_observation C, certified_vertex_observation C]

theorem certified_vertex_resolving_iff (C : DistanceMatrixCertificate G ends D)
    (S : Finset (Fin n)) :
    (vertexSystem G).Resolving S ↔ vertexMatrixResolves D S := by
  change (∀ x y : Fin n, x ≠ y → ∃ s ∈ S, (vertexSystem G).dist s x ≠
    (vertexSystem G).dist s y) ↔
    (∀ x y : Fin n, x ≠ y → ∃ s ∈ S, D (Fin.castAdd m x) s ≠ D (Fin.castAdd m y) s)
  simp_rw [certified_vertex_observation C]

theorem certified_mixed_observation (C : DistanceMatrixCertificate G ends D)
    (s : Fin n) (i : Fin (n + m)) :
    (mixedSystem G).dist s (certifiedObjectEquiv C i) = D i s := by
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  cases x with
  | inl v =>
    rw [finSumFinEquiv_apply_left, certifiedObjectEquiv_vertex]
    exact certified_vertex_observation C s v
  | inr e =>
    rw [finSumFinEquiv_apply_right, certifiedObjectEquiv_edge]
    exact certified_edge_observation C s e

/-- Kernel-checked row separation is exactly mixed resolution of the actual
graph: every vertex and edge is represented, with its actual distance. -/
theorem certified_mixed_resolving_iff (C : DistanceMatrixCertificate G ends D)
    (S : Finset (Fin n)) : MixedResolving G S ↔ matrixResolves D S := by
  have h := ResolverSystem.resolving_equiv
    (matrixSystem D) (mixedSystem G) (Equiv.refl (Fin n)) (certifiedObjectEquiv C)
    (fun s i => certified_mixed_observation C s i) S
  simpa [MixedResolving, matrixResolves] using h.symm

theorem certified_edge_resolving_iff (C : DistanceMatrixCertificate G ends D)
    (S : Finset (Fin n)) : (edgeSystem G).Resolving S ↔ edgeMatrixResolves D S := by
  have h := ResolverSystem.resolving_equiv
    (edgeMatrixSystem D) (edgeSystem G) (Equiv.refl (Fin n)) (certifiedEdgeEquiv C)
    (fun s e => by
      simp only [Equiv.refl_apply, certifiedEdgeEquiv_apply]
      exact certified_edge_observation C s e) S
  simpa [edgeMatrixResolves] using h.symm

end ProbMetricDimProof.Graph
