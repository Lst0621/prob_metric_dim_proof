import ProbMetricDimProof.Graph.MatrixData

/-!
# Certified row labels enumerate the actual graph objects

The edge-label checks ensure that every graph edge occurs exactly once.
Consequently the vertex and edge rows together are bijective with the mixed
objects of the graph. No distance computation is used in this equivalence.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph

variable {n m : Nat} {G : SimpleGraph (Fin n)}
    {ends : Fin m → Fin n × Fin n} {D : Fin (n + m) → Fin n → Nat}

def certifiedEdgeMap (C : DistanceMatrixCertificate G ends D) (e : Fin m) : G.edgeSet :=
  edgeOfAdj G (C.edge_valid e)

theorem certifiedEdgeMap_injective (C : DistanceMatrixCertificate G ends D) :
    Function.Injective (certifiedEdgeMap C) := by
  intro e f hef
  apply C.edge_unique e f
  exact congrArg Subtype.val hef

theorem certifiedEdgeMap_surjective (C : DistanceMatrixCertificate G ends D) :
    Function.Surjective (certifiedEdgeMap C) := by
  intro e
  obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
  obtain ⟨i, hi⟩ := C.edge_complete u v huv
  exact ⟨i, Subtype.ext hi.symm⟩

/-- The certified edge rows enumerate the unordered adjacent pairs exactly once. -/
noncomputable def certifiedEdgeEquiv (C : DistanceMatrixCertificate G ends D) :
    Fin m ≃ G.edgeSet :=
  Equiv.ofBijective (certifiedEdgeMap C)
    ⟨certifiedEdgeMap_injective C, certifiedEdgeMap_surjective C⟩

@[simp] theorem certifiedEdgeEquiv_apply (C : DistanceMatrixCertificate G ends D) (e : Fin m) :
    certifiedEdgeEquiv C e = edgeOfAdj G (C.edge_valid e) := rfl

def mixedObjectSumEquiv {V : Type*} (K : SimpleGraph V) :
    V ⊕ K.edgeSet ≃ MixedObject K where
  toFun := Sum.elim ResolverSystem.MixedObj.vertex ResolverSystem.MixedObj.edge
  invFun
    | .vertex v => Sum.inl v
    | .edge e => Sum.inr e
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- All rows of the rectangular table are in bijection with the graph's actual
vertex and edge objects. -/
noncomputable def certifiedObjectEquiv (C : DistanceMatrixCertificate G ends D) :
    Fin (n + m) ≃ MixedObject G :=
  finSumFinEquiv.symm |>.trans
    (Equiv.sumCongr (Equiv.refl (Fin n)) (certifiedEdgeEquiv C)) |>.trans
      (mixedObjectSumEquiv G)

@[simp] theorem certifiedObjectEquiv_vertex (C : DistanceMatrixCertificate G ends D)
    (v : Fin n) :
    certifiedObjectEquiv C (Fin.castAdd m v) = ResolverSystem.MixedObj.vertex v := by
  simp [certifiedObjectEquiv, mixedObjectSumEquiv]

@[simp] theorem certifiedObjectEquiv_edge (C : DistanceMatrixCertificate G ends D)
    (e : Fin m) :
    certifiedObjectEquiv C (Fin.natAdd n e) =
      ResolverSystem.MixedObj.edge (edgeOfAdj G (C.edge_valid e)) := by
  simp [certifiedObjectEquiv, mixedObjectSumEquiv]

end ProbMetricDimProof.Graph
