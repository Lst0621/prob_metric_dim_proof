import ProbMetricDimProof.Complexity.RectangularMembership
import ProbMetricDimProof.Complexity.EdgeEnumeration

set_option backward.isDefEq.respectTransparency true

/-!
# Machine-based #P membership for edge and mixed probabilistic dimension

Distances have the same unique certificate as in `GraphMembership`. Canonical
edge enumeration and the certified rectangular-matrix bridge identify every
object with an actual graph edge or vertex. Scaling uses the number of sampled
vertices, independently of the number of objects. Empty and disconnected
inputs return zero, as for the standard graph counting problem.
-/

namespace ProbMetricDimProof.Counting

open Turing.MultiTapeTM Cslib.Complexity
open scoped BigOperators

attribute [local instance] Classical.propDecidable

inductive EdgeMixedNotion where
  | edge
  | mixed
  deriving DecidableEq

def edgeObservationRows (A : List (List Bool)) (D : List (List Nat)) : List (List Nat) :=
  (adjacencyEdges A).map fun p =>
    (List.range A.length).map fun s => min (entry D p.1 s) (entry D p.2 s)

def vertexObservationRows (A : List (List Bool)) (D : List (List Nat)) : List (List Nat) :=
  (List.range A.length).map fun v => (List.range A.length).map fun s => entry D v s

def mixedObservationRows (A : List (List Bool)) (D : List (List Nat)) : List (List Nat) :=
  vertexObservationRows A D ++ edgeObservationRows A D

def edgeMixedRows (notion : EdgeMixedNotion) (A : List (List Bool)) (D : List (List Nat)) :
    List (List Nat) :=
  match notion with
  | .edge => edgeObservationRows A D
  | .mixed => mixedObservationRows A D

@[simp] theorem length_edgeObservationRows (A : List (List Bool)) (D : List (List Nat)) :
    (edgeObservationRows A D).length = (adjacencyEdges A).length := by
  simp [edgeObservationRows]

@[simp] theorem length_vertexObservationRows (A : List (List Bool)) (D : List (List Nat)) :
    (vertexObservationRows A D).length = A.length := by
  simp [vertexObservationRows]

@[simp] theorem length_mixedObservationRows (A : List (List Bool)) (D : List (List Nat)) :
    (mixedObservationRows A D).length = A.length + (adjacencyEdges A).length := by
  simp [mixedObservationRows]

theorem entry_edgeObservationRows (A : List (List Bool)) (D : List (List Nat))
    (e : Fin (adjacencyEdges A).length) (s : Fin A.length) :
    entry (edgeObservationRows A D) e s =
      min (entry D (adjacencyEdgeEnds A e).1 s) (entry D (adjacencyEdgeEnds A e).2 s) := by
  simp [entry, edgeObservationRows, adjacencyEdgeEnds, List.getD, List.get_eq_getElem,
    e.isLt, s.isLt]

theorem entry_vertexObservationRows (A : List (List Bool)) (D : List (List Nat))
    (v s : Fin A.length) : entry (vertexObservationRows A D) v s = entry D v s := by
  simp [entry, vertexObservationRows, List.getD, v.isLt, s.isLt]

def edgeMixedMatrix (A : List (List Bool)) (D : List (List Nat)) :
    Fin (A.length + (adjacencyEdges A).length) → Fin A.length → Nat :=
  Fin.addCases (fun v s => entry D v s) (fun e s =>
    min (entry D (adjacencyEdgeEnds A e).1 s) (entry D (adjacencyEdgeEnds A e).2 s))

theorem entry_mixedObservationRows (A : List (List Bool)) (D : List (List Nat))
    (i : Fin (A.length + (adjacencyEdges A).length)) (s : Fin A.length) :
    entry (mixedObservationRows A D) i s = edgeMixedMatrix A D i s := by
  refine Fin.addCases (fun v => ?_) (fun e => ?_) i
  · change ((vertexObservationRows A D ++ edgeObservationRows A D).getD v.val []).getD s 0 = _
    rw [List.getD_append _ _ _ _ (by simp)]
    simpa [edgeMixedMatrix, entry] using entry_vertexObservationRows A D v s
  · change ((vertexObservationRows A D ++ edgeObservationRows A D).getD
        (A.length + e.val) []).getD s 0 = _
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp only [length_vertexObservationRows, Nat.add_sub_cancel_left]
    simpa [edgeMixedMatrix, entry] using entry_edgeObservationRows A D e s

theorem edgeMixedMatrixCertificate (A : List (List Bool)) (D : List (List Nat))
    (h : verifyDistances A D = true) :
    Graph.DistanceMatrixCertificate (adjacencyGraph A) (adjacencyEdgeEnds A)
      (edgeMixedMatrix A D) where
  positive := ((verifyDistances_iff A D).mp h).1
  zero u v := by
    simpa [edgeMixedMatrix] using ((verifyDistances_iff A D).mp h).2.zero u v
  predecessor u v huv := by
    simpa [edgeMixedMatrix] using ((verifyDistances_iff A D).mp h).2.predecessor u v huv
  edge_lipschitz u w v huw := by
    simpa [edgeMixedMatrix] using ((verifyDistances_iff A D).mp h).2.edge_lipschitz u w v huw
  edge_valid := adjacencyEdgeEnds_valid A
  edge_complete := adjacencyEdgeEnds_complete A
  edge_unique := adjacencyEdgeEnds_unique A
  edge_distances e s := by simp [edgeMixedMatrix]

def EdgeMixedObject (notion : EdgeMixedNotion) (A : List (List Bool)) : Type :=
  match notion with
  | .edge => (adjacencyGraph A).edgeSet
  | .mixed => Graph.MixedObject (adjacencyGraph A)

noncomputable def edgeMixedSystem (notion : EdgeMixedNotion) (A : List (List Bool)) :
    ResolverSystem (Fin A.length) (EdgeMixedObject notion A) :=
  match notion with
  | .edge => Graph.edgeSystem (adjacencyGraph A)
  | .mixed => Graph.mixedSystem (adjacencyGraph A)

theorem edge_rows_resolving_iff (A : List (List Bool)) (D : List (List Nat))
    (h : verifyDistances A D = true) (S : Finset (Fin A.length)) :
    (rectangularObservationSystem A.length (edgeObservationRows A D)).Resolving S ↔
      (Graph.edgeSystem (adjacencyGraph A)).Resolving S := by
  let C := edgeMixedMatrixCertificate A D h
  let e := (finCongr (length_edgeObservationRows A D)).trans (Graph.certifiedEdgeEquiv C)
  have hd : ∀ s i, (Graph.edgeSystem (adjacencyGraph A)).dist s (e i) =
      (rectangularObservationSystem A.length (edgeObservationRows A D)).dist s i := by
    intro s i
    change Graph.edgeDist (adjacencyGraph A) s
      (Graph.edgeOfAdj _ (C.edge_valid (finCongr (length_edgeObservationRows A D) i))) = _
    rw [Graph.certified_edge_observation C]
    simpa [edgeMixedMatrix, rectangularObservationSystem] using
      (entry_edgeObservationRows A D (finCongr (length_edgeObservationRows A D) i) s).symm
  have hh := ResolverSystem.resolving_equiv
    (rectangularObservationSystem A.length (edgeObservationRows A D))
    (Graph.edgeSystem (adjacencyGraph A)) (Equiv.refl _) e hd S
  simpa using hh

theorem mixed_rows_resolving_iff (A : List (List Bool)) (D : List (List Nat))
    (h : verifyDistances A D = true) (S : Finset (Fin A.length)) :
    (rectangularObservationSystem A.length (mixedObservationRows A D)).Resolving S ↔
      (Graph.mixedSystem (adjacencyGraph A)).Resolving S := by
  let C := edgeMixedMatrixCertificate A D h
  let e := (finCongr (length_mixedObservationRows A D)).trans (Graph.certifiedObjectEquiv C)
  have hd : ∀ s i, (Graph.mixedSystem (adjacencyGraph A)).dist s (e i) =
      (rectangularObservationSystem A.length (mixedObservationRows A D)).dist s i := by
    intro s i
    rw [show e i = Graph.certifiedObjectEquiv C (finCongr (length_mixedObservationRows A D) i)
      from rfl, Graph.certified_mixed_observation C]
    exact (entry_mixedObservationRows A D (finCongr (length_mixedObservationRows A D) i) s).symm
  have hh := ResolverSystem.resolving_equiv
    (rectangularObservationSystem A.length (mixedObservationRows A D))
    (Graph.mixedSystem (adjacencyGraph A)) (Equiv.refl _) e hd S
  simpa using hh

theorem edgeMixed_rows_resolving_iff (notion : EdgeMixedNotion)
    (A : List (List Bool)) (D : List (List Nat)) (h : verifyDistances A D = true)
    (S : Finset (Fin A.length)) :
    (rectangularObservationSystem A.length (edgeMixedRows notion A D)).Resolving S ↔
      (edgeMixedSystem notion A).Resolving S := by
  cases notion with
  | edge => exact edge_rows_resolving_iff A D h S
  | mixed => exact mixed_rows_resolving_iff A D h S

theorem edgeMixedTableCount_eq (notion : EdgeMixedNotion)
    (A : List (List Bool)) (D : List (List Nat)) (h : verifyDistances A D = true) :
    (rectangularTableCount A.length (edgeMixedRows notion A D) : Rat) =
      ((A.length - 1).factorial : Rat) *
        pdimClosedForm (Fin A.length) (edgeMixedSystem notion A).Resolving := by
  classical
  rw [← factorial_mul_pdimClosedForm_rectangular,
    pdimClosedForm_congr (edgeMixed_rows_resolving_iff notion A D h)]

noncomputable def scaledAdjacencyEdgeMixedPdim (notion : EdgeMixedNotion)
    (A : List (List Bool)) : Nat := by
  classical
  exact if (adjacencyGraph A).Connected then
    (((A.length - 1).factorial : Rat) *
      pdimClosedForm (Fin A.length) (edgeMixedSystem notion A).Resolving).num.toNat
  else 0

noncomputable abbrev scaledAdjacencyEdgePdim := scaledAdjacencyEdgeMixedPdim .edge
noncomputable abbrev scaledAdjacencyMixedPdim := scaledAdjacencyEdgeMixedPdim .mixed

def edgeMixedWitnessContribution (notion : EdgeMixedNotion)
    (A : List (List Bool)) (word : List Bool) : Nat :=
  distanceWitnessContribution verifyDistanceWord
    (fun A D => rectangularTableCount A.length (edgeMixedRows notion A D)) A word

def edgeMixedWitnessCount (notion : EdgeMixedNotion) (A : List (List Bool)) : Nat :=
  distanceWitnessCount verifyDistanceWord
    (fun A D => rectangularTableCount A.length (edgeMixedRows notion A D)) A

theorem edgeMixedTableCount_graphDistanceTable (notion : EdgeMixedNotion)
    (A : List (List Bool)) (hconn : (adjacencyGraph A).Connected) :
    rectangularTableCount A.length (edgeMixedRows notion A (graphDistanceTable A)) =
      scaledAdjacencyEdgeMixedPdim notion A := by
  rw [scaledAdjacencyEdgeMixedPdim, ite_eq_left hconn,
    ← edgeMixedTableCount_eq notion A (graphDistanceTable A) (verify_graphDistanceTable hconn)]
  simp

/-- Any verified distance table computes the exact graph function. -/
theorem edgeMixedTableCount_eq_scaled (notion : EdgeMixedNotion)
    (A : List (List Bool)) (D : List (List Nat)) (h : verifyDistances A D = true) :
    rectangularTableCount A.length (edgeMixedRows notion A D) =
      scaledAdjacencyEdgeMixedPdim notion A := by
  rw [scaledAdjacencyEdgeMixedPdim, ite_eq_left (connected_of_verifyDistances h),
    ← edgeMixedTableCount_eq notion A D h]
  simp

theorem factorial_mul_edgeMixed_pdimClosedForm_adjacency (notion : EdgeMixedNotion)
    (A : List (List Bool)) (hconn : (adjacencyGraph A).Connected) :
    ((A.length - 1).factorial : Rat) *
      pdimClosedForm (Fin A.length) (edgeMixedSystem notion A).Resolving =
        (scaledAdjacencyEdgeMixedPdim notion A : Rat) := by
  rw [← edgeMixedTableCount_eq notion A (graphDistanceTable A) (verify_graphDistanceTable hconn),
    edgeMixedTableCount_graphDistanceTable notion A hconn]

theorem edgeMixedWitnessCount_eq (notion : EdgeMixedNotion) (A : List (List Bool)) :
    edgeMixedWitnessCount notion A = scaledAdjacencyEdgeMixedPdim notion A :=
  finiteDistanceWitnessCount_eq _ A _ (edgeMixedTableCount_graphDistanceTable notion A)
    (by intro h; simp [scaledAdjacencyEdgeMixedPdim, h])

@[fun_prop]
theorem polyTime_edgeObservationRows :
    ComputableInPolyTime
      (fun p : List (List Bool) × List (List Nat) => edgeObservationRows p.1 p.2)
      (encPair adjacencyEncoding tableEncoding) tableEncoding := by
  unfold edgeObservationRows tableEncoding adjacencyEncoding
  fun_prop

@[fun_prop]
theorem polyTime_vertexObservationRows :
    ComputableInPolyTime
      (fun p : List (List Bool) × List (List Nat) => vertexObservationRows p.1 p.2)
      (encPair adjacencyEncoding tableEncoding) tableEncoding := by
  unfold vertexObservationRows tableEncoding adjacencyEncoding
  fun_prop

@[fun_prop]
theorem polyTime_edgeMixedRows (notion : EdgeMixedNotion) :
    ComputableInPolyTime
      (fun p : List (List Bool) × List (List Nat) => edgeMixedRows notion p.1 p.2)
      (encPair adjacencyEncoding tableEncoding) tableEncoding := by
  cases notion with
  | edge => exact polyTime_edgeObservationRows
  | mixed =>
    unfold edgeMixedRows mixedObservationRows
    fun_prop

theorem rectangularDistanceWitnessContribution_mem_SharpP
    {verify : List (List Bool) → List Bool → Bool}
    {rows : List (List Bool) → List (List Nat) → List (List Nat)}
    (hverify : ComputableInPolyTime (fun p : List (List Bool) × List Bool => verify p.1 p.2)
      adjacencyWordEncoding encBool)
    (hrows : ComputableInPolyTime (fun p : List (List Bool) × List (List Nat) => rows p.1 p.2)
      (encPair adjacencyEncoding tableEncoding) tableEncoding) :
    (fun p : List (List Bool) × List Bool => distanceWitnessContribution verify
      (fun A D => rectangularTableCount A.length (rows A D)) p.1 p.2) ∈ SharpP adjacencyWordEncoding :=
  distanceWitnessContribution_mem_SharpP (prepare := fun A D => (A.length, rows A D))
    hverify rectangularTableCount_mem_SharpP
    ((polyTime_adjacencyOrder (ComputableInPolyTime.fst _ _)).prod hrows)

theorem edgeMixedWitnessContribution_mem_SharpP (notion : EdgeMixedNotion) :
    (fun p : List (List Bool) × List Bool => edgeMixedWitnessContribution notion p.1 p.2) ∈
      SharpP adjacencyWordEncoding :=
  rectangularDistanceWitnessContribution_mem_SharpP polyTime_verifyDistanceWord
    (polyTime_edgeMixedRows notion)

theorem scaledAdjacencyEdgeMixedPdim_mem_SharpP (notion : EdgeMixedNotion) :
    scaledAdjacencyEdgeMixedPdim notion ∈ SharpP adjacencyEncoding := by
  rw [← funext (edgeMixedWitnessCount_eq notion)]
  exact distanceWitnessCount_mem_SharpP (edgeMixedWitnessContribution_mem_SharpP notion)

theorem scaledAdjacencyEdgePdim_mem_SharpP : scaledAdjacencyEdgePdim ∈ SharpP adjacencyEncoding :=
  scaledAdjacencyEdgeMixedPdim_mem_SharpP .edge

theorem scaledAdjacencyMixedPdim_mem_SharpP : scaledAdjacencyMixedPdim ∈ SharpP adjacencyEncoding :=
  scaledAdjacencyEdgeMixedPdim_mem_SharpP .mixed

end ProbMetricDimProof.Counting
