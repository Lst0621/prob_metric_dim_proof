import ProbMetricDimProof.Complexity.InfinityAdjacency
import ProbMetricDimProof.Complexity.EdgeMixedMembership

set_option backward.isDefEq.respectTransparency false

/-! Shared #P membership for genuine infinity-aware vertex, edge, and mixed pdim. -/

namespace ProbMetricDimProof.Counting

open Turing.MultiTapeTM Cslib.Complexity
attribute [local instance] Classical.propDecidable

inductive PdimNotion where
  | vertex
  | edge
  | mixed
  deriving DecidableEq

def InfinityObject (notion : PdimNotion) (A : List (List Bool)) : Type :=
  match notion with
  | .vertex => Fin A.length
  | .edge => (adjacencyGraph A).edgeSet
  | .mixed => Graph.MixedObject (adjacencyGraph A)

noncomputable def infinitySystem (notion : PdimNotion) (A : List (List Bool)) :
    ResolverSystem (Fin A.length) (InfinityObject notion A) :=
  match notion with
  | .vertex => Graph.infinityVertexSystem (adjacencyGraph A)
  | .edge => Graph.infinityEdgeSystem (adjacencyGraph A)
  | .mixed => Graph.infinityMixedSystem (adjacencyGraph A)

noncomputable def extendedSystem (notion : PdimNotion) (A : List (List Bool)) :
    ExtendedResolverSystem (Fin A.length) (InfinityObject notion A) :=
  match notion with
  | .vertex => Graph.extendedVertexSystem (adjacencyGraph A)
  | .edge => Graph.extendedEdgeSystem (adjacencyGraph A)
  | .mixed => Graph.extendedMixedSystem (adjacencyGraph A)

noncomputable abbrev extendedObservation (notion : PdimNotion) (A : List (List Bool)) :
    Fin A.length → InfinityObject notion A → ℕ∞ := (extendedSystem notion A).dist

theorem infinitySystem_resolving_univ (notion : PdimNotion) (A : List (List Bool)) :
    (infinitySystem notion A).Resolving Finset.univ := by
  cases notion with
  | vertex => exact Graph.full_infinity_vertex_resolving _
  | edge => exact Graph.full_infinity_edge_resolving _
  | mixed => exact Graph.full_infinity_mixed_resolving _

theorem infinityObservation_le (notion : PdimNotion) (A : List (List Bool))
    (s : Fin A.length) (x : InfinityObject notion A) :
    (infinitySystem notion A).dist s x ≤ A.length := by
  cases notion with
  | vertex =>
    change Graph.infinityDist (adjacencyGraph A) s x ≤ A.length
    simpa only [Fintype.card_fin] using Graph.infinityDist_le (adjacencyGraph A) s x
  | edge =>
    change Graph.infinityEdgeDist (adjacencyGraph A) s x ≤ A.length
    simpa only [Fintype.card_fin] using Graph.infinityEdgeDist_le (adjacencyGraph A) s x
  | mixed => cases x with
    | vertex v =>
      change Graph.infinityDist (adjacencyGraph A) s v ≤ A.length
      simpa only [Fintype.card_fin] using Graph.infinityDist_le (adjacencyGraph A) s v
    | edge e =>
      change Graph.infinityEdgeDist (adjacencyGraph A) s e ≤ A.length
      simpa only [Fintype.card_fin] using Graph.infinityEdgeDist_le (adjacencyGraph A) s e

theorem decode_infinityObservation (notion : PdimNotion) (A : List (List Bool))
    (s : Fin A.length) (x : InfinityObject notion A) :
    Graph.decodeInfinity A.length ((infinitySystem notion A).dist s x) =
      extendedObservation notion A s x := by
  cases notion with
  | vertex =>
    change Graph.decodeInfinity A.length (Graph.infinityDist (adjacencyGraph A) s x) =
      (adjacencyGraph A).edist s x
    simpa only [Fintype.card_fin] using Graph.decode_infinityDist (adjacencyGraph A) s x
  | edge =>
    change Graph.decodeInfinity A.length (Graph.infinityEdgeDist (adjacencyGraph A) s x) =
      Graph.extendedEdgeDist (adjacencyGraph A) s x
    simpa only [Fintype.card_fin] using Graph.decode_infinityEdgeDist (adjacencyGraph A) s x
  | mixed =>
    change Graph.decodeInfinity A.length ((Graph.infinityMixedSystem (adjacencyGraph A)).dist s x) =
      (Graph.extendedMixedSystem (adjacencyGraph A)).dist s x
    simpa only [Fintype.card_fin] using Graph.decode_infinityMixedDist (adjacencyGraph A) s x

theorem infinityResolving_iff_extendedSystem (notion : PdimNotion) (A : List (List Bool))
    (S : Finset (Fin A.length)) :
    (infinitySystem notion A).Resolving S ↔ (extendedSystem notion A).Resolving S :=
  Graph.resolving_iff_of_injective_observations _ _ _ (Graph.decodeInfinity_injective _)
    (fun s x => (decode_infinityObservation notion A s x).symm) S

/-- The sentinel encoding gives exactly the resolving notion with actual infinite distances. -/
theorem infinityResolving_iff_extended (notion : PdimNotion) (A : List (List Bool))
    (S : Finset (Fin A.length)) :
    (infinitySystem notion A).Resolving S ↔
      ∀ x y : InfinityObject notion A, x ≠ y →
        ∃ s ∈ S, extendedObservation notion A s x ≠ extendedObservation notion A s y :=
  infinityResolving_iff_extendedSystem notion A S

def infinityRows (notion : PdimNotion) (A : List (List Bool)) (D : List (List Nat)) :
    List (List Nat) :=
  match notion with
  | .vertex => vertexObservationRows A D
  | .edge => edgeObservationRows A D
  | .mixed => mixedObservationRows A D

noncomputable def adjacencyEdgeEquiv (A : List (List Bool)) :
    Fin (adjacencyEdges A).length ≃ (adjacencyGraph A).edgeSet :=
  Equiv.ofBijective (fun e => Graph.edgeOfAdj _ (adjacencyEdgeEnds_valid A e)) (by
    constructor
    · intro e f hef
      exact adjacencyEdgeEnds_unique A e f (congrArg Subtype.val hef)
    · intro e
      obtain ⟨u, v, huv, rfl⟩ := Graph.exists_edge_endpoints (adjacencyGraph A) e
      obtain ⟨i, hi⟩ := adjacencyEdgeEnds_complete A u v huv
      exact ⟨i, Subtype.ext hi.symm⟩)

noncomputable def infinityObjectEquiv (notion : PdimNotion) (A : List (List Bool))
    (D : List (List Nat)) : Fin (infinityRows notion A D).length ≃ InfinityObject notion A :=
  match notion with
  | .vertex => finCongr (length_vertexObservationRows A D)
  | .edge => (finCongr (length_edgeObservationRows A D)).trans (adjacencyEdgeEquiv A)
  | .mixed => (finCongr (length_mixedObservationRows A D)).trans
      (finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) (adjacencyEdgeEquiv A)).trans
        (Graph.mixedObjectSumEquiv (adjacencyGraph A))))

theorem infinityRow_observation (notion : PdimNotion) (A : List (List Bool)) (D : List (List Nat))
    (h : verifyInfinityDistances A D = true) (s : Fin A.length)
    (i : Fin (infinityRows notion A D).length) :
    (infinitySystem notion A).dist s (infinityObjectEquiv notion A D i) =
      (rectangularObservationSystem A.length (infinityRows notion A D)).dist s i := by
  cases notion with
  | vertex =>
    let v := finCongr (length_vertexObservationRows A D) i
    change Graph.infinityDist _ s v = entry (vertexObservationRows A D) v s
    rw [entry_vertexObservationRows, infinityDist_eq_of_verify h, Graph.infinityDist_comm]
  | edge =>
    let e := finCongr (length_edgeObservationRows A D) i
    change Graph.infinityEdgeDist _ s (Graph.edgeOfAdj _ (adjacencyEdgeEnds_valid A e)) =
      entry (edgeObservationRows A D) e s
    rw [Graph.infinityEdgeDist_edgeOfAdj, entry_edgeObservationRows,
      infinityDist_eq_of_verify h, infinityDist_eq_of_verify h,
      Graph.infinityDist_comm _ s, Graph.infinityDist_comm _ s]
  | mixed =>
    obtain ⟨k, rfl⟩ := (finCongr (length_mixedObservationRows A D)).symm.surjective i
    change _ = entry (mixedObservationRows A D) k s
    rw [entry_mixedObservationRows]
    refine Fin.addCases (fun v => ?_) (fun e => ?_) k
    · simp [infinityObjectEquiv, finCongr, infinitySystem, Graph.infinityMixedSystem,
        Graph.mixedObjectSumEquiv, ResolverSystem.mixedSystem, edgeMixedMatrix,
        infinityDist_eq_of_verify h, Graph.infinityDist_comm]
      rfl
    · simp [infinityObjectEquiv, finCongr, infinitySystem, Graph.infinityMixedSystem,
        Graph.mixedObjectSumEquiv, ResolverSystem.mixedSystem, edgeMixedMatrix,
        adjacencyEdgeEquiv,
        infinityDist_eq_of_verify h, Graph.infinityDist_comm]
      rfl

theorem infinityRows_resolving_iff (notion : PdimNotion) (A : List (List Bool))
    (D : List (List Nat)) (h : verifyInfinityDistances A D = true) (S : Finset (Fin A.length)) :
    (rectangularObservationSystem A.length (infinityRows notion A D)).Resolving S ↔
      (infinitySystem notion A).Resolving S := by
  have hh := ResolverSystem.resolving_equiv
    (rectangularObservationSystem A.length (infinityRows notion A D)) (infinitySystem notion A)
    (Equiv.refl _) (infinityObjectEquiv notion A D) (infinityRow_observation notion A D h) S
  simpa using hh

theorem infinityTableCount_eq (notion : PdimNotion) (A : List (List Bool))
    (D : List (List Nat)) (h : verifyInfinityDistances A D = true) :
    (rectangularTableCount A.length (infinityRows notion A D) : Rat) =
      ((A.length - 1).factorial : Rat) *
        pdimClosedForm (Fin A.length) (infinitySystem notion A).Resolving := by
  rw [← factorial_mul_pdimClosedForm_rectangular,
    pdimClosedForm_congr (infinityRows_resolving_iff notion A D h)]

/-- The genuine scaled expectation on all graphs, using infinity across components. -/
noncomputable def scaledInfinityAdjacencyPdim (notion : PdimNotion) (A : List (List Bool)) : Nat :=
  rectangularTableCount A.length (infinityRows notion A (infinityGraphDistanceTable A))

noncomputable abbrev scaledInfinityVertexPdim := scaledInfinityAdjacencyPdim .vertex
noncomputable abbrev scaledInfinityEdgePdim := scaledInfinityAdjacencyPdim .edge
noncomputable abbrev scaledInfinityMixedPdim := scaledInfinityAdjacencyPdim .mixed

theorem factorial_mul_infinity_pdimClosedForm_adjacency (notion : PdimNotion)
    (A : List (List Bool)) :
    ((A.length - 1).factorial : Rat) *
      pdimClosedForm (Fin A.length) (infinitySystem notion A).Resolving =
        (scaledInfinityAdjacencyPdim notion A : Rat) :=
  (infinityTableCount_eq notion A _ (verify_infinityGraphDistanceTable A)).symm

/-- Exact scaled expectation using the existing graph systems with genuine infinite distances. -/
theorem factorial_mul_extended_pdimClosedForm_adjacency (notion : PdimNotion)
    (A : List (List Bool)) :
    ((A.length - 1).factorial : Rat) *
      pdimClosedForm (Fin A.length) (extendedSystem notion A).Resolving =
        (scaledInfinityAdjacencyPdim notion A : Rat) := by
  rw [← pdimClosedForm_congr (infinityResolving_iff_extendedSystem notion A)]
  exact factorial_mul_infinity_pdimClosedForm_adjacency notion A

theorem infinityTableCount_eq_scaled (notion : PdimNotion) (A : List (List Bool))
    (D : List (List Nat)) (h : verifyInfinityDistances A D = true) :
    rectangularTableCount A.length (infinityRows notion A D) = scaledInfinityAdjacencyPdim notion A := by
  apply Nat.cast_injective (R := Rat)
  rw [infinityTableCount_eq notion A D h, factorial_mul_infinity_pdimClosedForm_adjacency]

def infinityWitnessContribution (notion : PdimNotion) (A : List (List Bool)) (word : List Bool) : Nat :=
  distanceWitnessContribution verifyInfinityDistanceWord
    (fun A D => rectangularTableCount A.length (infinityRows notion A D)) A word

def infinityWitnessCount (notion : PdimNotion) (A : List (List Bool)) : Nat :=
  distanceWitnessCount verifyInfinityDistanceWord
    (fun A D => rectangularTableCount A.length (infinityRows notion A D)) A

theorem infinityWitnessCount_eq (notion : PdimNotion) (A : List (List Bool)) :
    infinityWitnessCount notion A = scaledInfinityAdjacencyPdim notion A :=
  distanceWitnessCount_eq_of_unique _ A _ (verify_encoded_infinityGraphDistanceTable A)
    (decode_encode_infinityGraphDistanceTable A) verifyInfinityDistanceWord_unique

@[fun_prop] theorem polyTime_infinityRows (notion : PdimNotion) :
    ComputableInPolyTime
      (fun p : List (List Bool) × List (List Nat) => infinityRows notion p.1 p.2)
      (encPair adjacencyEncoding tableEncoding) tableEncoding := by
  cases notion with
  | vertex => exact polyTime_vertexObservationRows
  | edge => exact polyTime_edgeObservationRows
  | mixed => unfold infinityRows mixedObservationRows; fun_prop

theorem infinityWitnessContribution_mem_SharpP (notion : PdimNotion) :
    (fun p : List (List Bool) × List Bool => infinityWitnessContribution notion p.1 p.2) ∈
      SharpP adjacencyWordEncoding :=
  rectangularDistanceWitnessContribution_mem_SharpP polyTime_verifyInfinityDistanceWord
    (polyTime_infinityRows notion)

theorem scaledInfinityAdjacencyPdim_mem_SharpP (notion : PdimNotion) :
    scaledInfinityAdjacencyPdim notion ∈ SharpP adjacencyEncoding := by
  rw [← funext (infinityWitnessCount_eq notion)]
  exact distanceWitnessCount_mem_SharpP (infinityWitnessContribution_mem_SharpP notion)

end ProbMetricDimProof.Counting
