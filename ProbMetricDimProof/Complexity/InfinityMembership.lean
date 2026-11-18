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

noncomputable def extendedObservation (notion : PdimNotion) (A : List (List Bool)) :
    Fin A.length → InfinityObject notion A → ℕ∞ :=
  match notion with
  | .vertex => (adjacencyGraph A).edist
  | .edge => Graph.extendedEdgeDist (adjacencyGraph A)
  | .mixed => fun s x => match x with
      | .vertex v => (adjacencyGraph A).edist s v
      | .edge e => Graph.extendedEdgeDist (adjacencyGraph A) s e

noncomputable def extendedSystem (notion : PdimNotion) (A : List (List Bool)) :
    ExtendedResolverSystem (Fin A.length) (InfinityObject notion A) :=
  match notion with
  | .vertex => Graph.extendedVertexSystem (adjacencyGraph A)
  | .edge => Graph.extendedEdgeSystem (adjacencyGraph A)
  | .mixed => Graph.extendedMixedSystem (adjacencyGraph A)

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
  | mixed => cases x with
    | vertex v =>
      change Graph.decodeInfinity A.length (Graph.infinityDist (adjacencyGraph A) s v) =
        (adjacencyGraph A).edist s v
      simpa only [Fintype.card_fin] using Graph.decode_infinityDist (adjacencyGraph A) s v
    | edge e =>
      change Graph.decodeInfinity A.length (Graph.infinityEdgeDist (adjacencyGraph A) s e) =
        Graph.extendedEdgeDist (adjacencyGraph A) s e
      simpa only [Fintype.card_fin] using Graph.decode_infinityEdgeDist (adjacencyGraph A) s e

/-- The sentinel encoding gives exactly the resolving notion with actual infinite distances. -/
theorem infinityResolving_iff_extended (notion : PdimNotion) (A : List (List Bool))
    (S : Finset (Fin A.length)) :
    (infinitySystem notion A).Resolving S ↔
      ∀ x y : InfinityObject notion A, x ≠ y →
        ∃ s ∈ S, extendedObservation notion A s x ≠ extendedObservation notion A s y := by
  constructor
  · intro h x y hxy
    obtain ⟨s, hs, hd⟩ := h x y hxy
    refine ⟨s, hs, fun heq => hd ?_⟩
    apply (Graph.decodeInfinity_eq_iff (infinityObservation_le notion A s x)
      (infinityObservation_le notion A s y)).mp
    simpa only [decode_infinityObservation] using heq
  · intro h x y hxy
    obtain ⟨s, hs, hd⟩ := h x y hxy
    refine ⟨s, hs, fun heq => hd ?_⟩
    simpa only [decode_infinityObservation] using congrArg (Graph.decodeInfinity A.length) heq

theorem infinityResolving_iff_extendedSystem (notion : PdimNotion) (A : List (List Bool))
    (S : Finset (Fin A.length)) :
    (infinitySystem notion A).Resolving S ↔ (extendedSystem notion A).Resolving S := by
  have hd : ∀ s x, (extendedSystem notion A).dist s x = extendedObservation notion A s x := by
    intro s x
    cases notion with
    | vertex => rfl
    | edge => rfl
    | mixed => cases x <;> rfl
  simp only [ExtendedResolverSystem.Resolving, hd]
  exact infinityResolving_iff_extended notion A S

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
    let i' : Fin (A.length + (adjacencyEdges A).length) := finCongr (length_mixedObservationRows A D) i
    change _ = entry (mixedObservationRows A D) i' s
    rw [entry_mixedObservationRows]
    generalize hi : i' = k
    have hieq : i = (finCongr (length_mixedObservationRows A D)).symm k := by
      apply (finCongr (length_mixedObservationRows A D)).injective
      simpa only [Equiv.apply_symm_apply] using hi
    subst i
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
  if verifyInfinityDistanceWord A word then
    rectangularTableCount A.length (infinityRows notion A (decodeDistanceTable A.length word))
  else 0

def infinityWitnessCount (notion : PdimNotion) (A : List (List Bool)) : Nat :=
  ∑ w : Fin (A.length * A.length * A.length) → Bool,
    infinityWitnessContribution notion A (List.ofFn w)

theorem infinityWitnessCount_eq (notion : PdimNotion) (A : List (List Bool)) :
    infinityWitnessCount notion A = scaledInfinityAdjacencyPdim notion A := by
  let word := encodeDistanceTable A.length (infinityGraphDistanceTable A)
  let w := Cslib.BitString.ofList (A.length * A.length * A.length) word
  have hw : List.ofFn w = word := Cslib.BitString.ofFn_ofList (by simp [word])
  have hv : verifyInfinityDistanceWord A word = true := verify_encoded_infinityGraphDistanceTable A
  unfold infinityWitnessCount
  rw [Finset.sum_eq_single w]
  · rw [infinityWitnessContribution, hw, hv]
    simp only [word, decode_encode_infinityGraphDistanceTable]
    rfl
  · intro w' _ hne
    unfold infinityWitnessContribution
    by_cases hv' : verifyInfinityDistanceWord A (List.ofFn w') = true
    · have heq := verifyInfinityDistanceWord_unique hv' hv
      exact (hne (List.ofFn_injective (heq.trans hw.symm))).elim
    · simp [hv']
  · simp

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
      SharpP adjacencyWordEncoding := by
  unfold infinityWitnessContribution
  apply SharpP.ite_mem polyTime_verifyInfinityDistanceWord
  · exact SharpP.comp_mem (f := fun p => rectangularTableCount p.1 p.2)
      (g := fun p : List (List Bool) × List Bool =>
        (p.1.length, infinityRows notion p.1 (decodeDistanceTable p.1.length p.2)))
      rectangularTableCount_mem_SharpP (by
        have hrows := polyTime_infinityRows notion
        change ComputableInPolyTime _ adjacencyWordEncoding rectangularTableEncoding
        unfold adjacencyWordEncoding rectangularTableEncoding adjacencyEncoding
        fun_prop)
  · exact SharpP.zero_mem

theorem scaledInfinityAdjacencyPdim_mem_SharpP (notion : PdimNotion) :
    scaledInfinityAdjacencyPdim notion ∈ SharpP adjacencyEncoding := by
  have hcount : infinityWitnessCount notion ∈ SharpP adjacencyEncoding :=
    SharpP.sum_bits_mem (infinityWitnessContribution_mem_SharpP notion) (by
      unfold adjacencyEncoding
      fun_prop)
  have heq : infinityWitnessCount notion = scaledInfinityAdjacencyPdim notion :=
    funext (infinityWitnessCount_eq notion)
  rwa [← heq]

end ProbMetricDimProof.Counting
