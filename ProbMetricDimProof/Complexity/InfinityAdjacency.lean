import ProbMetricDimProof.Graph.InfinityDistanceCertificate
import ProbMetricDimProof.Complexity.GraphMembership

set_option backward.isDefEq.respectTransparency false

/-! Canonical distance certificates for adjacency inputs, including disconnected graphs. -/

namespace ProbMetricDimProof.Counting

open Turing.MultiTapeTM
attribute [local instance] Classical.propDecidable

def infinityEntryCheck (p : ((Nat × Nat) × Nat) × Nat) : Bool :=
  decide (p.2 ≤ p.1.1.1) && ((p.2 == 0) == (p.1.1.2 == p.1.2))

def infinityNeighborCheck (p : ((Nat × Nat) × Nat) × Bool) : Bool :=
  !p.2 || (((p.1.1.2 == p.1.1.1) == (p.1.2 == p.1.1.1)) &&
    decide (p.1.1.2 ≤ p.1.2 + 1))

def verifyInfinityDistances (A : List (List Bool)) (D : List (List Nat)) : Bool :=
  (List.range A.length).all fun u => (List.range A.length).all fun v =>
    infinityEntryCheck (((A.length, u), v), entry D u v) &&
      (((u == v) || (entry D u v == A.length) ||
        (List.range A.length).any fun w =>
          adjacent A u w && decide (entry D w v + 1 = entry D u v)) &&
      (List.range A.length).all fun w =>
        infinityNeighborCheck (((A.length, entry D u v), entry D w v), adjacent A u w))

theorem verifyInfinityDistances_iff (A : List (List Bool)) (D : List (List Nat)) :
    verifyInfinityDistances A D = true ↔
      Graph.InfinityDistanceCertificate (adjacencyGraph A) (fun u v => entry D u v) := by
  simp only [verifyInfinityDistances, infinityEntryCheck, infinityNeighborCheck, Bool.and_eq_true,
    decide_eq_true_eq, all_range_iff_fin, any_range_iff_fin, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, beq_eq_beq_iff, Bool.eq_false_iff, Fin.val_inj, ← imp_iff_not_or, and_assoc]
  constructor
  · intro h
    constructor
    · intro u v
      simpa using (h u v).1
    · exact fun u v => (h u v).2.1
    · intro u v hfinite hne
      rw [Fintype.card_fin] at hfinite
      exact (h u v).2.2.1.resolve_left (not_or.mpr ⟨hne, hfinite.ne⟩)
    · intro u w v hadj
      simpa using ((h u v).2.2.2 w hadj).1
    · exact fun u w v hadj => ((h u v).2.2.2 w hadj).2
  · intro C u v
    have hbound : entry D u v ≤ A.length := by simpa using C.bound u v
    refine ⟨hbound, C.zero u v, ?_, fun w hadj => ⟨?_, C.edge_lipschitz u w v hadj⟩⟩
    · apply or_iff_not_imp_left.mpr
      rintro h
      obtain ⟨hne, hfinite⟩ := not_or.mp h
      exact C.predecessor u v (by simpa using lt_of_le_of_ne hbound hfinite) hne
    · simpa using C.infinite_neighbors u w v hadj

noncomputable def infinityGraphDistance (A : List (List Bool)) (u v : Nat) : Nat :=
  if hu : u < A.length then if hv : v < A.length then
    Graph.infinityDist (adjacencyGraph A) ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0

noncomputable def infinityGraphDistanceTable (A : List (List Bool)) : List (List Nat) :=
  (List.range A.length).map fun u => (List.range A.length).map fun v => infinityGraphDistance A u v

theorem entry_infinityGraphDistanceTable_nat (A : List (List Bool)) (u v : Nat) :
    entry (infinityGraphDistanceTable A) u v = infinityGraphDistance A u v := by
  by_cases hu : u < A.length <;> by_cases hv : v < A.length <;>
    simp [entry, infinityGraphDistanceTable, infinityGraphDistance, List.getD, hu, hv]

theorem entry_infinityGraphDistanceTable (A : List (List Bool)) (u v : Fin A.length) :
    entry (infinityGraphDistanceTable A) u v = Graph.infinityDist (adjacencyGraph A) u v := by
  simp [entry, infinityGraphDistanceTable, infinityGraphDistance, List.getD, u.isLt, v.isLt]

theorem verify_infinityGraphDistanceTable (A : List (List Bool)) :
    verifyInfinityDistances A (infinityGraphDistanceTable A) = true := by
  rw [verifyInfinityDistances_iff]
  simpa only [entry_infinityGraphDistanceTable] using Graph.infinityDistanceCertificate (adjacencyGraph A)

theorem infinityDist_eq_of_verify {A : List (List Bool)} {D : List (List Nat)}
    (h : verifyInfinityDistances A D = true) (u v : Fin A.length) :
    entry D u v = Graph.infinityDist (adjacencyGraph A) u v :=
  ((verifyInfinityDistances_iff A D).mp h).dist_eq u v

def verifyInfinityDistanceWord (A : List (List Bool)) (word : List Bool) : Bool :=
  (word == encodeDistanceTable A.length (decodeDistanceTable A.length word)) &&
    verifyInfinityDistances A (decodeDistanceTable A.length word)

theorem verifyInfinityDistanceWord_unique {A : List (List Bool)} {word word' : List Bool}
    (h : verifyInfinityDistanceWord A word = true)
    (h' : verifyInfinityDistanceWord A word' = true) : word = word' := by
  simp only [verifyInfinityDistanceWord, Bool.and_eq_true, beq_iff_eq] at h h'
  have hd := decodeDistanceTable_eq_of_entries (n := A.length) (word := word) (word' := word')
    fun u hu v hv => (infinityDist_eq_of_verify h.2 ⟨u, hu⟩ ⟨v, hv⟩).trans
      (infinityDist_eq_of_verify h'.2 ⟨u, hu⟩ ⟨v, hv⟩).symm
  rw [h.1, h'.1, hd]

theorem decode_encode_infinityGraphDistanceTable (A : List (List Bool)) :
    decodeDistanceTable A.length (encodeDistanceTable A.length (infinityGraphDistanceTable A)) =
      infinityGraphDistanceTable A := by
  have hh := decode_encodeDistanceTable A.length (infinityGraphDistanceTable A) (by
    intro u hu v hv
    rw [entry_infinityGraphDistanceTable_nat]
    simp only [infinityGraphDistance, dite_eq_left hu, dite_eq_left hv]
    simpa only [Fintype.card_fin] using Graph.infinityDist_le (adjacencyGraph A) ⟨u, hu⟩ ⟨v, hv⟩)
  change _ = (List.range A.length).map
    (fun u => (List.range A.length).map fun v => infinityGraphDistance A u v)
  simpa only [entry_infinityGraphDistanceTable_nat] using hh

theorem verify_encoded_infinityGraphDistanceTable (A : List (List Bool)) :
    verifyInfinityDistanceWord A (encodeDistanceTable A.length (infinityGraphDistanceTable A)) = true := by
  simp [verifyInfinityDistanceWord, decode_encode_infinityGraphDistanceTable,
    verify_infinityGraphDistanceTable]

@[fun_prop] theorem polyTime_infinityEntryCheck :
    ComputableInPolyTime infinityEntryCheck
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encBool := by
  unfold infinityEntryCheck
  fun_prop

@[fun_prop] theorem polyTime_infinityNeighborCheck :
    ComputableInPolyTime infinityNeighborCheck
      (encPair (encPair (encPair encUnary encUnary) encUnary) encBool) encBool := by
  unfold infinityNeighborCheck
  fun_prop

@[fun_prop] theorem polyTime_verifyInfinityDistances :
    ComputableInPolyTime (fun p : List (List Bool) × List (List Nat) => verifyInfinityDistances p.1 p.2)
      (encPair adjacencyEncoding tableEncoding) encBool := by
  unfold verifyInfinityDistances
  fun_prop (config := { maxSteps := 2048 })

@[fun_prop] theorem polyTime_verifyInfinityDistanceWord :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => verifyInfinityDistanceWord p.1 p.2)
      adjacencyWordEncoding encBool := by
  unfold verifyInfinityDistanceWord adjacencyWordEncoding adjacencyEncoding
  fun_prop

end ProbMetricDimProof.Counting
