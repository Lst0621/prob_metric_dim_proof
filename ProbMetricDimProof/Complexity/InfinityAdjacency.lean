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

private theorem bool_eq_check (a b c d : Nat) :
    (a == b) = (c == d) ↔ (a = b ↔ c = d) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]

theorem verifyInfinityDistances_iff (A : List (List Bool)) (D : List (List Nat)) :
    verifyInfinityDistances A D = true ↔
      Graph.InfinityDistanceCertificate (adjacencyGraph A) (fun u v => entry D u v) := by
  simp only [verifyInfinityDistances, infinityEntryCheck, infinityNeighborCheck,
    Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true,
    Bool.not_eq_true', beq_iff_eq, bool_eq_check, Bool.eq_false_iff, and_assoc]
  constructor
  · intro h
    constructor
    · intro u v; simpa using (h u u.isLt v v.isLt).1
    · intro u v
      simpa only [Fin.ext_iff] using (h u u.isLt v v.isLt).2.1
    · intro u v hfinite huv
      rcases (h u u.isLt v v.isLt).2.2.1 with (heq | hinf) | ⟨w, hw, ha, hd⟩
      · exact (huv (Fin.ext heq)).elim
      · simp only [Fintype.card_fin] at hfinite
        omega
      · exact ⟨⟨w, hw⟩, ha, hd⟩
    · intro u w v huw
      have hh := (h u u.isLt v v.isLt).2.2.2 w w.isLt
      simpa only [Fintype.card_fin] using (hh.resolve_left (fun hn => hn huw)).1
    · intro u w v huw
      have hh := (h u u.isLt v v.isLt).2.2.2 w w.isLt
      exact (hh.resolve_left (fun hn => hn huw)).2
  · intro C u hu v hv
    let u' : Fin A.length := ⟨u, hu⟩
    let v' : Fin A.length := ⟨v, hv⟩
    refine ⟨by simpa using C.bound u' v', ?_, ?_, ?_⟩
    · simpa only [u', v', Fin.ext_iff] using C.zero u' v'
    · by_cases heq : u = v
      · exact Or.inl (Or.inl heq)
      · by_cases hinf : entry D u v = A.length
        · exact Or.inl (Or.inr hinf)
        · have hfinite : entry D u v < Fintype.card (Fin A.length) := by
            have := C.bound u' v'
            simp only [Fintype.card_fin] at *
            change entry D u v ≤ A.length at this
            omega
          obtain ⟨w, ha, hd⟩ := C.predecessor u' v' hfinite (fun h => heq (congrArg Fin.val h))
          exact Or.inr ⟨w.val, w.isLt, ha, hd⟩
    · intro w hw
      by_cases ha : adjacent A u w = true
      · exact Or.inr ⟨by simpa only [Fintype.card_fin] using C.infinite_neighbors u' ⟨w, hw⟩ v' ha,
          C.edge_lipschitz u' ⟨w, hw⟩ v' ha⟩
      · exact Or.inl ha

noncomputable def infinityGraphDistance (A : List (List Bool)) (u v : Nat) : Nat :=
  if hu : u < A.length then if hv : v < A.length then
    Graph.infinityDist (adjacencyGraph A) ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0

noncomputable def infinityGraphDistanceTable (A : List (List Bool)) : List (List Nat) :=
  (List.range A.length).map fun u => (List.range A.length).map fun v => infinityGraphDistance A u v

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
  have hd : decodeDistanceTable A.length word = decodeDistanceTable A.length word' := by
    unfold decodeDistanceTable
    apply List.map_congr_left
    intro u hu
    apply List.map_congr_left
    intro v hv
    have hu' := List.mem_range.mp hu
    have hv' := List.mem_range.mp hv
    have heq := (infinityDist_eq_of_verify h.2 ⟨u, hu'⟩ ⟨v, hv'⟩).trans
      (infinityDist_eq_of_verify h'.2 ⟨u, hu'⟩ ⟨v, hv'⟩).symm
    simpa only [entry_decodeDistanceTable _ _ hu' hv'] using heq
  rw [h.1, h'.1, hd]

theorem decode_encode_infinityGraphDistanceTable (A : List (List Bool)) :
    decodeDistanceTable A.length (encodeDistanceTable A.length (infinityGraphDistanceTable A)) =
      infinityGraphDistanceTable A := by
  by_cases hn : A.length = 0
  · simp [decodeDistanceTable, infinityGraphDistanceTable, hn]
  have hn' : 0 < A.length := by omega
  unfold decodeDistanceTable infinityGraphDistanceTable
  apply List.map_congr_left
  intro u hu
  apply List.map_congr_left
  intro v hv
  have hu' := List.mem_range.mp hu
  have hv' := List.mem_range.mp hv
  have hdiv : (A.length * u + v) / A.length = u := by
    rw [Nat.mul_add_div hn', Nat.div_eq_of_lt hv', Nat.add_zero]
  have hmod : (A.length * u + v) % A.length = v := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv']
  have hflat : A.length * u + v < A.length * A.length := by
    have := Nat.mul_le_mul_left A.length (Nat.succ_le_of_lt hu')
    nlinarith
  have hvalue : entry (infinityGraphDistanceTable A)
      ((A.length * u + v) / A.length) ((A.length * u + v) % A.length) ≤ A.length := by
    rw [hdiv, hmod]
    change entry (infinityGraphDistanceTable A) (⟨u, hu'⟩ : Fin A.length)
      (⟨v, hv'⟩ : Fin A.length) ≤ A.length
    calc
      _ = Graph.infinityDist (adjacencyGraph A) ⟨u, hu'⟩ ⟨v, hv'⟩ :=
        entry_infinityGraphDistanceTable A ⟨u, hu'⟩ ⟨v, hv'⟩
      _ ≤ A.length := by simpa only [Fintype.card_fin] using
        Graph.infinityDist_le (adjacencyGraph A) ⟨u, hu'⟩ ⟨v, hv'⟩
  have hfit : A.length * (A.length * u + v + 1) ≤ A.length * A.length * A.length := by
    have := Nat.mul_le_mul_left A.length (Nat.succ_le_of_lt hflat)
    simpa only [Nat.mul_assoc] using this
  change readDistance A.length (encodeDistanceTable A.length (infinityGraphDistanceTable A))
    (A.length * u + v) = infinityGraphDistance A u v
  have hh : readDistance A.length (encodeDistanceTable A.length (infinityGraphDistanceTable A))
      (A.length * u + v) = entry (infinityGraphDistanceTable A)
        ((A.length * u + v) / A.length) ((A.length * u + v) % A.length) :=
    Cslib.Complexity.countP_unaryBlocks hvalue hfit
  change readDistance A.length (encodeDistanceTable A.length (infinityGraphDistanceTable A))
    (A.length * u + v) = _ at hh
  rw [hh, hdiv, hmod]
  simpa [infinityGraphDistance, hu', hv'] using entry_infinityGraphDistanceTable A ⟨u, hu'⟩ ⟨v, hv'⟩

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

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem polyTime_verifyInfinityDistances :
    ComputableInPolyTime (fun p : List (List Bool) × List (List Nat) => verifyInfinityDistances p.1 p.2)
      (encPair adjacencyEncoding tableEncoding) encBool := by
  unfold verifyInfinityDistances
  apply ComputableInPolyTime.allWithInput (encA := encUnary) (by fun_prop)
  apply ComputableInPolyTime.allWithInput (encA := encUnary) (by fun_prop)
  apply ComputableInPolyTime.bool_and'
  · apply polyTime_infinityEntryCheck.comp
      (g := fun p : ((List (List Bool) × List (List Nat)) × Nat) × Nat =>
        (((p.1.1.1.length, p.1.2), p.2), entry p.1.1.2 p.1.2 p.2))
    fun_prop
  · apply ComputableInPolyTime.bool_and'
    · fun_prop (config := { maxSteps := 2048 })
    · apply ComputableInPolyTime.allWithInput (encA := encUnary) (by fun_prop)
      apply polyTime_infinityNeighborCheck.comp
        (g := fun p : (((List (List Bool) × List (List Nat)) × Nat) × Nat) × Nat =>
          (((p.1.1.1.1.length, entry p.1.1.1.2 p.1.1.2 p.1.2),
            entry p.1.1.1.2 p.2 p.1.2), adjacent p.1.1.1.1 p.1.1.2 p.2))
      let encN := encPair (encPair (encPair (encPair adjacencyEncoding tableEncoding)
        encUnary) encUnary) encUnary
      have hz : ComputableInPolyTime
          (id : ((((List (List Bool) × List (List Nat)) × Nat) × Nat) × Nat) → _)
          encN encN := by fun_prop
      have hgraph := hz.fst'.fst'.fst'.fst'
      have htable := hz.fst'.fst'.fst'.snd'
      have hu := hz.fst'.fst'.snd'
      have hv := hz.fst'.snd'
      have hwidx := hz.snd'
      have hn := (ComputableInPolyTime.length_list (encList encBool)).comp
        (g := fun p : (((List (List Bool) × List (List Nat)) × Nat) × Nat) × Nat => p.1.1.1.1)
        hgraph
      have hd := polyTime_tableEntry
        (D := fun p : (((List (List Bool) × List (List Nat)) × Nat) × Nat) × Nat => p.1.1.1.2)
        (u := fun p => p.1.1.2) (v := fun p => p.1.2) htable hu hv
      have hw := polyTime_tableEntry
        (D := fun p : (((List (List Bool) × List (List Nat)) × Nat) × Nat) × Nat => p.1.1.1.2)
        (u := fun p => p.2) (v := fun p => p.1.2) htable hwidx hv
      have ha := polyTime_adjacent
        (A := fun p : (((List (List Bool) × List (List Nat)) × Nat) × Nat) × Nat => p.1.1.1.1)
        (u := fun p => p.1.1.2) (v := fun p => p.2) hgraph hu hwidx
      exact ((hn.prod hd).prod hw).prod ha

@[fun_prop] theorem polyTime_verifyInfinityDistanceWord :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => verifyInfinityDistanceWord p.1 p.2)
      adjacencyWordEncoding encBool := by
  unfold verifyInfinityDistanceWord adjacencyWordEncoding adjacencyEncoding
  fun_prop

end ProbMetricDimProof.Counting
