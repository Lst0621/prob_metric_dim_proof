import ProbMetricDimProof.Complexity.InfinityAdjacency
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

/-! Compute the extended distance table by breadth-first search on the adjacency table. -/

namespace ProbMetricDimProof.Counting

open Turing.MultiTapeTM

set_option backward.isDefEq.respectTransparency false

private def breadthStep (A : List (List Bool)) (seen : List Bool) : List Bool :=
  (List.range A.length).map fun u =>
    seen.getD u false || (List.range A.length).any (fun w => adjacent A u w && seen.getD w false)

private def breadthReached (A : List (List Bool)) (v k : ℕ) : List Bool :=
  (breadthStep A)^[k] ((List.range A.length).map (· == v))

private theorem breadthReached_iff (A : List (List Bool)) (u v : Fin A.length) (k : ℕ)
    (hk : k < A.length) :
    (breadthReached A v k).getD u false = true ↔
      Graph.infinityDist (adjacencyGraph A) u v ≤ k := by
  let C := Graph.infinityDistanceCertificate (adjacencyGraph A)
  induction k generalizing u with
  | zero =>
    rw [breadthReached, Function.iterate_zero_apply, List.getD_map_range _ _ u.isLt]
    simp only [beq_iff_eq, Fin.val_inj, Nat.le_zero]
    exact (C.zero u v).symm
  | succ k ih =>
    have hk' : k < A.length := by omega
    rw [breadthReached, Function.iterate_succ_apply', breadthStep, List.getD_map_range _ _ u.isLt]
    change ((breadthReached A v k).getD u false ||
      (List.range A.length).any (fun w => adjacent A u w && (breadthReached A v k).getD w false)) =
        true ↔ _
    simp only [Bool.or_eq_true, any_range_iff_fin, Bool.and_eq_true, ih _ hk']
    constructor
    · rintro (h | ⟨w, haw, hw⟩)
      · omega
      · have hd := C.edge_lipschitz u w v haw
        omega
    · intro h
      by_cases hu : Graph.infinityDist (adjacencyGraph A) u v ≤ k
      · exact Or.inl hu
      · have hfinite : Graph.infinityDist (adjacencyGraph A) u v < Fintype.card (Fin A.length) := by
          rw [Fintype.card_fin]
          omega
        have hne : u ≠ v := fun he => hu (Nat.le_of_eq ((C.zero u v).mpr he) |>.trans (Nat.zero_le _))
        obtain ⟨w, haw, hw⟩ := C.predecessor u v hfinite hne
        exact Or.inr ⟨w, haw, by omega⟩

private def breadthDistance (A : List (List Bool)) (u v : ℕ) : ℕ :=
  ((List.range A.length).filter fun k => !(breadthReached A v k).getD u false).length

def breadthDistanceTable (A : List (List Bool)) : List (List ℕ) :=
  (List.range A.length).map fun u => (List.range A.length).map fun v => breadthDistance A u v

private theorem breadthDistance_eq (A : List (List Bool)) (u v : Fin A.length) :
    breadthDistance A u v = Graph.infinityDist (adjacencyGraph A) u v := by
  let d := Graph.infinityDist (adjacencyGraph A) u v
  have hle : d ≤ A.length := by simpa using Graph.infinityDist_le (adjacencyGraph A) u v
  let used := (List.range A.length).filter fun k => !(breadthReached A v k).getD u false
  have hset : used.toFinset = Finset.range d := by
    ext k
    simp only [used, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.not_eq_true',
      Finset.mem_range]
    by_cases h : k < A.length
    · rw [← Bool.not_eq_true, breadthReached_iff A u v k h]
      omega
    · omega
  have hnd : used.Nodup := List.nodup_range.filter _
  calc
    breadthDistance A u v = used.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ = d := by rw [hset, Finset.card_range]

theorem breadthDistanceTable_eq (A : List (List Bool)) :
    breadthDistanceTable A = infinityGraphDistanceTable A := by
  unfold breadthDistanceTable infinityGraphDistanceTable
  apply List.map_congr_left
  intro u hu
  apply List.map_congr_left
  intro v hv
  have hu' := List.mem_range.mp hu
  have hv' := List.mem_range.mp hv
  simp only [infinityGraphDistance, dite_eq_left hu', dite_eq_left hv']
  exact breadthDistance_eq A ⟨u, hu'⟩ ⟨v, hv'⟩

@[fun_prop] private theorem polyTime_breadthStep :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => breadthStep p.1 p.2)
      (encProd adjacencyEncoding encBits) encBits := by
  unfold breadthStep adjacencyEncoding
  fun_prop

@[fun_prop] private theorem polyTime_breadthReached :
    ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ => breadthReached p.1.1 p.1.2 p.2)
      (encProd (encProd adjacencyEncoding encUnary) encUnary) encBits := by
  let enc := encProd (encProd adjacencyEncoding encUnary) encUnary
  have hA : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ => p.1.1) enc adjacencyEncoding :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hlen : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ => p.1.1.length) enc encUnary := by
    unfold enc adjacencyEncoding at *
    fun_prop
  have hinit : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ =>
      (List.range p.1.1.length).map (· == p.1.2)) enc encBits := by
    unfold enc adjacencyEncoding at *
    fun_prop
  refine ComputableInPolyTime.iterateWith_of_bounded_growth (growth := fun p => p.1.1.length)
    hA (ComputableInPolyTime.snd _ _) hinit polyTime_breadthStep ?_ ?_
  · simpa [encUnary, enc] using hlen.polyBounded_length
  · intro p seen
    simp [breadthStep, encBits_apply]

@[fun_prop] private theorem polyTime_breadthDistance :
    ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ => breadthDistance p.1.1 p.1.2 p.2)
      (encProd (encProd adjacencyEncoding encUnary) encUnary) encUnary := by
  let enc := encProd (encProd adjacencyEncoding encUnary) encUnary
  have hlist : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ =>
      List.range p.1.1.length) enc (encList encUnary) := by
    unfold enc adjacencyEncoding
    fun_prop
  have htest : ComputableInPolyTime (fun p : ((List (List Bool) × ℕ) × ℕ) × ℕ =>
      !(breadthReached p.1.1.1 p.1.2 p.2).getD p.1.1.2 false) (encProd enc encUnary) encBool := by
    have hargs : ComputableInPolyTime (fun p : ((List (List Bool) × ℕ) × ℕ) × ℕ =>
      ((p.1.1.1, p.1.2), p.2)) (encProd enc encUnary) enc := by unfold enc; fun_prop
    have hr := polyTime_breadthReached.comp hargs
    fun_prop
  exact (ComputableInPolyTime.length_list encUnary).comp (ComputableInPolyTime.filterWithInput hlist htest)

@[fun_prop] theorem polyTime_breadthDistanceTable :
    ComputableInPolyTime breadthDistanceTable adjacencyEncoding tableEncoding := by
  unfold breadthDistanceTable adjacencyEncoding tableEncoding
  fun_prop

end ProbMetricDimProof.Counting
