import ProbMetricDimProof.Complexity.GraphMembership
import ProbMetricDimProof.Graph.DistanceMatrix

set_option backward.isDefEq.respectTransparency true

/-! Canonical, duplicate-free enumeration of the actual unordered graph edges. -/

namespace ProbMetricDimProof.Counting

open Turing.MultiTapeTM Cslib.Complexity

def adjacencyEdges (A : List (List Bool)) : List (Nat × Nat) :=
  ((List.range A.length).product (List.range A.length)).filter fun p =>
    decide (p.1 < p.2) && adjacent A p.1 p.2

@[simp]
theorem mem_adjacencyEdges (A : List (List Bool)) (u v : Nat) :
    (u, v) ∈ adjacencyEdges A ↔
      u < A.length ∧ v < A.length ∧ u < v ∧ adjacent A u v = true := by
  simp [adjacencyEdges, and_assoc]

theorem adjacencyEdges_nodup (A : List (List Bool)) : (adjacencyEdges A).Nodup :=
  (List.nodup_range.product List.nodup_range).filter _

def adjacencyEdgeEnds (A : List (List Bool)) (i : Fin (adjacencyEdges A).length) :
    Fin A.length × Fin A.length :=
  let p := (adjacencyEdges A).get i
  let h := (mem_adjacencyEdges A p.1 p.2).mp (List.get_mem _ _)
  (⟨p.1, h.1⟩, ⟨p.2, h.2.1⟩)

theorem adjacencyEdgeEnds_valid (A : List (List Bool)) (i : Fin (adjacencyEdges A).length) :
    (adjacencyGraph A).Adj (adjacencyEdgeEnds A i).1 (adjacencyEdgeEnds A i).2 := by
  exact ((mem_adjacencyEdges A _ _).mp (List.get_mem (adjacencyEdges A) i)).2.2.2

theorem adjacencyEdgeEnds_lt (A : List (List Bool)) (i : Fin (adjacencyEdges A).length) :
    (adjacencyEdgeEnds A i).1.val < (adjacencyEdgeEnds A i).2.val := by
  exact ((mem_adjacencyEdges A _ _).mp (List.get_mem (adjacencyEdges A) i)).2.2.1

theorem adjacencyEdgeEnds_complete (A : List (List Bool)) (u v : Fin A.length)
    (h : (adjacencyGraph A).Adj u v) :
    ∃ i, s(u, v) = s((adjacencyEdgeEnds A i).1, (adjacencyEdgeEnds A i).2) := by
  have hne : u.val ≠ v.val := by
    intro heq
    exact (adjacencyGraph A).ne_of_adj h (Fin.ext heq)
  rcases lt_or_gt_of_ne hne with huv | hvu
  · have hm := (mem_adjacencyEdges A u.val v.val).mpr ⟨u.isLt, v.isLt, huv, h⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    have hu : (adjacencyEdgeEnds A i).1 = u := Fin.ext (congrArg Prod.fst hi)
    have hv : (adjacencyEdgeEnds A i).2 = v := Fin.ext (congrArg Prod.snd hi)
    exact ⟨i, by rw [hu, hv]⟩
  · have hm := (mem_adjacencyEdges A v.val u.val).mpr
      ⟨v.isLt, u.isLt, hvu, h.symm⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    have hv : (adjacencyEdgeEnds A i).1 = v := Fin.ext (congrArg Prod.fst hi)
    have hu : (adjacencyEdgeEnds A i).2 = u := Fin.ext (congrArg Prod.snd hi)
    exact ⟨i, by rw [hu, hv]; exact Sym2.eq_swap⟩

theorem adjacencyEdgeEnds_unique (A : List (List Bool))
    (i j : Fin (adjacencyEdges A).length)
    (h : s((adjacencyEdgeEnds A i).1, (adjacencyEdgeEnds A i).2) =
      s((adjacencyEdgeEnds A j).1, (adjacencyEdgeEnds A j).2)) : i = j := by
  rcases Sym2.eq_iff.mp h with h | h
  · apply (List.nodup_iff_injective_get.mp (adjacencyEdges_nodup A))
    exact Prod.ext (congrArg Fin.val h.1) (congrArg Fin.val h.2)
  · have hi := adjacencyEdgeEnds_lt A i
    have hj := adjacencyEdgeEnds_lt A j
    have h1 := congrArg Fin.val h.1
    have h2 := congrArg Fin.val h.2
    omega

@[fun_prop]
theorem polyTime_adjacencyEdges :
    ComputableInPolyTime adjacencyEdges adjacencyEncoding
      (encList (encProd encUnary encUnary)) := by
  unfold adjacencyEdges List.product adjacencyEncoding
  fun_prop

end ProbMetricDimProof.Counting
