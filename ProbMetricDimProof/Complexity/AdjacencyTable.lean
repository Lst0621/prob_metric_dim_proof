import ProbMetricDimProof.Complexity.ObservationTable
import ProbMetricDimProof.Graph.DistanceCertificate

/-!
# Adjacency input and local verification of distance tables

A Boolean adjacency table represents an undirected simple graph on its row
indices. Either orientation supplies an edge; diagonal entries are ignored.
The interpretation is total on ragged tables. Local distance checks have a
unique solution, and a solution exists exactly for nonempty connected graphs.
-/

namespace ProbMetricDimProof.Counting

/-- Interpret an adjacency table, ignoring loops and accepting either orientation. -/
def adjacent (A : List (List Bool)) (u v : Nat) : Bool :=
  decide (u ≠ v) && ((A.getD u []).getD v false || (A.getD v []).getD u false)

/-- The graph represented by adjacency input, on the finite set of row indices. -/
def adjacencyGraph (A : List (List Bool)) : SimpleGraph (Fin A.length) where
  Adj u v := adjacent A u.val v.val = true
  symm := ⟨by
    intro u v h
    simpa [adjacent, ne_comm, Bool.or_comm] using h⟩
  loopless := ⟨by
    intro u h
    simp [adjacent] at h⟩

/-- Polynomially many finite checks for a proposed natural distance table. -/
def verifyDistances (A : List (List Bool)) (D : List (List Nat)) : Bool :=
  decide (0 < A.length) &&
    (List.range A.length).all fun u =>
      (List.range A.length).all fun v =>
        ((entry D u v == 0) == (u == v)) &&
          (((u == v) || (List.range A.length).any fun w =>
              adjacent A u w && decide (entry D w v + 1 = entry D u v)) &&
            (List.range A.length).all fun w =>
              !(adjacent A u w) || decide (entry D u v ≤ entry D w v + 1))

private theorem zeroCheck_iff (d u v : Nat) :
    ((d == 0) == (u == v)) = true ↔ (d = 0 ↔ u = v) := by
  rw [beq_iff_eq, Bool.eq_iff_iff]
  simp only [beq_iff_eq]

theorem verifyDistances_iff (A : List (List Bool)) (D : List (List Nat)) :
    verifyDistances A D = true ↔ 0 < A.length ∧
      Graph.VertexDistanceCertificate (adjacencyGraph A)
        (fun u v => entry D u.val v.val) := by
  simp only [verifyDistances, Bool.and_eq_true, zeroCheck_iff, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true']
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨hpos, h⟩
    refine ⟨hpos, ?_⟩
    constructor
    · intro u v
      simpa only [Fin.ext_iff] using (h u.val u.isLt v.val v.isLt).1
    · intro u v huv
      rcases (h u.val u.isLt v.val v.isLt).2.1 with heq | ⟨w, hw, hadj, hdist⟩
      · exact (huv (Fin.ext heq)).elim
      · exact ⟨⟨w, hw⟩, hadj, hdist⟩
    · intro u w v huw
      rcases (h u.val u.isLt v.val v.isLt).2.2 w.val w.isLt with hno | hle
      · change adjacent A u.val w.val = true at huw
        rw [huw] at hno
        contradiction
      · exact hle
  · rintro ⟨hpos, C⟩
    refine ⟨hpos, ?_⟩
    intro u hu v hv
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Fin.ext_iff] using C.zero ⟨u, hu⟩ ⟨v, hv⟩
    · by_cases huv : u = v
      · exact Or.inl huv
      · obtain ⟨w, hw, hd⟩ := C.predecessor ⟨u, hu⟩ ⟨v, hv⟩ (by
          intro heq
          exact huv (congrArg Fin.val heq))
        exact Or.inr ⟨w.val, w.isLt, hw, hd⟩
    · intro w hw
      by_cases hadj : adjacent A u w = true
      · exact Or.inr (C.edge_lipschitz ⟨u, hu⟩ ⟨w, hw⟩ ⟨v, hv⟩ hadj)
      · exact Or.inl (Bool.eq_false_iff.mpr hadj)

theorem connected_of_verifyDistances {A : List (List Bool)} {D : List (List Nat)}
    (h : verifyDistances A D = true) : (adjacencyGraph A).Connected := by
  obtain ⟨hpos, C⟩ := (verifyDistances_iff A D).mp h
  letI : Nonempty (Fin A.length) := ⟨⟨0, hpos⟩⟩
  exact C.connected

theorem dist_eq_of_verifyDistances {A : List (List Bool)} {D : List (List Nat)}
    (h : verifyDistances A D = true) (u v : Fin A.length) :
    (adjacencyGraph A).dist u v = entry D u.val v.val :=
  ((verifyDistances_iff A D).mp h).2.dist_eq u v

/-- Extend actual graph distances by zero outside the declared vertex range. -/
noncomputable def graphDistance (A : List (List Bool)) (u v : Nat) : Nat :=
  if hu : u < A.length then
    if hv : v < A.length then (adjacencyGraph A).dist ⟨u, hu⟩ ⟨v, hv⟩ else 0
  else 0

/-- Canonical row-major table of actual distances; this definition has no time claim. -/
noncomputable def graphDistanceTable (A : List (List Bool)) : List (List Nat) :=
  (List.range A.length).map fun u => (List.range A.length).map fun v => graphDistance A u v

@[simp]
theorem length_graphDistanceTable (A : List (List Bool)) :
    (graphDistanceTable A).length = A.length := by simp [graphDistanceTable]

theorem entry_graphDistanceTable (A : List (List Bool)) (u v : Nat) :
    entry (graphDistanceTable A) u v = graphDistance A u v := by
  by_cases hu : u < A.length <;> by_cases hv : v < A.length <;>
    simp [entry, graphDistanceTable, graphDistance, List.getD, List.getElem?_map,
      List.getElem?_range, hu, hv]

theorem verify_graphDistanceTable {A : List (List Bool)} (hconn : (adjacencyGraph A).Connected) :
    verifyDistances A (graphDistanceTable A) = true := by
  rw [verifyDistances_iff]
  have hpos : 0 < A.length := Fintype.card_pos_iff.mpr hconn.nonempty |>.trans_eq (by simp)
  refine ⟨hpos, ?_⟩
  have hdist : (fun u v : Fin A.length => entry (graphDistanceTable A) u.val v.val) =
      (adjacencyGraph A).dist := by
    funext u v
    simp [entry_graphDistanceTable, graphDistance, u.isLt, v.isLt]
  rw [hdist]
  exact Graph.vertexDistanceCertificate_dist hconn

end ProbMetricDimProof.Counting
