import ProbMetricDimProof.Cycle.MixedPDim
import ProbMetricDimProof.Cycle.StandardResolving
import ProbMetricDimProof.Graph.Resolving
import ProbMetricDimProof.PDim.InfiniteSampling
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# The coordinate cycle model and the graph cycle

The modular distance and the edge indices used by the cycle calculations are
identified with graph distance and unordered edges of Mathlib's `cycleGraph`.
-/

namespace ProbMetricDimProof.Cycle

open SimpleGraph
attribute [local instance] Classical.propDecidable

theorem cwDist_eq_if {n : Nat} (u v : Fin n) :
    cwDist u v = if u.val ≤ v.val then v.val - u.val else n + v.val - u.val := by
  by_cases h : u.val ≤ v.val
  · rw [if_pos h]
    exact cwDist_mk_of_le h v.isLt
  · rw [if_neg h]
    have hvu : v.val < u.val := by omega
    have hmod : v.val + n - u.val < n := by omega
    simp only [cwDist, Nat.mod_eq_of_lt hmod]
    omega

theorem dist_triangle {n : Nat} (u v w : Fin n) :
    dist u w ≤ dist u v + dist v w := by
  have hu := u.isLt
  have hv := v.isLt
  have hw := w.isLt
  simp only [dist, cwDist_eq_if]
  split_ifs <;> omega

/-- The next vertex in clockwise order. -/
def nextVertex {n : Nat} (hn : 0 < n) (u : Fin n) : Fin n :=
  ⟨(u.val + 1) % n, Nat.mod_lt _ hn⟩

theorem cwDist_nextVertex {n : Nat} (hn : 0 < n) (u v : Fin n) (huv : u ≠ v) :
    cwDist (nextVertex hn u) v + 1 = cwDist u v := by
  have hu := u.isLt
  have hv := v.isLt
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  simp only [cwDist_eq_if, nextVertex]
  by_cases hlast : u.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlast]
    split_ifs <;> omega
  · have hl : u.val + 1 = n := by omega
    rw [hl, Nat.mod_self]
    split_ifs <;> omega

theorem cycleGraph_adj_nextVertex {n : Nat} (hn : 2 ≤ n) (u : Fin n) :
    (cycleGraph n).Adj u (nextVertex (by omega) u) := by
  have hu := u.isLt
  rw [cycleGraph_adj']
  right
  simp only [Fin.val_sub, nextVertex]
  by_cases hlast : u.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlast]
    have hmod : n - u.val + (u.val + 1) = n + 1 := by omega
    rw [hmod, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < n)]
  · have hl : u.val + 1 = n := by omega
    rw [hl, Nat.mod_self]
    have hrew : n - u.val + 0 = 1 := by omega
    rw [hrew, Nat.mod_eq_of_lt (by omega : 1 < n)]

theorem dist_le_cwDist_graph {n : Nat} (hn : 2 ≤ n) (u v : Fin n) :
    (cycleGraph n).dist u v ≤ cwDist u v := by
  haveI : Nonempty (Fin n) := ⟨u⟩
  have hc : (cycleGraph n).Connected := ⟨cycleGraph_preconnected⟩
  induction h : cwDist u v using Nat.strong_induction_on generalizing u v with
  | h d ih =>
    by_cases heq : u = v
    · subst v
      simp
    · have hnext := cwDist_nextVertex (by omega) u v heq
      have hlt : cwDist (nextVertex (by omega) u) v < d := by omega
      have hrec := ih _ hlt (nextVertex (by omega) u) v rfl
      have htri := hc.dist_triangle (u := u) (v := nextVertex (by omega) u) (w := v)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr (cycleGraph_adj_nextVertex hn u)] at htri
      omega

theorem fin_sub_val_eq_cwDist {n : Nat} (u v : Fin n) :
    (v - u).val = cwDist u v := by
  rw [Fin.val_sub]
  unfold cwDist
  have hu := u.isLt
  congr 1
  omega

theorem dist_adj_eq_one {n : Nat} (hn : 2 ≤ n) {u v : Fin n}
    (huv : (cycleGraph n).Adj u v) : dist u v = 1 := by
  have hpos := cwDist_pos_of_ne (by omega : 0 < n) huv.ne
  have hpos' := cwDist_pos_of_ne (by omega : 0 < n) huv.ne.symm
  rw [cycleGraph_adj'] at huv
  simp only [fin_sub_val_eq_cwDist] at huv
  unfold dist
  omega

theorem coordinateDistance_le_walk {n : Nat} (hn : 2 ≤ n) {u v : Fin n}
    (p : (cycleGraph n).Walk u v) : dist u v ≤ p.length := by
  induction p with
  | nil => simp [dist_self]
  | @cons a b c hab p ih =>
    have htri := dist_triangle a b c
    rw [dist_adj_eq_one hn hab] at htri
    simp only [Walk.length_cons]
    omega

/-- The coordinate distance is exactly shortest-path distance in `C_n`. -/
theorem cycleGraph_dist {n : Nat} (hn : 2 ≤ n) (u v : Fin n) :
    (cycleGraph n).dist u v = dist u v := by
  haveI : Nonempty (Fin n) := ⟨u⟩
  have hc : (cycleGraph n).Connected := ⟨cycleGraph_preconnected⟩
  apply le_antisymm
  · have hforward := dist_le_cwDist_graph hn u v
    have hbackward := dist_le_cwDist_graph hn v u
    rw [SimpleGraph.dist_comm] at hbackward
    exact le_min hforward hbackward
  · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
    rw [← hp]
    exact coordinateDistance_le_walk hn p

theorem cycleGraph_adj_iff_nextVertex {n : Nat} (hn : 2 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔ v = nextVertex (by omega) u ∨ u = nextVertex (by omega) v := by
  constructor
  · intro h
    rw [cycleGraph_adj'] at h
    simp only [fin_sub_val_eq_cwDist] at h
    rcases h with h | h
    · right
      apply Fin.ext
      have heq := add_cwDist_mod (by omega : 0 < n) v u
      rw [h] at heq
      exact heq.symm
    · left
      apply Fin.ext
      have heq := add_cwDist_mod (by omega : 0 < n) u v
      rw [h] at heq
      exact heq.symm
  · rintro (h | h)
    · subst v
      exact cycleGraph_adj_nextVertex hn u
    · subst u
      exact (cycleGraph_adj_nextVertex hn v).symm

theorem nextVertex_nextVertex_ne {n : Nat} (hn : 3 ≤ n) (u : Fin n) :
    nextVertex (by omega) (nextVertex (by omega) u) ≠ u := by
  intro heq
  have hv := congrArg Fin.val heq
  have hu := u.isLt
  dsimp [nextVertex] at hv
  by_cases hlast : u.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlast] at hv
    by_cases hlast' : u.val + 1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlast'] at hv
      omega
    · have heq : u.val + 1 + 1 = n := by omega
      rw [heq, Nat.mod_self] at hv
      omega
  · have heq : u.val + 1 = n := by omega
    rw [heq, Nat.mod_self] at hv
    norm_num [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    omega

/-- The graph edge indexed by its clockwise initial endpoint. -/
def cycleEdge {n : Nat} (hn : 2 ≤ n) (e : Fin n) : (cycleGraph n).edgeSet :=
  Graph.edgeOfAdj (cycleGraph n) (cycleGraph_adj_nextVertex hn e)

theorem cycleEdge_bijective {n : Nat} (hn : 3 ≤ n) :
    Function.Bijective (cycleEdge (by omega : 2 ≤ n)) := by
  constructor
  · intro u v heq
    have hp := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hp with h | h
    · exact h.1
    · have htwice : nextVertex (by omega) (nextVertex (by omega) u) = u := by
        rw [h.2]
        exact h.1.symm
      exact False.elim (nextVertex_nextVertex_ne hn u htwice)
  · intro E
    obtain ⟨u, v, huv, rfl⟩ := Graph.exists_edge_endpoints (cycleGraph n) E
    rcases (cycleGraph_adj_iff_nextVertex (by omega : 2 ≤ n) u v).mp huv with h | h
    · subst v
      exact ⟨u, rfl⟩
    · subst u
      refine ⟨v, ?_⟩
      apply Subtype.ext
      exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

/-- For cycles of order at least three the clockwise indices enumerate all
unordered edges exactly once. -/
noncomputable def cycleEdgeEquiv {n : Nat} (hn : 3 ≤ n) : Fin n ≃ (cycleGraph n).edgeSet :=
  Equiv.ofBijective (cycleEdge (by omega : 2 ≤ n)) (cycleEdge_bijective hn)

theorem cycleGraph_edgeDist {n : Nat} (hn : 3 ≤ n) (s e : Fin n) :
    Graph.edgeDist (cycleGraph n) s (cycleEdgeEquiv hn e) = edgeDist (by omega) s e := by
  change min ((cycleGraph n).dist s e) ((cycleGraph n).dist s (nextVertex (by omega) e)) = _
  simp only [cycleGraph_dist (by omega : 2 ≤ n)]
  rfl

/-- The coordinate mixed objects enumerate actual graph vertices and edges. -/
noncomputable def cycleMixedObjectEquiv {n : Nat} (hn : 3 ≤ n) :
    ResolverSystem.MixedObj (Fin n) (Fin n) ≃ Graph.MixedObject (cycleGraph n) where
  toFun
    | .vertex v => .vertex v
    | .edge e => .edge (cycleEdgeEquiv hn e)
  invFun
    | .vertex v => .vertex v
    | .edge e => .edge ((cycleEdgeEquiv hn).symm e)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

theorem cycleGraph_mixed_dist {n : Nat} (hn : 3 ≤ n) (s : Fin n)
    (x : ResolverSystem.MixedObj (Fin n) (Fin n)) :
    (Graph.mixedSystem (cycleGraph n)).dist s (cycleMixedObjectEquiv hn x) =
      (mixedSystem n (by omega)).dist s x := by
  cases x with
  | vertex v => exact cycleGraph_dist (by omega) s v
  | edge e => exact cycleGraph_edgeDist hn s e

private theorem resolving_iff_objectEquiv {V X Y : Type*} [DecidableEq V]
    (M : ResolverSystem V X) (N : ResolverSystem V Y) (e : X ≃ Y)
    (hd : ∀ s x, N.dist s (e x) = M.dist s x) (S : Finset V) :
    N.Resolving S ↔ M.Resolving S := by
  constructor
  · intro h x y hxy
    obtain ⟨s, hs, hdist⟩ := h (e x) (e y) (fun heq => hxy (e.injective heq))
    exact ⟨s, hs, by simpa only [hd] using hdist⟩
  · intro h x y hxy
    obtain ⟨s, hs, hdist⟩ := h (e.symm x) (e.symm y)
      (fun heq => hxy (e.symm.injective heq))
    refine ⟨s, hs, ?_⟩
    simpa only [← hd, e.apply_symm_apply] using hdist

theorem vertex_resolving_cycleGraph_iff {n : Nat} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    (Graph.vertexSystem (cycleGraph n)).Resolving S ↔ (vertexSystem n).Resolving S :=
  resolving_iff_objectEquiv _ _ (Equiv.refl _) (fun s x => cycleGraph_dist (by omega) s x) S

theorem edge_resolving_cycleGraph_iff {n : Nat} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    (Graph.edgeSystem (cycleGraph n)).Resolving S ↔ (edgeSystem n (by omega)).Resolving S :=
  resolving_iff_objectEquiv _ _ (cycleEdgeEquiv hn) (cycleGraph_edgeDist hn) S

theorem vertex_family_cycleGraph {n : Nat} (hn : 3 ≤ n) :
    (Graph.vertexSystem (cycleGraph n)).Resolving = (vertexSystem n).Resolving := by
  funext S
  exact propext (vertex_resolving_cycleGraph_iff hn S)

theorem edge_family_cycleGraph {n : Nat} (hn : 3 ≤ n) :
    (Graph.edgeSystem (cycleGraph n)).Resolving = (edgeSystem n (by omega)).Resolving := by
  funext S
  exact propext (edge_resolving_cycleGraph_iff hn S)

theorem edgeResolving_cycleGraph_iff_vertexResolving {n : Nat} (hn : 3 ≤ n)
    (S : Finset (Fin n)) :
    (Graph.edgeSystem (cycleGraph n)).Resolving S ↔ (Graph.vertexSystem (cycleGraph n)).Resolving S := by
  rw [edge_resolving_cycleGraph_iff hn, vertex_resolving_cycleGraph_iff hn]
  exact edgeResolving_iff_vertexResolving hn S

theorem odd_cycleGraph_vertex_pdimClosedForm {k : Nat} (hk : 1 ≤ k) :
    pdimClosedForm (Fin (2 * k + 1)) (Graph.vertexSystem (cycleGraph (2 * k + 1))).Resolving =
      (2 * ((2 * k + 1 : Nat) : Rat) - 1) / (((2 * k + 1 : Nat) : Rat) - 1) := by
  rw [vertex_family_cycleGraph (by omega : 3 ≤ 2 * k + 1)]
  exact odd_vertex_pdimClosedForm hk

theorem even_cycleGraph_vertex_pdimClosedForm {k : Nat} (hk : 2 ≤ k) :
    pdimClosedForm (Fin (2 * k)) (Graph.vertexSystem (cycleGraph (2 * k))).Resolving =
      (2 * ((2 * k : Nat) : Rat) - 2) / (((2 * k : Nat) : Rat) - 2) := by
  rw [vertex_family_cycleGraph (by omega : 3 ≤ 2 * k)]
  exact even_vertex_pdimClosedForm hk

theorem odd_cycleGraph_edge_pdimClosedForm {k : Nat} (hk : 1 ≤ k) :
    pdimClosedForm (Fin (2 * k + 1)) (Graph.edgeSystem (cycleGraph (2 * k + 1))).Resolving =
      (2 * ((2 * k + 1 : Nat) : Rat) - 1) / (((2 * k + 1 : Nat) : Rat) - 1) := by
  rw [edge_family_cycleGraph (by omega : 3 ≤ 2 * k + 1)]
  exact odd_edge_pdimClosedForm hk

theorem even_cycleGraph_edge_pdimClosedForm {k : Nat} (hk : 2 ≤ k) :
    pdimClosedForm (Fin (2 * k)) (Graph.edgeSystem (cycleGraph (2 * k))).Resolving =
      (2 * ((2 * k : Nat) : Rat) - 2) / (((2 * k : Nat) : Rat) - 2) := by
  rw [edge_family_cycleGraph (by omega : 3 ≤ 2 * k)]
  exact even_edge_pdimClosedForm hk

/-- The mixed resolving family in the cycle calculations is the actual graph family. -/
theorem mixed_resolving_cycleGraph_iff {n : Nat} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    Graph.MixedResolving (cycleGraph n) S ↔ (mixedSystem n (by omega)).Resolving S :=
  resolving_iff_objectEquiv _ _ (cycleMixedObjectEquiv hn) (cycleGraph_mixed_dist hn) S

theorem mixedPDim_cycleGraph_eq_coordinate {n : Nat} (hn : 3 ≤ n) :
    Graph.mixedPDim (cycleGraph n) = mixedPDim n (by omega) := by
  classical
  have hfamily : Graph.MixedResolving (cycleGraph n) = MixedResolvingFamily n (by omega) := by
    funext S
    exact propext (mixed_resolving_cycleGraph_iff hn S)
  unfold Graph.mixedPDim mixedPDim
  rw [hfamily]

theorem mixedPDim_cycleGraph_odd {k : Nat} (hk : 1 ≤ k) :
    Graph.mixedPDim (cycleGraph (2 * k + 1)) =
      5 + (1 : Rat) / ((k : Rat) * ((k + 1 : Nat) : Rat)) := by
  rw [mixedPDim_cycleGraph_eq_coordinate (by omega), mixedPDim_odd_cycle hk]

theorem mixedPDim_cycleGraph_even {k : Nat} (hk : 2 ≤ k) :
    Graph.mixedPDim (cycleGraph (2 * k)) =
      5 + (1 : Rat) / ((k - 1 : Nat) : Rat) -
        (1 : Rat) / ((2 * k - 1 : Nat) : Rat) - (4 : Rat) / ((k + 1 : Nat) : Rat) := by
  rw [mixedPDim_cycleGraph_eq_coordinate (by omega), mixedPDim_even_cycle hk]

/-- The existing cycle closed formulas are also actual i.i.d. hitting-time expectations
for the graph-distance mixed resolving system. -/
theorem expected_cycleGraph_mixed {n : Nat} [Nonempty (Fin n)]
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)] (hn : 3 ≤ n) :
    (∫ ω, (unboundedHittingTime (Graph.MixedResolving (cycleGraph n)) ∅ ω).toReal
      ∂iidDrawMeasure (Fin n)) = (mixedPDim n (by omega) : Real) := by
  classical
  rw [integral_hittingTime_eq_pdimClosedForm (Graph.MixedResolving (cycleGraph n))
    (ResolverSystem.resolving_upwardClosed (Graph.mixedSystem (cycleGraph n)))
    (Graph.full_mixed_resolving _ ⟨cycleGraph_preconnected⟩)]
  change (Graph.mixedPDim (cycleGraph n) : Real) = _
  rw [mixedPDim_cycleGraph_eq_coordinate hn]

theorem expected_cycleGraph_vertex {n : Nat} [Nonempty (Fin n)]
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)] (hn : 3 ≤ n) :
    (∫ ω, (unboundedHittingTime (Graph.vertexSystem (cycleGraph n)).Resolving ∅ ω).toReal
      ∂iidDrawMeasure (Fin n)) = (pdimClosedForm (Fin n) (vertexSystem n).Resolving : Real) := by
  rw [integral_hittingTime_eq_pdimClosedForm (Graph.vertexSystem (cycleGraph n)).Resolving
    (ResolverSystem.resolving_upwardClosed _)
    (Graph.full_vertex_resolving _ ⟨cycleGraph_preconnected⟩), vertex_family_cycleGraph hn]

theorem expected_cycleGraph_edge {n : Nat} [Nonempty (Fin n)]
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)] (hn : 3 ≤ n) :
    (∫ ω, (unboundedHittingTime (Graph.edgeSystem (cycleGraph n)).Resolving ∅ ω).toReal
      ∂iidDrawMeasure (Fin n)) =
      (pdimClosedForm (Fin n) (edgeSystem n (by omega)).Resolving : Real) := by
  rw [integral_hittingTime_eq_pdimClosedForm (Graph.edgeSystem (cycleGraph n)).Resolving
    (ResolverSystem.resolving_upwardClosed _)
    (Graph.full_edge_resolving _ ⟨cycleGraph_preconnected⟩), edge_family_cycleGraph hn]

end ProbMetricDimProof.Cycle
