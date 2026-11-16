import ProbMetricDimProof.Graph.DistanceMatrix
import ProbMetricDimProof.Graph.Path
import ProbMetricDimProof.Cycle.Bounds
import ProbMetricDimProof.PDim.ProfileComparison

/-!
# Certified mixed-distance matrices for `P_4` and `C_4`

Example 6.6 is checked from literal edge lists, complete mixed-distance
matrices, and complete lists of mixed resolving sets. Kernel-checked
certificates identify the matrices with distances in the stated graphs, and the
graphs are then identified with Mathlib's `pathGraph 4` and `cycleGraph 4`.
The first four rows are vertices; the remaining rows follow the edge order.
-/

namespace ProbMetricDimProof.Graph.MatrixP4C4Example

open SimpleGraph

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def p4Ends : Fin 3 → Fin 4 × Fin 4 := ![(0, 1), (1, 2), (2, 3)]

def c4Ends : Fin 4 → Fin 4 × Fin 4 := ![(0, 1), (1, 2), (2, 3), (3, 0)]

def p4Graph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet (↑((Finset.univ : Finset (Fin 3)).image
    (fun e => s((p4Ends e).1, (p4Ends e).2))) : Set (Sym2 (Fin 4)))

instance p4Graph_decidable : DecidableRel p4Graph.Adj := by
  dsimp only [p4Graph]
  infer_instance

def c4Graph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet (↑((Finset.univ : Finset (Fin 4)).image
    (fun e => s((c4Ends e).1, (c4Ends e).2))) : Set (Sym2 (Fin 4)))

instance c4Graph_decidable : DecidableRel c4Graph.Adj := by
  dsimp only [c4Graph]
  infer_instance

/-- Full object-by-landmark matrix: four vertex rows, then 3 edge rows. -/
def p4Matrix : Fin 7 → Fin 4 → Nat :=
  ![
    ![0, 1, 2, 3],
    ![1, 0, 1, 2],
    ![2, 1, 0, 1],
    ![3, 2, 1, 0],
    ![0, 0, 1, 2],
    ![1, 0, 0, 1],
    ![2, 1, 0, 0]]

/-- Full object-by-landmark matrix: four vertex rows, then 4 edge rows. -/
def c4Matrix : Fin 8 → Fin 4 → Nat :=
  ![
    ![0, 1, 2, 1],
    ![1, 0, 1, 2],
    ![2, 1, 0, 1],
    ![1, 2, 1, 0],
    ![0, 0, 1, 1],
    ![1, 0, 0, 1],
    ![1, 1, 0, 0],
    ![0, 1, 1, 0]]

instance p4Matrix_decidable : DecidablePred (matrixResolves (n := 4) (m := 3) p4Matrix) :=
  matrixResolves_decidable (n := 4) (m := 3) p4Matrix

instance c4Matrix_decidable : DecidablePred (matrixResolves (n := 4) (m := 4) c4Matrix) :=
  matrixResolves_decidable (n := 4) (m := 4) c4Matrix

/-- Bit `i` records whether vertex `i` is a landmark: every superset of the two leaves. -/
def p4ClaimedMasks : Finset Nat := {9, 11, 13, 15}

/-- Bit `i` records whether vertex `i` is a landmark: every set of at least three vertices. -/
def c4ClaimedMasks : Finset Nat := {7, 11, 13, 14, 15}

def p4ClaimedSubsets : Finset (Finset (Fin 4)) := p4ClaimedMasks.image (subsetOfMask 4)

def c4ClaimedSubsets : Finset (Finset (Fin 4)) := c4ClaimedMasks.image (subsetOfMask 4)

def p4ClaimedFamily (S : Finset (Fin 4)) : Prop := S ∈ p4ClaimedSubsets

def c4ClaimedFamily (S : Finset (Fin 4)) : Prop := S ∈ c4ClaimedSubsets

instance p4ClaimedFamily_decidable : DecidablePred p4ClaimedFamily := fun S =>
  inferInstanceAs (Decidable (S ∈ p4ClaimedSubsets))

instance c4ClaimedFamily_decidable : DecidablePred c4ClaimedFamily := fun S =>
  inferInstanceAs (Decidable (S ∈ c4ClaimedSubsets))

/-- Every matrix entry is certified against the actual graph and edge list. -/
theorem p4Certificate : DistanceMatrixCertificate p4Graph p4Ends p4Matrix := by
  constructor <;> decide +kernel

/-- Every matrix entry is certified against the actual graph and edge list. -/
theorem c4Certificate : DistanceMatrixCertificate c4Graph c4Ends c4Matrix := by
  constructor <;> decide +kernel

/-- This verifies completeness as well as correctness of the supplied list. -/
theorem p4Matrix_claims : ∀ S : Finset (Fin 4),
    matrixResolves (m := 3) p4Matrix S ↔ p4ClaimedFamily S := by
  have hfinite : ∀ S ∈ ((Finset.univ : Finset (Fin 4)).powerset),
      matrixResolves (m := 3) p4Matrix S ↔ p4ClaimedFamily S := by
    decide +kernel
  intro S
  exact hfinite S (Finset.mem_powerset.mpr (Finset.subset_univ S))

/-- This verifies completeness as well as correctness of the supplied list. -/
theorem c4Matrix_claims : ∀ S : Finset (Fin 4),
    matrixResolves (m := 4) c4Matrix S ↔ c4ClaimedFamily S := by
  have hfinite : ∀ S ∈ ((Finset.univ : Finset (Fin 4)).powerset),
      matrixResolves (m := 4) c4Matrix S ↔ c4ClaimedFamily S := by
    decide +kernel
  intro S
  exact hfinite S (Finset.mem_powerset.mpr (Finset.subset_univ S))

theorem p4mixed_resolving_iff_claimed (S : Finset (Fin 4)) :
    MixedResolving p4Graph S ↔ p4ClaimedFamily S :=
  (certified_mixed_resolving_iff p4Certificate S).trans (p4Matrix_claims S)

theorem c4mixed_resolving_iff_claimed (S : Finset (Fin 4)) :
    MixedResolving c4Graph S ↔ c4ClaimedFamily S :=
  (certified_mixed_resolving_iff c4Certificate S).trans (c4Matrix_claims S)

theorem p4Graph_eq_pathGraph : p4Graph = pathGraph 4 := by
  have hadj : ∀ u v : Fin 4, p4Graph.Adj u v ↔ (pathGraph 4).Adj u v := by
    intro u v
    rw [pathGraph_adj]
    revert u v
    decide +kernel
  apply SimpleGraph.ext
  funext u v
  exact propext (hadj u v)

theorem c4Graph_eq_cycleGraph : c4Graph = cycleGraph 4 := by
  have hadj : ∀ u v : Fin 4, c4Graph.Adj u v ↔ (cycleGraph 4).Adj u v := by
    decide +kernel
  apply SimpleGraph.ext
  funext u v
  exact propext (hadj u v)

def p4NonResolvingProfile : Fin 5 → Nat := ![1, 4, 5, 2, 0]

def c4NonResolvingProfile : Fin 5 → Nat := ![1, 4, 6, 0, 0]

private theorem p4Claimed_profile : ∀ k : Fin 5,
    nonResolvingCount (Fin 4) p4ClaimedFamily k.val = p4NonResolvingProfile k := by
  decide +kernel

private theorem c4Claimed_profile : ∀ k : Fin 5,
    nonResolvingCount (Fin 4) c4ClaimedFamily k.val = c4NonResolvingProfile k := by
  decide +kernel

private theorem p4Claimed_pdim : pdimClosedForm (Fin 4) p4ClaimedFamily = 6 := by
  decide +kernel

private theorem c4Claimed_pdim : pdimClosedForm (Fin 4) c4ClaimedFamily = 13 / 3 := by
  decide +kernel

attribute [local instance] Classical.propDecidable

private theorem nonResolvingCount_congr
    {n : Nat} {A B : Finset (Fin n) → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ S, A S ↔ B S) (k : Nat) :
    nonResolvingCount (Fin n) A k = nonResolvingCount (Fin n) B k := by
  apply Nat.le_antisymm
  · exact nonResolvingCount_antitone (fun S hS => (h S).mpr hS) k
  · exact nonResolvingCount_antitone (fun S hS => (h S).mp hS) k

/-- The profile `N^m(P_4) = (1,4,5,2,0)` of Example 6.6. -/
theorem pathGraph_four_mixed_profile (k : Fin 5) :
    nonResolvingCount (Fin 4) (MixedResolving (pathGraph 4)) k.val = p4NonResolvingProfile k := by
  rw [← p4Graph_eq_pathGraph,
    nonResolvingCount_congr (B := p4ClaimedFamily) p4mixed_resolving_iff_claimed]
  exact p4Claimed_profile k

/-- The profile `N^m(C_4) = (1,4,6,0,0)` of Example 6.6. -/
theorem cycleGraph_four_mixed_profile (k : Fin 5) :
    nonResolvingCount (Fin 4) (MixedResolving (cycleGraph 4)) k.val = c4NonResolvingProfile k := by
  rw [← c4Graph_eq_cycleGraph,
    nonResolvingCount_congr (B := c4ClaimedFamily) c4mixed_resolving_iff_claimed]
  exact c4Claimed_profile k

theorem pathGraph_four_mixed_pdim : mixedPDimClosedForm (pathGraph 4) = 6 := by
  rw [← p4Graph_eq_pathGraph]
  exact (pdimClosedForm_congr (B := p4ClaimedFamily) p4mixed_resolving_iff_claimed).trans
    p4Claimed_pdim

theorem cycleGraph_four_mixed_pdim : mixedPDimClosedForm (cycleGraph 4) = 13 / 3 := by
  rw [← c4Graph_eq_cycleGraph]
  exact (pdimClosedForm_congr (B := c4ClaimedFamily) c4mixed_resolving_iff_claimed).trans
    c4Claimed_pdim

/-- Example 6.6: `pdim_m(C_4) = 13/3 < 6 = pdim_m(P_4)`. -/
theorem cycleGraph_four_lt_pathGraph_four :
    mixedPDimClosedForm (cycleGraph 4) = 13 / 3 ∧ (13 : Rat) / 3 < 6 ∧
      mixedPDimClosedForm (pathGraph 4) = 6 :=
  ⟨cycleGraph_four_mixed_pdim, by norm_num, pathGraph_four_mixed_pdim⟩

/-- The closing remark of Example 6.6: for every `n ≥ 4`, the mixed value of `C_n` is below
that of `P_n`, and the gap grows linearly. -/
theorem cycleGraph_mixed_pdim_lt_pathGraph {n : Nat} (hn : 4 ≤ n) :
    mixedPDimClosedForm (cycleGraph n) ≤ 11 / 2 ∧
      mixedPDimClosedForm (pathGraph n) = 3 * (n : Rat) / 2 ∧
      mixedPDimClosedForm (cycleGraph n) < mixedPDimClosedForm (pathGraph n) := by
  have hc := Cycle.mixedPDimClosedForm_cycle_le_eleven_halves (n := n) (by omega)
  have hp := path_mixedPDimClosedForm (n := n) (by omega)
  have hn' : (4 : Rat) ≤ n := by exact_mod_cast hn
  refine ⟨hc, hp, ?_⟩
  rw [hp]
  linarith

end ProbMetricDimProof.Graph.MatrixP4C4Example
