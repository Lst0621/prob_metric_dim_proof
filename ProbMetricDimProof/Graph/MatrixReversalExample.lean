import ProbMetricDimProof.Graph.DistanceMatrix
import ProbMetricDimProof.Graph.WithoutReplacementExtremal

/-!
# Certified sampling-order reversal

Example 3.4 is checked from explicit graph edges, complete vertex/edge
observation matrices, and complete lists of claimed standard resolving sets.
The finite certificates use kernel computation; the tables are not assumed
to be graph distances.
-/

namespace ProbMetricDimProof.Graph.MatrixReversalExample

open SimpleGraph
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Edge labels in the order of the final matrix rows. -/
def firstEnds : Fin 5 → Fin 6 × Fin 6 := ![(0, 5), (1, 5), (2, 4), (3, 4), (3, 5)]

def firstEdges : Finset (Sym2 (Fin 6)) := {s(0, 5), s(1, 5), s(2, 4), s(3, 4), s(3, 5)}

def firstGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet (firstEdges : Set (Sym2 (Fin 6)))

instance firstGraph_decidableAdj : DecidableRel firstGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (s(u, v) ∈ firstEdges ∧ u ≠ v))

/-- Rows are the six vertices, then the edges listed in `firstEnds`.
Columns are the six possible landmark vertices. -/
def firstMatrix : Fin 11 → Fin 6 → Nat := ![
  ![0, 2, 4, 2, 3, 1],
  ![2, 0, 4, 2, 3, 1],
  ![4, 4, 0, 2, 1, 3],
  ![2, 2, 2, 0, 1, 1],
  ![3, 3, 1, 1, 0, 2],
  ![1, 1, 3, 1, 2, 0],
  ![0, 1, 3, 1, 2, 0],
  ![1, 0, 3, 1, 2, 0],
  ![3, 3, 0, 1, 0, 2],
  ![2, 2, 1, 0, 0, 1],
  ![1, 1, 2, 0, 1, 0]]

instance firstMatrix_vertex_decidable :
    DecidablePred (vertexMatrixResolves (n := 6) (m := 5) firstMatrix) :=
  vertexMatrixResolves_decidable (n := 6) (m := 5) firstMatrix

/-- Every entry is certified against the stated graph, including all edge rows. -/
theorem first_certificate : DistanceMatrixCertificate firstGraph firstEnds firstMatrix := by
  constructor <;> decide +kernel

/-- Bit `i` records whether vertex `i` is a landmark. -/
def firstClaimedMasks : Finset Nat := {3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63}

def firstClaimedSubsets : Finset (Finset (Fin 6)) :=
  firstClaimedMasks.image (subsetOfMask 6)

theorem first_claimed_masks_bounded :
    ∀ mask ∈ firstClaimedMasks, mask < 2^6 := by decide +kernel

private theorem first_matrix_claims_checked :
    ∀ S ∈ (Finset.univ : Finset (Fin 6)).powerset,
      vertexMatrixResolves (m := 5) firstMatrix S ↔ S ∈ firstClaimedSubsets := by
  decide +kernel

/-- This verifies completeness as well as correctness of the supplied list. -/
theorem first_matrix_resolving_iff_claimed (S : Finset (Fin 6)) :
    vertexMatrixResolves (m := 5) firstMatrix S ↔ S ∈ firstClaimedSubsets :=
  first_matrix_claims_checked S (Finset.mem_powerset.mpr (Finset.subset_univ S))

def firstNonResolvingProfile : Fin 7 → Nat := ![1, 6, 8, 4, 1, 0, 0]

theorem first_matrix_profile : ∀ k : Fin 7,
    nonResolvingCount (Fin 6) (vertexMatrixResolves (m := 5) firstMatrix) k.val =
      firstNonResolvingProfile k := by decide +kernel

/-- Edge labels in the order of the final matrix rows. -/
def secondEnds : Fin 7 → Fin 6 × Fin 6 := ![(0, 5), (1, 4), (1, 5), (2, 3), (2, 5), (3, 4), (4, 5)]

def secondEdges : Finset (Sym2 (Fin 6)) := {s(0, 5), s(1, 4), s(1, 5), s(2, 3), s(2, 5), s(3, 4), s(4, 5)}

def secondGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet (secondEdges : Set (Sym2 (Fin 6)))

instance secondGraph_decidableAdj : DecidableRel secondGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (s(u, v) ∈ secondEdges ∧ u ≠ v))

/-- Rows are the six vertices, then the edges listed in `secondEnds`.
Columns are the six possible landmark vertices. -/
def secondMatrix : Fin 13 → Fin 6 → Nat := ![
  ![0, 2, 2, 3, 2, 1],
  ![2, 0, 2, 2, 1, 1],
  ![2, 2, 0, 1, 2, 1],
  ![3, 2, 1, 0, 1, 2],
  ![2, 1, 2, 1, 0, 1],
  ![1, 1, 1, 2, 1, 0],
  ![0, 1, 1, 2, 1, 0],
  ![2, 0, 2, 1, 0, 1],
  ![1, 0, 1, 2, 1, 0],
  ![2, 2, 0, 0, 1, 1],
  ![1, 1, 0, 1, 1, 0],
  ![2, 1, 1, 0, 0, 1],
  ![1, 1, 1, 1, 0, 0]]

instance secondMatrix_vertex_decidable :
    DecidablePred (vertexMatrixResolves (n := 6) (m := 7) secondMatrix) :=
  vertexMatrixResolves_decidable (n := 6) (m := 7) secondMatrix

/-- Every entry is certified against the stated graph, including all edge rows. -/
theorem second_certificate : DistanceMatrixCertificate secondGraph secondEnds secondMatrix := by
  constructor <;> decide +kernel

/-- Bit `i` records whether vertex `i` is a landmark. -/
def secondClaimedMasks : Finset Nat := {3, 6, 7, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 35, 38, 39, 42, 43, 44, 45, 46, 47, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63}

def secondClaimedSubsets : Finset (Finset (Fin 6)) :=
  secondClaimedMasks.image (subsetOfMask 6)

theorem second_claimed_masks_bounded :
    ∀ mask ∈ secondClaimedMasks, mask < 2^6 := by decide +kernel

private theorem second_matrix_claims_checked :
    ∀ S ∈ (Finset.univ : Finset (Fin 6)).powerset,
      vertexMatrixResolves (m := 7) secondMatrix S ↔ S ∈ secondClaimedSubsets := by
  decide +kernel

/-- This verifies completeness as well as correctness of the supplied list. -/
theorem second_matrix_resolving_iff_claimed (S : Finset (Fin 6)) :
    vertexMatrixResolves (m := 7) secondMatrix S ↔ S ∈ secondClaimedSubsets :=
  second_matrix_claims_checked S (Finset.mem_powerset.mpr (Finset.subset_univ S))

def secondNonResolvingProfile : Fin 7 → Nat := ![1, 6, 10, 3, 0, 0, 0]

theorem second_matrix_profile : ∀ k : Fin 7,
    nonResolvingCount (Fin 6) (vertexMatrixResolves (m := 7) secondMatrix) k.val =
      secondNonResolvingProfile k := by decide +kernel

attribute [local instance] Classical.propDecidable

private theorem nonResolvingCount_congr
    {n : Nat} {A B : Finset (Fin n) → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ S, A S ↔ B S) (k : Nat) :
    nonResolvingCount (Fin n) A k = nonResolvingCount (Fin n) B k := by
  apply Nat.le_antisymm
  · exact nonResolvingCount_antitone (fun S hS => (h S).mpr hS) k
  · exact nonResolvingCount_antitone (fun S hS => (h S).mp hS) k

theorem firstGraph_resolving_iff_claimed (S : Finset (Fin 6)) :
    (vertexSystem firstGraph).Resolving S ↔ S ∈ firstClaimedSubsets :=
  (certified_vertex_resolving_iff first_certificate S).trans
    (first_matrix_resolving_iff_claimed S)

theorem secondGraph_resolving_iff_claimed (S : Finset (Fin 6)) :
    (vertexSystem secondGraph).Resolving S ↔ S ∈ secondClaimedSubsets :=
  (certified_vertex_resolving_iff second_certificate S).trans
    (second_matrix_resolving_iff_claimed S)

/-- The first displayed profile in Example 3.4, for the actual graph. -/
theorem firstGraph_profile (k : Fin 7) :
    nonResolvingCount (Fin 6) (vertexSystem firstGraph).Resolving k.val =
      firstNonResolvingProfile k := by
  rw [nonResolvingCount_congr (fun S => certified_vertex_resolving_iff first_certificate S)]
  exact first_matrix_profile k

/-- The second displayed profile in Example 3.4, for the actual graph. -/
theorem secondGraph_profile (k : Fin 7) :
    nonResolvingCount (Fin 6) (vertexSystem secondGraph).Resolving k.val =
      secondNonResolvingProfile k := by
  rw [nonResolvingCount_congr (fun S => certified_vertex_resolving_iff second_certificate S)]
  exact second_matrix_profile k

theorem firstGraph_pdim :
    pdimClosedForm (Fin 6) (vertexSystem firstGraph).Resolving = 18 / 5 := by
  rw [pdimClosedForm_congr (fun S => certified_vertex_resolving_iff first_certificate S)]
  decide +kernel

theorem secondGraph_pdim :
    pdimClosedForm (Fin 6) (vertexSystem secondGraph).Resolving = 7 / 2 := by
  rw [pdimClosedForm_congr (fun S => certified_vertex_resolving_iff second_certificate S)]
  decide +kernel

theorem firstGraph_withoutReplacement : vertexWithoutReplacementValue firstGraph = 14 / 5 := by
  unfold vertexWithoutReplacementValue withoutReplacementSum
  simp_rw [nonResolvingCount_congr (fun S => certified_vertex_resolving_iff first_certificate S)]
  decide +kernel

theorem secondGraph_withoutReplacement :
    vertexWithoutReplacementValue secondGraph = 169 / 60 := by
  unfold vertexWithoutReplacementValue withoutReplacementSum
  simp_rw [nonResolvingCount_congr (fun S => certified_vertex_resolving_iff second_certificate S)]
  decide +kernel

/-- Reversing the sampling convention reverses the ordering of the two graphs. -/
theorem sampling_order_reversal :
    vertexWithoutReplacementValue firstGraph < vertexWithoutReplacementValue secondGraph ∧
      pdimClosedForm (Fin 6) (vertexSystem secondGraph).Resolving <
        pdimClosedForm (Fin 6) (vertexSystem firstGraph).Resolving := by
  rw [firstGraph_withoutReplacement, secondGraph_withoutReplacement,
    firstGraph_pdim, secondGraph_pdim]
  norm_num

end ProbMetricDimProof.Graph.MatrixReversalExample
