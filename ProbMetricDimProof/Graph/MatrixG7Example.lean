import ProbMetricDimProof.Graph.DistanceMatrix
import ProbMetricDimProof.PDim.PolynomialFormula
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Certified mixed-distance matrices for the seven-vertex profile comparison

The complete matrices, endpoint lists, and resolving-subset masks are literal
finite data. Kernel-checked certificates identify the matrices with distances
in the stated graphs before any resolving-set or profile calculation is used.
The first seven rows are vertices; the remaining rows follow the edge order.
-/

namespace ProbMetricDimProof.Graph.MatrixG7Example

open SimpleGraph Polynomial
attribute [local instance] Classical.propDecidable

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def g7Ends : Fin 9 → Fin 7 × Fin 7 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (6, 0), (6, 2), (6, 4)]

def c7Ends : Fin 7 → Fin 7 × Fin 7 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0)]

def g7Graph : SimpleGraph (Fin 7) :=
  SimpleGraph.fromEdgeSet (↑((Finset.univ : Finset (Fin 9)).image
    (fun e => s((g7Ends e).1, (g7Ends e).2))) : Set (Sym2 (Fin 7)))

instance g7Graph_decidable : DecidableRel g7Graph.Adj := by
  dsimp only [g7Graph]
  infer_instance

/-- Full object-by-landmark matrix: seven vertex rows, then 9 edge rows. -/
def g7Matrix : Fin 16 → Fin 7 → Nat :=
  ![
    ![0, 1, 2, 3, 2, 1, 1],
    ![1, 0, 1, 2, 3, 2, 2],
    ![2, 1, 0, 1, 2, 3, 1],
    ![3, 2, 1, 0, 1, 2, 2],
    ![2, 3, 2, 1, 0, 1, 1],
    ![1, 2, 3, 2, 1, 0, 2],
    ![1, 2, 1, 2, 1, 2, 0],
    ![0, 0, 1, 2, 2, 1, 1],
    ![1, 0, 0, 1, 2, 2, 1],
    ![2, 1, 0, 0, 1, 2, 1],
    ![2, 2, 1, 0, 0, 1, 1],
    ![1, 2, 2, 1, 0, 0, 1],
    ![0, 1, 2, 2, 1, 0, 1],
    ![0, 1, 1, 2, 1, 1, 0],
    ![1, 1, 0, 1, 1, 2, 0],
    ![1, 2, 1, 1, 0, 1, 0]]

instance g7Matrix_decidable : DecidablePred (matrixResolves (n := 7) (m := 9) g7Matrix) :=
  matrixResolves_decidable (n := 7) (m := 9) g7Matrix

/-- These masks assert the complete mixed resolving family, not just examples. -/
def g7ClaimedMasks : Finset Nat :=
  {15, 21, 23, 29, 30, 31, 39, 42, 43, 46, 47, 51,
    53, 55, 57, 58, 59, 60, 61, 62, 63, 74, 75, 77,
    78, 79, 83, 85, 86, 87, 89, 90, 91, 93, 94, 95,
    98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110,
    111, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124,
    125, 126, 127}

def g7ClaimedSubsets : Finset (Finset (Fin 7)) :=
  g7ClaimedMasks.image (subsetOfMask 7)

def g7ClaimedFamily (S : Finset (Fin 7)) : Prop := S ∈ g7ClaimedSubsets

instance g7ClaimedFamily_decidable : DecidablePred g7ClaimedFamily := fun S =>
  inferInstanceAs (Decidable (S ∈ g7ClaimedSubsets))

/-- Every matrix entry is certified against the actual graph and edge list. -/
theorem g7Certificate : DistanceMatrixCertificate g7Graph g7Ends g7Matrix := by
  constructor <;> decide +kernel

theorem g7Matrix_claims : ∀ S : Finset (Fin 7),
    matrixResolves (m := 9) g7Matrix S ↔ g7ClaimedFamily S := by
  have hfinite : ∀ S ∈ ((Finset.univ : Finset (Fin 7)).powerset),
      matrixResolves (m := 9) g7Matrix S ↔ g7ClaimedFamily S := by
    decide +kernel
  intro S
  exact hfinite S (Finset.mem_powerset.mpr (Finset.subset_univ S))

theorem g7mixed_resolving_iff_claimed (S : Finset (Fin 7)) :
    MixedResolving g7Graph S ↔ g7ClaimedFamily S :=
  (certified_mixed_resolving_iff g7Certificate S).trans (g7Matrix_claims S)

def c7Graph : SimpleGraph (Fin 7) :=
  SimpleGraph.fromEdgeSet (↑((Finset.univ : Finset (Fin 7)).image
    (fun e => s((c7Ends e).1, (c7Ends e).2))) : Set (Sym2 (Fin 7)))

instance c7Graph_decidable : DecidableRel c7Graph.Adj := by
  dsimp only [c7Graph]
  infer_instance

/-- Full object-by-landmark matrix: seven vertex rows, then 7 edge rows. -/
def c7Matrix : Fin 14 → Fin 7 → Nat :=
  ![
    ![0, 1, 2, 3, 3, 2, 1],
    ![1, 0, 1, 2, 3, 3, 2],
    ![2, 1, 0, 1, 2, 3, 3],
    ![3, 2, 1, 0, 1, 2, 3],
    ![3, 3, 2, 1, 0, 1, 2],
    ![2, 3, 3, 2, 1, 0, 1],
    ![1, 2, 3, 3, 2, 1, 0],
    ![0, 0, 1, 2, 3, 2, 1],
    ![1, 0, 0, 1, 2, 3, 2],
    ![2, 1, 0, 0, 1, 2, 3],
    ![3, 2, 1, 0, 0, 1, 2],
    ![2, 3, 2, 1, 0, 0, 1],
    ![1, 2, 3, 2, 1, 0, 0],
    ![0, 1, 2, 3, 2, 1, 0]]

instance c7Matrix_decidable : DecidablePred (matrixResolves (n := 7) (m := 7) c7Matrix) :=
  matrixResolves_decidable (n := 7) (m := 7) c7Matrix

/-- These masks assert the complete mixed resolving family, not just examples. -/
def c7ClaimedMasks : Finset Nat :=
  {19, 21, 23, 25, 27, 29, 31, 37, 38, 39, 41, 42,
    43, 45, 46, 47, 50, 51, 53, 54, 55, 57, 58, 59,
    61, 62, 63, 73, 74, 75, 76, 77, 78, 79, 82, 83,
    84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 100,
    101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 114, 115,
    116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127}

def c7ClaimedSubsets : Finset (Finset (Fin 7)) :=
  c7ClaimedMasks.image (subsetOfMask 7)

def c7ClaimedFamily (S : Finset (Fin 7)) : Prop := S ∈ c7ClaimedSubsets

instance c7ClaimedFamily_decidable : DecidablePred c7ClaimedFamily := fun S =>
  inferInstanceAs (Decidable (S ∈ c7ClaimedSubsets))

/-- Every matrix entry is certified against the actual graph and edge list. -/
theorem c7Certificate : DistanceMatrixCertificate c7Graph c7Ends c7Matrix := by
  constructor <;> decide +kernel

theorem c7Matrix_claims : ∀ S : Finset (Fin 7),
    matrixResolves (m := 7) c7Matrix S ↔ c7ClaimedFamily S := by
  have hfinite : ∀ S ∈ ((Finset.univ : Finset (Fin 7)).powerset),
      matrixResolves (m := 7) c7Matrix S ↔ c7ClaimedFamily S := by
    decide +kernel
  intro S
  exact hfinite S (Finset.mem_powerset.mpr (Finset.subset_univ S))

theorem c7mixed_resolving_iff_claimed (S : Finset (Fin 7)) :
    MixedResolving c7Graph S ↔ c7ClaimedFamily S :=
  (certified_mixed_resolving_iff c7Certificate S).trans (c7Matrix_claims S)


private theorem count_above_order (A : Finset (Fin 7) → Prop) [DecidablePred A]
    {k : Nat} (hk : 7 < k) : resolvingCount (Fin 7) A k = 0 := by
  unfold resolvingCount
  rw [Finset.powersetCard_eq_empty.mpr (by simpa using hk)]
  simp

/-- The finite certificates recover the precise profiles displayed in Section 7. -/
theorem g7Claimed_profile : ∀ k : Fin 8,
    resolvingCount (Fin 7) g7ClaimedFamily k.val = ![0, 0, 0, 5, 29, 21, 7, 1] k := by
  decide +kernel

theorem c7Claimed_profile : ∀ k : Fin 8,
    resolvingCount (Fin 7) c7ClaimedFamily k.val = ![0, 0, 0, 14, 28, 21, 7, 1] k := by
  decide +kernel

private theorem g7Claimed_polynomial : resolvingPolynomial (Fin 7) g7ClaimedFamily =
    5 * X^3 + 29 * X^4 + 21 * X^5 + 7 * X^6 + (X : Polynomial Int)^7 := by
  ext k
  rw [coeff_resolvingPolynomial]
  by_cases hk : k < 8
  · have hp := g7Claimed_profile ⟨k, hk⟩
    interval_cases k <;>
      norm_num [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow] at hp ⊢
    all_goals exact_mod_cast hp
  · rw [count_above_order _ (by omega)]
    simp [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow,
      show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega,
      show k ≠ 6 by omega, show k ≠ 7 by omega]

private theorem c7Claimed_polynomial : resolvingPolynomial (Fin 7) c7ClaimedFamily =
    14 * X^3 + 28 * X^4 + 21 * X^5 + 7 * X^6 + (X : Polynomial Int)^7 := by
  ext k
  rw [coeff_resolvingPolynomial]
  by_cases hk : k < 8
  · have hp := c7Claimed_profile ⟨k, hk⟩
    interval_cases k <;>
      norm_num [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow] at hp ⊢
    all_goals exact_mod_cast hp
  · rw [count_above_order _ (by omega)]
    simp [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow,
      show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega,
      show k ≠ 6 by omega, show k ≠ 7 by omega]

theorem g7Graph_polynomial : mixedResolvingPolynomial g7Graph =
    5 * X^3 + 29 * X^4 + 21 * X^5 + 7 * X^6 + (X : Polynomial Int)^7 := by
  change resolvingPolynomial (Fin 7) (MixedResolving g7Graph) = _
  exact (resolvingPolynomial_congr g7mixed_resolving_iff_claimed).trans g7Claimed_polynomial

theorem c7Graph_polynomial : mixedResolvingPolynomial c7Graph =
    14 * X^3 + 28 * X^4 + 21 * X^5 + 7 * X^6 + (X : Polynomial Int)^7 := by
  change resolvingPolynomial (Fin 7) (MixedResolving c7Graph) = _
  exact (resolvingPolynomial_congr c7mixed_resolving_iff_claimed).trans c7Claimed_polynomial

theorem g7Graph_pdim : mixedPDimClosedForm g7Graph = 82 / 15 := by
  change pdimClosedForm (Fin 7) (MixedResolving g7Graph) = _
  calc
    pdimClosedForm (Fin 7) (MixedResolving g7Graph) =
        pdimClosedForm (Fin 7) g7ClaimedFamily := pdimClosedForm_congr g7mixed_resolving_iff_claimed
    _ = _ := by
      rw [pdimClosedForm_eq_harmonic_sub_functional, g7Claimed_polynomial]
      norm_num [couponPolynomialFunctional, couponSum, couponWeight, harmonic,
        Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow,
        Finset.sum_range_succ, Nat.choose]

theorem c7Graph_pdim : mixedPDimClosedForm c7Graph = 61 / 12 := by
  change pdimClosedForm (Fin 7) (MixedResolving c7Graph) = _
  calc
    pdimClosedForm (Fin 7) (MixedResolving c7Graph) =
        pdimClosedForm (Fin 7) c7ClaimedFamily := pdimClosedForm_congr c7mixed_resolving_iff_claimed
    _ = _ := by
      rw [pdimClosedForm_eq_harmonic_sub_functional, c7Claimed_polynomial]
      norm_num [couponPolynomialFunctional, couponSum, couponWeight, harmonic,
        Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow,
        Finset.sum_range_succ, Nat.choose]

theorem mixed_expectation_difference : mixedPDimClosedForm g7Graph - mixedPDimClosedForm c7Graph = 23 / 60 := by
  rw [g7Graph_pdim, c7Graph_pdim]
  norm_num

theorem c7Graph_eq_cycleGraph : c7Graph = SimpleGraph.cycleGraph 7 := by
  have hadj : ∀ u v : Fin 7, c7Graph.Adj u v ↔ (SimpleGraph.cycleGraph 7).Adj u v := by
    decide +kernel
  apply SimpleGraph.ext
  funext u v
  exact propext (hadj u v)

theorem mixed_expectation_difference_cycleGraph :
    mixedPDimClosedForm g7Graph - mixedPDimClosedForm (SimpleGraph.cycleGraph 7) = 23 / 60 := by
  rw [← c7Graph_eq_cycleGraph]
  exact mixed_expectation_difference

theorem g7Graph_more_resolving_four_sets :
    resolvingCount (Fin 7) (MixedResolving c7Graph) 4 <
      resolvingCount (Fin 7) (MixedResolving g7Graph) 4 := by
  rw [resolvingCount_congr c7mixed_resolving_iff_claimed,
    resolvingCount_congr g7mixed_resolving_iff_claimed]
  decide +kernel

theorem g7Graph_fewer_resolving_triples :
    resolvingCount (Fin 7) (MixedResolving g7Graph) 3 <
      resolvingCount (Fin 7) (MixedResolving c7Graph) 3 := by
  rw [resolvingCount_congr c7mixed_resolving_iff_claimed,
    resolvingCount_congr g7mixed_resolving_iff_claimed]
  decide +kernel

end ProbMetricDimProof.Graph.MatrixG7Example
