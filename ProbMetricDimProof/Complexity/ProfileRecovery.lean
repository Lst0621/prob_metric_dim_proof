import ProbMetricDimProof.Complexity.RequiredBlock
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin

/-!
# An explicit linear decoder for the required-block profile

The reciprocal-binomial matrix of `M` consecutive required-block queries is
invertible. Its inverse recovers every profile entry from the query vector.
This is an algebraic decoder; no polynomial-time claim is made for Mathlib's
adjugate-based matrix inverse. `Complexity.ProfileAlgorithm` supplies a verified
polynomial-time implementation using CSLib's Bareiss solver.
-/

namespace ProbMetricDimProof

open scoped BigOperators Matrix

def strideRequiredMatrix (M base step : Nat) : Matrix (Fin M) (Fin M) Rat :=
  fun j k => 1 / (Nat.choose (base + step * j.val + M - 1) (base + step * j.val + k.val) : Rat)

theorem strideRequiredMatrix_mulVec (M base step : Nat) (a : Nat → Rat) (j : Fin M) :
    (strideRequiredMatrix M base step *ᵥ (fun k => a k.val)) j =
      ∑ k ∈ Finset.range M, a k /
        (Nat.choose (base + step * j.val + M - 1) (base + step * j.val + k) : Rat) := by
  simp only [Matrix.mulVec, dotProduct, strideRequiredMatrix, one_div_mul_eq_div]
  exact Fin.sum_univ_eq_sum_range (fun k : Nat => a k /
    (Nat.choose (base + step * j.val + M - 1) (base + step * j.val + k) : Rat)) M

theorem strideRequiredMatrix_injective (M base step : Nat) (hs : 0 < step) :
    Function.Injective (strideRequiredMatrix M base step).mulVec := by
  intro a b hab
  let a' : Nat → Rat := fun k => if h : k < M then a ⟨k, h⟩ else 0
  let b' : Nat → Rat := fun k => if h : k < M then b ⟨k, h⟩ else 0
  have ha : (fun k : Fin M => a' k.val) = a := by funext k; simp [a', k.isLt]
  have hb : (fun k : Fin M => b' k.val) = b := by funext k; simp [b', k.isLt]
  have hpoint : Function.Injective (fun j : Fin M => base + step * j.val) := by
    intro i j hij
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel hij))
  have hvals : ∀ j : Fin M,
      (∑ k ∈ Finset.range M, a' k /
        (Nat.choose (base + step * j.val + M - 1) (base + step * j.val + k) : Rat)) =
      ∑ k ∈ Finset.range M, b' k /
        (Nat.choose (base + step * j.val + M - 1) (base + step * j.val + k) : Rat) := by
    intro j
    rw [← strideRequiredMatrix_mulVec M base step a' j,
      ← strideRequiredMatrix_mulVec M base step b' j, ha, hb]
    exact congrFun hab j
  have hc := eq_of_requireLeft_sums_eq_points M _ hpoint a' b' hvals
  funext k
  simpa [a', b', k.isLt] using hc k.val k.isLt

/-- The reciprocal-binomial matrix for consecutive query sizes. -/
def requiredBlockMatrix (M m₀ : Nat) : Matrix (Fin M) (Fin M) Rat :=
  strideRequiredMatrix M m₀ 1

theorem requiredBlockMatrix_mulVec (M m₀ : Nat) (a : Nat → Rat) (j : Fin M) :
    (requiredBlockMatrix M m₀ *ᵥ (fun k => a k.val)) j =
      ∑ k ∈ Finset.range M,
        a k / (Nat.choose (m₀ + j.val + M - 1) (m₀ + j.val + k) : Rat) := by
  simpa only [requiredBlockMatrix, Nat.one_mul] using strideRequiredMatrix_mulVec M m₀ 1 a j

theorem requiredBlockMatrix_injective (M m₀ : Nat) :
    Function.Injective (requiredBlockMatrix M m₀).mulVec :=
  strideRequiredMatrix_injective M m₀ 1 Nat.one_pos

theorem requiredBlockMatrix_isUnit_det (M m₀ : Nat) :
    IsUnit (requiredBlockMatrix M m₀).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (requiredBlockMatrix_injective M m₀))

/-- Decode the profile from its `M` consecutive reciprocal-binomial sums. -/
noncomputable def recoverRequiredProfile (M m₀ : Nat) (values : Fin M → Rat) : Fin M → Rat :=
  (requiredBlockMatrix M m₀)⁻¹ *ᵥ values

/-- Correctness of the decoder for every rational profile, including `M = 0`. -/
theorem recoverRequiredProfile_eq (M m₀ : Nat) (a : Nat → Rat) :
    recoverRequiredProfile M m₀
        (fun j => ∑ k ∈ Finset.range M,
          a k / (Nat.choose (m₀ + j.val + M - 1) (m₀ + j.val + k) : Rat)) =
      fun k => a k.val := by
  have hvalues := funext (requiredBlockMatrix_mulVec M m₀ a)
  rw [recoverRequiredProfile, ← hvalues, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (requiredBlockMatrix_isUnit_det M m₀), Matrix.one_mulVec]

end ProbMetricDimProof
