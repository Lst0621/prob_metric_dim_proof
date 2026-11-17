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

/-- The square matrix of reciprocal-binomial query weights. -/
def requiredBlockMatrix (M m₀ : Nat) : Matrix (Fin M) (Fin M) Rat :=
  fun j k => 1 / (Nat.choose (m₀ + j.val + M - 1) (m₀ + j.val + k.val) : Rat)

theorem requiredBlockMatrix_mulVec (M m₀ : Nat) (a : Nat → Rat) (j : Fin M) :
    (requiredBlockMatrix M m₀ *ᵥ (fun k => a k.val)) j =
      ∑ k ∈ Finset.range M,
        a k / (Nat.choose (m₀ + j.val + M - 1) (m₀ + j.val + k) : Rat) := by
  simp only [Matrix.mulVec, dotProduct, requiredBlockMatrix, one_div_mul_eq_div]
  exact Fin.sum_univ_eq_sum_range
    (fun k : Nat => a k /
      (Nat.choose (m₀ + j.val + M - 1) (m₀ + j.val + k) : Rat)) M

private def extendProfile {M : Nat} (a : Fin M → Rat) (k : Nat) : Rat :=
  if h : k < M then a ⟨k, h⟩ else 0

private theorem extendProfile_fin {M : Nat} (a : Fin M → Rat) :
    (fun k : Fin M => extendProfile a k.val) = a := by
  funext k
  simp [extendProfile, k.isLt]

theorem requiredBlockMatrix_injective (M m₀ : Nat) :
    Function.Injective (requiredBlockMatrix M m₀).mulVec := by
  intro a b hab
  have hcoeff := eq_of_requireLeft_sums_eq M m₀ (extendProfile a) (extendProfile b) (by
    intro j hj
    have h := congrFun hab ⟨j, hj⟩
    rw [← extendProfile_fin a, ← extendProfile_fin b,
      requiredBlockMatrix_mulVec, requiredBlockMatrix_mulVec] at h
    exact h)
  funext k
  simpa [extendProfile, k.isLt] using hcoeff k.val k.isLt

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
