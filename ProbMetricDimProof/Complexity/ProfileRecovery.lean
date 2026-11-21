import ProbMetricDimProof.Complexity.RequiredBlock
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin

/-!
# Query matrices for required-block profiles

The reciprocal-binomial matrix of `M` required-block queries at sizes
`base, base + step, …` is injective, so the query vector determines every profile
entry. `Complexity.ProfileAlgorithm` solves the system in polynomial time using
CSLib's verified Bareiss solver.
-/

namespace ProbMetricDimProof

open scoped BigOperators Matrix

def strideRequiredMatrix (M base step : Nat) : Matrix (Fin M) (Fin M) Rat :=
  requiredMatrixAt fun j => base + step * j.val

theorem strideRequiredMatrix_mulVec (M base step : Nat) (a : Nat → Rat) (j : Fin M) :
    (strideRequiredMatrix M base step *ᵥ (fun k => a k.val)) j =
      ∑ k ∈ Finset.range M, a k /
        (Nat.choose (base + step * j.val + M - 1) (base + step * j.val + k) : Rat) :=
  requiredMatrixAt_mulVec (fun i : Fin M => base + step * i.val) a j

theorem strideRequiredMatrix_injective (M base step : Nat) (hs : 0 < step) :
    Function.Injective (strideRequiredMatrix M base step).mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  apply requiredMatrixAt_det_ne_zero
  intro i j hij
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel hij))

end ProbMetricDimProof
