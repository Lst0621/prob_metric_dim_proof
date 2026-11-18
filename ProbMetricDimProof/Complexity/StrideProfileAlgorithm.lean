import ProbMetricDimProof.Complexity.ProfileAlgorithm

set_option backward.isDefEq.respectTransparency false

/-! The existing profile solver also works at any positive arithmetic stride. -/

namespace ProbMetricDimProof

open Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped Matrix BigOperators RatTable LinearSystemInput LinearSolveResult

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

def strideRequiredTable (M base step : Nat) : RatTable :=
  ⟨M, M, (List.range M).map fun j => (List.range M).map fun k =>
    1 / (Nat.choose (base + step * j + M - 1) (base + step * j + k) : Rat)⟩

theorem strideRequiredTable_toMatrix (M base step : Nat) :
    (strideRequiredTable M base step).toMatrix = strideRequiredMatrix M base step := by
  ext j k
  simp [strideRequiredTable, strideRequiredMatrix, RatTable.toMatrix, RatTable.entry]

def solveStrideRequiredProfile (M base step : Nat) (values : List Rat) : List Rat :=
  (ratSolve ⟨strideRequiredTable M base step, values⟩).solution.getD []

theorem solveStrideRequiredProfile_eq (M base step : Nat) (hs : 0 < step) (a : Nat → Rat) :
    solveStrideRequiredProfile M base step
      (List.ofFn fun j : Fin M => ∑ k ∈ Finset.range M,
        a k / (Nat.choose (base + step * j.val + M - 1) (base + step * j.val + k) : Rat)) =
      List.ofFn (fun k : Fin M => a k.val) := by
  unfold solveStrideRequiredProfile
  rw [ratSolve_eq_some_of_injective _ _ (fun k => a k.val)]
  · rfl
  · rw [strideRequiredTable_toMatrix]
    exact strideRequiredMatrix_injective M base step hs
  · rw [strideRequiredTable_toMatrix]
    funext j
    change (strideRequiredMatrix M base step *ᵥ (fun k => a k.val)) (show Fin M from j) = _
    rw [strideRequiredMatrix_mulVec]
    have hj : j.val < M := j.isLt
    simp [hj]

@[fun_prop]
theorem polyTime_strideRequiredTable :
    ComputableInPolyTime (fun p : (Nat × Nat) × Nat => strideRequiredTable p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) RatTable.enc := by
  unfold strideRequiredTable
  fun_prop

@[fun_prop]
theorem polyTime_solveStrideRequiredProfile :
    ComputableInPolyTime
      (fun p : ((Nat × Nat) × Nat) × List Rat => solveStrideRequiredProfile p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encList encRat))
      (encList encRat) := by
  have hm : ComputableInPolyTime
      (fun p : ((Nat × Nat) × Nat) × List Rat => strideRequiredTable p.1.1.1 p.1.1.2 p.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encList encRat)) RatTable.enc :=
    polyTime_strideRequiredTable.comp (ComputableInPolyTime.fst _ _)
  have hz : ComputableInPolyTime
      (fun _ : ((Nat × Nat) × Nat) × List Rat => ([] : List Rat))
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encList encRat))
      (encList encRat) := ComputableInPolyTime.const _
  unfold solveStrideRequiredProfile
  fun_prop

@[fun_prop]
theorem polyTime_solveStrideRequiredProfile' {X : Type} {enc : X ↪ List Bool}
    {M base step : X → Nat} {values : X → List Rat}
    (hM : ComputableInPolyTime M enc encUnary)
    (hb : ComputableInPolyTime base enc encUnary)
    (hs : ComputableInPolyTime step enc encUnary)
    (hv : ComputableInPolyTime values enc (encList encRat)) :
    ComputableInPolyTime (fun x => solveStrideRequiredProfile (M x) (base x) (step x) (values x))
      enc (encList encRat) := polyTime_solveStrideRequiredProfile.comp
    (g := fun x => (((M x, base x), step x), values x)) (((hM.prod hb).prod hs).prod hv)

end ProbMetricDimProof
