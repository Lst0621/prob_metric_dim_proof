import ProbMetricDimProof.Complexity.ProfileRecovery
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose

set_option backward.isDefEq.respectTransparency false

/-!
# Polynomial-time recovery of the required-block profile

CSLib's verified Bareiss solver implements the inverse used in `ProfileRecovery`.
Dimensions are unary and entries and answers are binary rational numbers. The
correctness theorem includes the empty profile and proves the returned list,
rather than merely uniqueness of a possible answer.
-/

namespace ProbMetricDimProof

open Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped Matrix BigOperators
open scoped RatTable LinearSystemInput LinearSolveResult

theorem map_range_eq_ofFn {β : Type*} (n : Nat) (f : Nat → β) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- A verified solver returns the specified solution whenever the matrix is injective. -/
theorem ratSolve_eq_some_of_injective (A : RatTable) (b : List Rat)
    (x : Fin A.numCols → Rat) (hinj : Function.Injective A.toMatrix.mulVec)
    (hx : A.toMatrix *ᵥ x = fun i => b.getD i.val 0) :
    (ratSolve ⟨A, b⟩).solution = some (List.ofFn x) := by
  have hspec := ratSolve_spec ⟨A, b⟩
  cases hs : (ratSolve ⟨A, b⟩).solution with
  | none => exact False.elim ((hspec.2.mp hs) ⟨x, hx⟩)
  | some y =>
    obtain ⟨hlen, hy⟩ := hspec.1 y hs
    have heq := hinj (hy.trans hx.symm)
    have hlist : y = List.ofFn x := by
      apply List.ext_getElem
      · simpa using hlen
      · intro i hi hi'
        have h := congrFun heq ⟨i, by simpa [hlen] using hi⟩
        simpa [List.getD_eq_getElem, hi] using h
    simp [hlist]

def strideRequiredTable (M base step : Nat) : RatTable :=
  ⟨M, M, (List.range M).map fun j => (List.range M).map fun k =>
    1 / (Nat.choose (base + step * j + M - 1) (base + step * j + k) : Rat)⟩

theorem strideRequiredTable_toMatrix (M base step : Nat) :
    (strideRequiredTable M base step).toMatrix = strideRequiredMatrix M base step := by
  ext j k
  simp [strideRequiredTable, strideRequiredMatrix, requiredMatrixAt, RatTable.toMatrix, RatTable.entry]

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
theorem polyTime_ratNatCast :
    ComputableInPolyTime (fun n : Nat => (n : Rat)) encNat encRat := by
  have h : ComputableInPolyTime (fun n : Nat => ((n : Int) : Rat)) encNat encRat := by
    fun_prop
  simpa using h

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

/-- The table for consecutive query sizes. -/
def requiredBlockTable (M m₀ : Nat) : RatTable := strideRequiredTable M m₀ 1

theorem requiredBlockTable_toMatrix (M m₀ : Nat) :
    (requiredBlockTable M m₀).toMatrix = requiredBlockMatrix M m₀ :=
  strideRequiredTable_toMatrix M m₀ 1

/-- Execute fraction-free rational elimination. Malformed query lists are totalized. -/
def solveRequiredProfile (M m₀ : Nat) (values : List Rat) : List Rat :=
  solveStrideRequiredProfile M m₀ 1 values

theorem solveRequiredProfile_eq (M m₀ : Nat) (a : Nat → Rat) :
    solveRequiredProfile M m₀
        (List.ofFn fun j : Fin M => ∑ k ∈ Finset.range M,
          a k / (Nat.choose (m₀ + j.val + M - 1) (m₀ + j.val + k) : Rat)) =
      List.ofFn (fun k : Fin M => a k.val) := by
  simpa only [solveRequiredProfile, Nat.one_mul] using
    solveStrideRequiredProfile_eq M m₀ 1 Nat.one_pos a

/-- Unary dimensions and binary rational query values. -/
abbrev profileInputEncoding := encPair (encPair encUnary encUnary) (encList encRat)

@[fun_prop]
theorem polyTime_requiredBlockTable :
    ComputableInPolyTime (fun p : Nat × Nat => requiredBlockTable p.1 p.2)
      (encPair encUnary encUnary) RatTable.enc := by
  exact polyTime_strideRequiredTable.comp (g := fun p : Nat × Nat => (p, 1))
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))

/-- Machine-based polynomial-time recovery, using CSLib's exact rational solver. -/
@[fun_prop]
theorem polyTime_solveRequiredProfile :
    ComputableInPolyTime (fun p : (Nat × Nat) × List Rat =>
      solveRequiredProfile p.1.1 p.1.2 p.2) profileInputEncoding (encList encRat) := by
  exact polyTime_solveStrideRequiredProfile.comp
    (g := fun p : (Nat × Nat) × List Rat => ((p.1, 1), p.2)) (by unfold profileInputEncoding; fun_prop)

@[fun_prop]
theorem polyTime_solveRequiredProfile' {X : Type} {enc : X ↪ List Bool}
    {M m₀ : X → Nat} {values : X → List Rat}
    (hM : ComputableInPolyTime M enc encUnary)
    (hm₀ : ComputableInPolyTime m₀ enc encUnary)
    (hvalues : ComputableInPolyTime values enc (encList encRat)) :
    ComputableInPolyTime (fun x => solveRequiredProfile (M x) (m₀ x) (values x))
      enc (encList encRat) :=
  polyTime_solveRequiredProfile.comp (g := fun x => ((M x, m₀ x), values x))
    ((hM.prod hm₀).prod hvalues)

end ProbMetricDimProof
