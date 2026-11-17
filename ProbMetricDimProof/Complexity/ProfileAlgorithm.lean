import ProbMetricDimProof.Complexity.ProfileRecovery
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose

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

/-- A concrete rectangular table for the reciprocal-binomial matrix. -/
def requiredBlockTable (M m₀ : Nat) : RatTable :=
  ⟨M, M, (List.range M).map fun j => (List.range M).map fun k =>
    1 / (Nat.choose (m₀ + j + M - 1) (m₀ + j + k) : Rat)⟩

theorem requiredBlockTable_toMatrix (M m₀ : Nat) :
    (requiredBlockTable M m₀).toMatrix = requiredBlockMatrix M m₀ := by
  ext j k
  simp [RatTable.toMatrix, RatTable.entry, requiredBlockTable, requiredBlockMatrix]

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

/-- Execute fraction-free rational elimination. Malformed query lists are totalized. -/
def solveRequiredProfile (M m₀ : Nat) (values : List Rat) : List Rat :=
  (ratSolve ⟨requiredBlockTable M m₀, values⟩).solution.getD []

theorem solveRequiredProfile_eq (M m₀ : Nat) (a : Nat → Rat) :
    solveRequiredProfile M m₀
        (List.ofFn fun j : Fin M => ∑ k ∈ Finset.range M,
          a k / (Nat.choose (m₀ + j.val + M - 1) (m₀ + j.val + k) : Rat)) =
      List.ofFn (fun k : Fin M => a k.val) := by
  unfold solveRequiredProfile
  rw [ratSolve_eq_some_of_injective _ _ (fun k => a k.val)]
  · rfl
  · rw [requiredBlockTable_toMatrix]
    exact requiredBlockMatrix_injective M m₀
  · rw [requiredBlockTable_toMatrix]
    funext j
    change (requiredBlockMatrix M m₀ *ᵥ fun k => a k.val) (show Fin M from j) = _
    rw [requiredBlockMatrix_mulVec]
    simp [show j.val < M from j.isLt]

/-- Unary dimensions and binary rational query values. -/
abbrev profileInputEncoding := encPair (encPair encUnary encUnary) (encList encRat)

@[fun_prop]
theorem polyTime_ratNatCast :
    ComputableInPolyTime (fun n : Nat => (n : Rat)) encNat encRat := by
  have h : ComputableInPolyTime (fun n : Nat => ((n : Int) : Rat)) encNat encRat := by
    fun_prop
  simpa using h

@[fun_prop]
theorem polyTime_requiredBlockTable :
    ComputableInPolyTime (fun p : Nat × Nat => requiredBlockTable p.1 p.2)
      (encPair encUnary encUnary) RatTable.enc := by
  unfold requiredBlockTable
  fun_prop

/-- Machine-based polynomial-time recovery, using CSLib's exact rational solver. -/
@[fun_prop]
theorem polyTime_solveRequiredProfile :
    ComputableInPolyTime (fun p : (Nat × Nat) × List Rat =>
      solveRequiredProfile p.1.1 p.1.2 p.2) profileInputEncoding (encList encRat) := by
  unfold solveRequiredProfile profileInputEncoding
  fun_prop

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
