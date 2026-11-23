import ProbMetricDimProof.Complexity.OracleReduction
import ProbMetricDimProof.AxiomAudit

open ProbMetricDimProof ProbMetricDimProof.Hardness

#assert_standard_axioms resolvingCount_coverConstraint_copies
#assert_standard_axioms cellConflictAdj_correct
#assert_standard_axioms conflictCover_iff
#assert_standard_axioms card_conflictCovers_eq_permanent
#assert_standard_axioms permanent_eq_conflictProfile
#assert_standard_axioms decodePermanent_eq
#assert_standard_axioms polyTime_decodePermanent
#assert_standard_axioms solveRequiredProfile_eq
#assert_standard_axioms polyTime_solveRequiredProfile
#assert_standard_axioms rationalSum_eq_sum
#assert_standard_axioms polyTime_rationalSum
#assert_standard_axioms recoverCoverProfile_eq
#assert_standard_axioms polyTime_recoverCoverProfile
#assert_standard_axioms canonicalQueryCode
#assert_standard_axioms rawGadgetAdj_correct
#assert_standard_axioms gadgetQueryIso
#assert_standard_axioms scaledAdjacencyPdim_gadget
#assert_standard_axioms recoverCoverProfile_gadgetAnswers
#assert_standard_axioms permanentReduction_correct
#assert_standard_axioms polyTime_permanentQueries
#assert_standard_axioms polyTime_permanentDecode
#assert_standard_axioms permanent_connected_polyTimeOracleProgram

-- Empty profiles, signed rational arithmetic, and a nontrivial linear solve.
example : solveRequiredProfile 0 2 [] = [] := by decide +kernel
example : rationalSum [(1 / 2 : Rat), -(3 / 4), 5 / 6] = 7 / 12 := by decide +kernel
example : solveRequiredProfile 2 3 [33 / 4, 8] = [5, 7] := by decide +kernel

-- The cells (0,0), (0,1), (1,0) conflict in a row and in a column; they get two copies each.
example : (permanentCoverInput [[true, true], [true, false]]).v = 3 ∧
    (permanentCoverInput [[true, true], [true, false]]).src = [0, 0] ∧
    (permanentCoverInput [[true, true], [true, false]]).dst = [1, 2] := by
  decide +kernel
example : permanentCopies [[true, true], [true, false]] = 2 := by decide +kernel
example : (permanentQueries [[true, true], [true, false]]).map List.length = [7] := by
  decide +kernel

-- Degenerate shapes need no profile: the empty matrix and fewer true cells than rows.
example (profile : List Rat) : decodePermanent [] profile = 1 := by
  simp [decodePermanent, trueCells]
example (profile : List Rat) : decodePermanent [[false]] profile = 0 := by
  simp [decodePermanent, trueCells]
-- One true cell in two rows: no permutation, although the level-0 profile entry would be 1.
example (profile : List Rat) : decodePermanent [[true, false], [false, false]] profile = 0 := by
  have h : (trueCells [[true, false], [false, false]]).length = 1 := by decide
  simp [decodePermanent, h]
example : Cslib.Complexity.ZeroOnePermanent [[true, false], [false, false]] = 0 :=
  permanent_eq_zero_of_lt [[true, false], [false, false]] (by decide)

/-- The exact scaled vertex-gadget answer at landmark offset `j`, from the closed form. -/
private def gadgetAnswer (profile : List Nat) (M m₀ j : Nat) : Nat :=
  let K := m₀ + j + M
  let deficit := rationalSum ((List.range M).map fun k =>
    (profile.getD k 0 : Rat) / (Nat.choose (K - 1) (m₀ + j + k) : Rat))
  let mean := ((2 * K + 1 : Nat) : Rat) / ((2 * K : Nat) : Rat) *
    ((K : Rat) * harmonicAlgorithm K - deficit)
  (((2 * K).factorial : Rat) * mean).num.toNat

-- Independent profile data for `[[true, true], [true, false]]`, by brute force over the subsets
-- of its 3 cells and 2 × 2 conflict copies. Level `N - n = 1` is the permanent.
private def threeCellProfile : List Nat := [0, 1, 7, 21, 31, 21, 7]

-- Normalization and the profile solve return the whole profile, at landmark base 12.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
example : recoverCoverProfile 7 12 ((List.range 7).map (gadgetAnswer threeCellProfile 7 12)) =
    threeCellProfile.map (fun a => (a : Rat)) := by
  decide +kernel

-- The complete decoder reads the permanent off the recovered profile.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
example : permanentDecode [[true, true], [true, false]]
    [(List.range 7).map (gadgetAnswer threeCellProfile 7 12)] = 1 := by
  decide +kernel

-- A permutation matrix has no conflicts, so its two cells are free coupons.
set_option maxRecDepth 8192 in
example : permanentDecode [[true, false], [false, true]]
    [(List.range 2).map (gadgetAnswer [1, 2] 2 6)] = 1 := by
  decide +kernel
