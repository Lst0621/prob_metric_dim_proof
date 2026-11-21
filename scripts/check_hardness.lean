import ProbMetricDimProof.Complexity.OracleReduction

open ProbMetricDimProof ProbMetricDimProof.Hardness

#print axioms resolvingCount_coverConstraint_copies
#print axioms cellConflictAdj_correct
#print axioms conflictCover_iff
#print axioms card_conflictCovers_eq_permanent
#print axioms permanent_eq_conflictProfile
#print axioms decodePermanent_eq
#print axioms polyTime_decodePermanent
#print axioms solveRequiredProfile_eq
#print axioms polyTime_solveRequiredProfile
#print axioms rationalSum_eq_sum
#print axioms polyTime_rationalSum
#print axioms recoverCoverProfile_eq
#print axioms polyTime_recoverCoverProfile
#print axioms canonicalQueryCode
#print axioms rawGadgetAdj_correct
#print axioms gadgetQueryIso
#print axioms scaledAdjacencyPdim_gadget
#print axioms recoverCoverProfile_gadgetAnswers
#print axioms permanentReduction_correct
#print axioms polyTime_permanentQueries
#print axioms polyTime_permanentDecode
#print axioms permanent_connected_polyTimeOracleProgram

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
