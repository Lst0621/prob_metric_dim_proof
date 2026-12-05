import ProbMetricDimProof.Complexity.MatrixCellEncoding
import ProbMetricDimProof.Complexity.GraphCoverEncoding

/-!
# The permanent as one entry of a cover-constraint profile

The vertices are the `N` true cells of an `n`-row Boolean matrix, and two distinct cells conflict
when they share a row or a column. Repeat every conflict `r = max(N - n, 0) + 1` times. Below
level `r`, a solution of the repeated-edge cover constraint has no edge coupons, and its vertex
part is a vertex cover. The complement of a vertex cover is a partial matching, so it has at most
`n` cells. When
`n ≤ N`, the solutions at level `N - n` are therefore exactly the complements of the perfect
matchings, and their number is the 0/1 permanent (`permanent_eq_conflictProfile`). When `N < n`
there is no permutation, while the level-`0` entry can be `1`. One example is a `2 × 2` matrix
with one true cell.

The gadget reductions recover this whole profile from graph-pdim answers. `decodePermanent` reads
the entry at level `N - n` when `0 < n ≤ N`, returns `0` when `N < n`, and returns `1` for the empty
matrix, whose recovered profile is empty.
-/

namespace ProbMetricDimProof.Hardness

open Cslib.Complexity Turing.MultiTapeTM
open scoped CoverInput

/-- Two different row-major cell indices share a row or a column of a width-`p.2` table. -/
def matrixCellConflictTest (p : (Nat × Nat) × Nat) : Bool :=
  !(p.1.1 == p.1.2) &&
    ((p.1.1 / p.2 == p.1.2 / p.2) || (p.1.1 % p.2 == p.1.2 % p.2))

/-- Conflict between the true cells listed at positions `u` and `v` of `trueCells A`. -/
def cellConflictAdj (A : List (List Bool)) (u v : Nat) : Bool :=
  matrixCellConflictTest (((trueCells A).getD u 0, (trueCells A).getD v 0), A.length)

/-- The conflict graph of the true cells, as an edge-list input: one vertex per true cell and one
edge per conflicting pair, with no cloning. -/
def permanentCoverInput (A : List (List Bool)) : CoverInput :=
  graphCoverInput (trueCells A).length (cellConflictAdj A)

/-- The conflict graph as an edge list. -/
def conflictEdgeList (A : List (List Bool)) :
    EdgeList (Fin (permanentCoverInput A).v) (Fin (permanentCoverInput A).e) :=
  edgeListOfInput (permanentCoverInput A) (graphCoverInput_valid _ _)

/-- The edge multiplicity `max(N - n, 0) + 1` (natural subtraction), just above the profile level
`N - n` that counts permutations when `n ≤ N`. -/
def permanentCopies (A : List (List Bool)) : Nat := (trueCells A).length - A.length + 1

theorem matrixCellFlat_injective (A : List (List Bool)) :
    Function.Injective (fun x : MatrixCell A => x.val.1.val * A.length + x.val.2.val) := by
  intro x y h
  apply Subtype.ext
  apply finProdFinEquiv.injective
  apply Fin.ext
  simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using h

theorem cellConflictAdj_correct (A : List (List Bool)) (u v : Fin (trueCells A).length) :
    cellConflictAdj A u.val v.val = true ↔
      CellConflict (matrixCellEquiv A u) (matrixCellEquiv A v) := by
  have hu : (trueCells A).getD u.val 0 = (trueCells A)[u.val] := List.getD_eq_getElem _ _ u.isLt
  have hv : (trueCells A).getD v.val 0 = (trueCells A)[v.val] := List.getD_eq_getElem _ _ v.isLt
  have hne : (trueCells A)[u.val] ≠ (trueCells A)[v.val] ↔
      matrixCellEquiv A u ≠ matrixCellEquiv A v := by
    rw [← indexedMatrixCell_flat A u, ← indexedMatrixCell_flat A v]
    exact (matrixCellFlat_injective A).ne_iff
  simp only [cellConflictAdj, matrixCellConflictTest, hu, hv, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
  rw [CellConflict, hne]
  simp only [matrixCellEquiv_apply, ← indexedMatrixCell_row, ← indexedMatrixCell_column,
    Fin.val_inj]

/-- A vertex cover of the conflict graph is the complement of a partial matching. -/
theorem conflictCover_iff (A : List (List Bool)) (X : Finset (Fin (trueCells A).length)) :
    (conflictEdgeList A).IsVertexCover X ↔
      IsPartialMatching (Xᶜ.map (matrixCellEquiv A).toEmbedding) := by
  refine (graphCoverInput_covers_iff (trueCells A).length (cellConflictAdj A) X).trans ?_
  rw [partialMatching_iff_no_conflicts, ← graphIndependent_map_iff _ _ (matrixCellEquiv A)
    CellConflict (fun _ _ h => cellConflict_symm h) cellConflict_irrefl
    (cellConflictAdj_correct A)]
  simp only [GraphIndependent, Finset.mem_compl, not_and_or, not_not]

/-- No vertex cover is smaller than `N - n`. -/
theorem card_conflictCover_ge (A : List (List Bool)) (X : Finset (Fin (trueCells A).length))
    (hX : (conflictEdgeList A).IsVertexCover X) : (trueCells A).length - A.length ≤ X.card := by
  have h := partialMatching_card_le _ ((conflictCover_iff A X).mp hX)
  rw [Finset.card_map, Finset.card_compl, Fintype.card_fin] at h
  omega

/-- The vertex covers of size `N - n` are the complements of the perfect matchings. -/
theorem card_conflictCovers_eq_permanent (A : List (List Bool))
    (hn : A.length ≤ (trueCells A).length) :
    ((Finset.univ : Finset (Finset (Fin (trueCells A).length))).filter fun X =>
        (conflictEdgeList A).IsVertexCover X ∧ X.card = (trueCells A).length - A.length).card =
      ZeroOnePermanent A := by
  have hv : (permanentCoverInput A).v = (trueCells A).length := rfl
  rw [← sizedPartialMatchingCount_eq_permanent, sizedSubsetCount]
  calc _ = ((Finset.univ : Finset (Finset (Fin (trueCells A).length))).filter fun W =>
        IsPartialMatching (W.map (matrixCellEquiv A).toEmbedding) ∧ W.card = A.length).card := by
        apply Finset.card_nbij' (fun X => Xᶜ) (fun W => Wᶜ)
        · intro X hX
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
          rw [Finset.card_compl, Fintype.card_fin]
          exact ⟨(conflictCover_iff A X).mp hX.1, by omega⟩
        · intro W hW
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
          rw [conflictCover_iff, compl_compl, Finset.card_compl, Fintype.card_fin]
          exact ⟨hW.1, by omega⟩
        · intro X _
          exact compl_compl X
        · intro W _
          exact compl_compl W
    _ = _ := card_filter_finset_equiv (matrixCellEquiv A) _ _ (fun W => by rw [Finset.card_map])

/-- **The permanent is the level-`(N - n)` profile entry** of the repeated conflict constraint. -/
theorem permanent_eq_conflictProfile (A : List (List Bool))
    (hn : A.length ≤ (trueCells A).length) :
    resolvingCount (Fin (permanentCoverInput A).v ⊕
        (Fin (permanentCoverInput A).e × Fin (permanentCopies A)))
      (coverConstraint ((conflictEdgeList A).copies (permanentCopies A)))
      ((trueCells A).length - A.length) = ZeroOnePermanent A := by
  exact (resolvingCount_coverConstraint_copies (conflictEdgeList A)
    (by unfold permanentCopies; omega) (card_conflictCover_ge A)).trans
      (card_conflictCovers_eq_permanent A hn)

/-- Fewer true cells than rows leave no permutation. -/
theorem permanent_eq_zero_of_lt (A : List (List Bool)) (h : (trueCells A).length < A.length) :
    ZeroOnePermanent A = 0 := by
  rw [← sizedPartialMatchingCount_eq_permanent, sizedSubsetCount, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  rintro I - ⟨-, hI⟩
  have := Finset.card_le_univ I
  rw [← length_trueCells_eq_card] at this
  omega

/-- Read the permanent from a recovered profile. The entry at level `N - n` is used only when
`0 < n ≤ N`; fewer true cells than rows give `0`, and the empty matrix gives `1`. -/
def decodePermanent (A : List (List Bool)) (profile : List Rat) : Nat :=
  if (trueCells A).length < A.length then 0
  else if A.length = 0 then 1
  else (profile.getD ((trueCells A).length - A.length) 0).num.toNat

/-- The decoder is correct whenever it is given the actual profile of the conflict constraint. -/
theorem decodePermanent_eq (A : List (List Bool)) (profile : List Rat)
    (h : profile = (List.range ((permanentCoverInput A).v +
        (permanentCoverInput A).e * permanentCopies A)).map fun k =>
      (resolvingCount (Fin (permanentCoverInput A).v ⊕
          (Fin (permanentCoverInput A).e × Fin (permanentCopies A)))
        (coverConstraint ((conflictEdgeList A).copies (permanentCopies A))) k : Rat)) :
    decodePermanent A profile = ZeroOnePermanent A := by
  unfold decodePermanent
  split_ifs with hlt hzero
  · exact (permanent_eq_zero_of_lt A hlt).symm
  · rw [List.length_eq_zero_iff.mp hzero]
    decide
  · have hk : (trueCells A).length - A.length <
        (permanentCoverInput A).v + (permanentCoverInput A).e * permanentCopies A := by
      change _ < (trueCells A).length + _
      omega
    rw [h, List.getD_map_range _ _ hk]
    exact_mod_cast permanent_eq_conflictProfile A (by omega)

@[fun_prop]
theorem polyTime_matrixCellConflictTest :
    ComputableInPolyTime matrixCellConflictTest
      (encProd (encProd encUnary encUnary) encUnary) encBool := by
  unfold matrixCellConflictTest
  fun_prop

@[fun_prop]
theorem polyTime_cellConflictAdj' {X : Type} {enc : X ↪ List Bool}
    {A : X → List (List Bool)} {u v : X → Nat}
    (hA : ComputableInPolyTime A enc encBoolTable)
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => cellConflictAdj (A x) (u x) (v x)) enc encBool := by
  unfold cellConflictAdj
  apply polyTime_matrixCellConflictTest.comp
    (g := fun x => (((trueCells (A x)).getD (u x) 0, (trueCells (A x)).getD (v x) 0),
      (A x).length))
  have ht := polyTime_trueCells.comp hA
  fun_prop

theorem polyTime_permanentCoverInput :
    ComputableInPolyTime permanentCoverInput encBoolTable CoverInput.enc := by
  have he : ComputableInPolyTime
      (fun A => graphEdges (trueCells A).length (cellConflictAdj A))
      encBoolTable (encList (encProd encUnary encUnary)) := by
    unfold graphEdges
    fun_prop
  unfold permanentCoverInput graphCoverInput
  fun_prop

@[fun_prop]
theorem polyTime_permanentCopies :
    ComputableInPolyTime permanentCopies encBoolTable encUnary := by
  unfold permanentCopies
  fun_prop

@[fun_prop]
theorem polyTime_decodePermanent :
    ComputableInPolyTime (fun p : List (List Bool) × List Rat => decodePermanent p.1 p.2)
      (encProd encBoolTable (encList encRat)) encNat := by
  unfold decodePermanent
  have ht := polyTime_trueCells.comp (ComputableInPolyTime.fst encBoolTable (encList encRat))
  fun_prop

end ProbMetricDimProof.Hardness
