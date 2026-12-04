import ProbMetricDimProof.Complexity.CoverWeight

/-! Counting the common cover constraint with singleton choices and paired edge vertices. -/

namespace ProbMetricDimProof.Hardness

open scoped BigOperators

variable {α ε : Type*} [Fintype α] [Fintype ε]

open Classical in
/-- A selected source vertex has one realization and a selected edge has three. -/
noncomputable def singleChoiceCoverCount (D : EdgeList α ε) : Nat :=
  ∑ U : Finset (α ⊕ ε), if coverConstraint D U then 3 ^ U.toRight.card else 0

variable [DecidableEq α] [DecidableEq ε]

private theorem singleChoiceCoverCount_eq (D : EdgeList α ε) :
    singleChoiceCoverCount D =
      ∑ U : Finset (α ⊕ ε), if coverConstraint D U then 3 ^ U.toRight.card else 0 := by
  unfold singleChoiceCoverCount
  exact Finset.sum_congr rfl fun U _ => by split_ifs <;> rfl

theorem singleChoiceCoverCount_eq_sum (D : EdgeList α ε) :
    singleChoiceCoverCount D = ∑ Y : Finset α,
      ∏ g : ε, (if D.src g ∈ Y ∨ D.dst g ∈ Y then 4 else 3) := by
  rw [singleChoiceCoverCount_eq, ← (Finset.sumEquiv (α := α) (β := ε)).toEquiv.symm.sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro Y _
  rw [← sum_cover_edges]
  apply Finset.sum_congr rfl
  intro Z _
  change (if coverConstraint D (Y.disjSum Z) then 3 ^ (Y.disjSum Z).toRight.card else 0) = _
  simp [coverConstraint]

/-- Each uncovered edge contributes a factor `3^r` in place of `4^r`. This
many copies make the sum of all the non-cover contributions less than one
after normalization. -/
def singleChoiceCopies (n : Nat) : Nat := 3 * n + 1

theorem singleChoiceCopies_spec (n : Nat) :
    3 ^ singleChoiceCopies n * 2 ^ n < 4 ^ singleChoiceCopies n := by
  have hl : 3 ^ singleChoiceCopies n * 2 ^ n = 3 * 54 ^ n := by
    rw [singleChoiceCopies, pow_succ, pow_mul, show (54 : Nat) = 3 ^ 3 * 2 by decide, mul_pow]
    ring
  have hr : (4 : Nat) ^ singleChoiceCopies n = 4 * 64 ^ n := by
    rw [singleChoiceCopies, pow_succ, pow_mul, show (64 : Nat) = 4 ^ 3 by decide]
    ring
  rw [hl, hr]
  have hle : (54 : Nat) ^ n ≤ 64 ^ n := Nat.pow_le_pow_left (by decide) _
  have hpos : 0 < (64 : Nat) ^ n := by positivity
  omega

/-- One integer division recovers the vertex-cover count. -/
theorem singleChoiceCoverCount_copies_div (D : EdgeList α ε) :
    let r := singleChoiceCopies (Fintype.card α)
    singleChoiceCoverCount (D.copies r) / 4 ^ (r * Fintype.card ε) =
      ((Finset.univ : Finset (Finset α)).filter D.IsVertexCover).card := by
  let r := singleChoiceCopies (Fintype.card α)
  change singleChoiceCoverCount (D.copies r) / 4 ^ (r * Fintype.card ε) = _
  rw [singleChoiceCoverCount_eq_sum]
  have hprod (Y : Finset α) :
      (∏ g : ε × Fin r, (if (D.copies r).src g ∈ Y ∨ (D.copies r).dst g ∈ Y then 4 else 3)) =
        ∏ g : ε, (if D.src g ∈ Y ∨ D.dst g ∈ Y then 4 ^ r else 3 ^ r) := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro g _
    simp only [EdgeList.copies]
    split_ifs <;> simp
  simp_rw [hprod]
  have h := repeatedCoverProduct_div D r (fun _ => 1) (by
    simpa [Fintype.card_finset] using singleChoiceCopies_spec (Fintype.card α))
  have hcount := Finset.sum_boole (R := Nat) D.IsVertexCover Finset.univ
  simp only [Nat.cast_id] at hcount
  rw [← hcount]
  simpa only [one_mul] using h

end ProbMetricDimProof.Hardness
