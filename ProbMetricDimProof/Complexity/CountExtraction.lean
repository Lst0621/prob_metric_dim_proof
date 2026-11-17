import ProbMetricDimProof.Complexity.CloneCounting

/-!
# Recovering the largest coefficient of a subset count

If every accepted subset has size at most `n`, evaluating its counting
polynomial at a base larger than the number of all subsets lets integer
division extract the coefficient of degree `n`. Independent cloning realizes
the required large base with polynomially many vertices.
-/

namespace ProbMetricDimProof.Hardness

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def weightedSubsetCount (C : Finset V → Prop) [DecidablePred C] (B : Nat) : Nat :=
  ∑ I : Finset V, if C I then B ^ I.card else 0

def sizedSubsetCount (C : Finset V → Prop) [DecidablePred C] (n : Nat) : Nat :=
  ((Finset.univ : Finset (Finset V)).filter fun I => C I ∧ I.card = n).card

theorem weightedSubsetCount_div (C : Finset V → Prop) [DecidablePred C]
    (n B : Nat) (hsize : ∀ I, C I → I.card ≤ n) (hB : 2 ^ Fintype.card V < B) :
    weightedSubsetCount C B / B ^ n = sizedSubsetCount C n := by
  let lower : Nat := ∑ I : Finset V, if C I ∧ I.card < n then B ^ I.card else 0
  have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  have hsplit : weightedSubsetCount C B = B ^ n * sizedSubsetCount C n + lower := by
    have htop : B ^ n * sizedSubsetCount C n =
        ∑ I : Finset V, if C I ∧ I.card = n then B ^ n else 0 := by
      simp [sizedSubsetCount, Finset.sum_ite, Finset.sum_const, Nat.mul_comm]
    rw [htop]
    dsimp only [lower]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro I _
    by_cases hC : C I
    · have hI := hsize I hC
      rcases lt_or_eq_of_le hI with hlt | heq
      · simp [hC, hlt, Nat.ne_of_lt hlt]
      · simp [hC, heq]
    · simp [hC]
  have hlower : lower < B ^ n := by
    by_cases hn : n = 0
    · simp [lower, hn]
    · have hbound : lower ≤ 2 ^ Fintype.card V * B ^ (n - 1) := by
        calc
          lower ≤ ∑ _I : Finset V, B ^ (n - 1) := by
            apply Finset.sum_le_sum
            intro I _
            split_ifs with hI
            · exact Nat.pow_le_pow_right (by omega : 1 ≤ B) (by omega)
            · exact Nat.zero_le _
          _ = _ := by simp [Nat.mul_comm]
      calc
        lower ≤ 2 ^ Fintype.card V * B ^ (n - 1) := hbound
        _ < B * B ^ (n - 1) := Nat.mul_lt_mul_of_pos_right hB (pow_pos hBpos _)
        _ = B ^ n := by rw [← pow_succ']; congr 1; omega
  rw [hsplit, Nat.mul_add_div (pow_pos hBpos _), Nat.div_eq_of_lt hlower, Nat.add_zero]

/-- A polynomial number of independent copies realizes an exponentially large base. -/
def cloneWidth (v : Nat) : Nat := v + 2

def cloneBase (v : Nat) : Nat := 2 ^ cloneWidth v - 1

theorem cloneBase_gt (v : Nat) : 2 ^ v < cloneBase v := by
  unfold cloneBase cloneWidth
  rw [pow_add]
  have hp : 0 < (2 : Nat) ^ v := pow_pos (by decide) _
  norm_num
  omega

theorem cloneCount_div (C : Finset V → Prop) [DecidablePred C] (n : Nat)
    (hsize : ∀ I, C I → I.card ≤ n) :
    ((Finset.univ : Finset (Finset (V × Fin (cloneWidth (Fintype.card V))))).filter
      fun S => C (cloneSupport S)).card / cloneBase (Fintype.card V) ^ n =
        sizedSubsetCount C n := by
  rw [card_cloneFilter]
  simpa only [weightedSubsetCount, cloneBase, Fintype.card_fin] using
    weightedSubsetCount_div C n _ hsize (cloneBase_gt _)

end ProbMetricDimProof.Hardness
