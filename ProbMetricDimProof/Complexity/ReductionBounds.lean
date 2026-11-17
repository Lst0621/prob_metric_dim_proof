import ProbMetricDimProof.Complexity.SharpPHardness
import Mathlib.Data.Fintype.BigOperators

/-!
# Polynomial bounds on the reduction's finite query family

An explicit landmark base supplies enough codes for all edge multiplicities.
The number of queries is bounded by a cubic polynomial and each graph has
quadratically many vertices. These are structural size bounds, not a claim
about a machine implementation of the construction or rational recovery.
-/

namespace ProbMetricDimProof.Hardness

open scoped BigOperators

/-- A polynomial landmark base, with enough two-element codes for every query. -/
def landmarkBase (v e : Nat) : Nat := 2 * v + e * (e + 1) + 2

theorem landmarkBase_code_capacity (v e : Nat) :
    2 * v + e * (e + 1) ≤ (landmarkBase v e).choose 2 := by
  unfold landmarkBase
  rw [show 2 * v + e * (e + 1) + 2 = (2 * v + e * (e + 1) + 1) + 1 by omega,
    Nat.choose_succ_succ, Nat.choose_one_right]
  omega

/-- The indices `r = 1, ..., e + 1` and `j = 0, ..., v + er - 1`. -/
abbrev QueryIndex (v e : Nat) := Σ r : Fin (e + 1), Fin (v + e * (r.val + 1))

theorem card_queryIndex_le (v e : Nat) :
    Fintype.card (QueryIndex v e) ≤ (e + 1) * (v + e * (e + 1)) := by
  rw [Fintype.card_sigma]
  calc
    (∑ r : Fin (e + 1), Fintype.card (Fin (v + e * (r.val + 1)))) ≤
        (∑ _r : Fin (e + 1), (v + e * (e + 1))) := by
      apply Finset.sum_le_sum
      intro r _
      simp only [Fintype.card_fin]
      have := Nat.mul_le_mul_left e (show r.val + 1 ≤ e + 1 by omega)
      omega
    _ = _ := by simp

variable {α ε : Type*} [Fintype α] [Fintype ε]

/-- Every query at the explicit base admits a valid landmark code. -/
theorem nonempty_queryCode (r j : Nat) (hr : r ≤ Fintype.card ε + 1) :
    Nonempty (LandmarkCode α (ε × Fin r)
      (landmarkBase (Fintype.card α) (Fintype.card ε) + j)) := by
  apply LandmarkCode.nonempty_of_card_le_choose
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have he := Nat.mul_le_mul_left (Fintype.card ε) hr
  calc
    Fintype.card α * 2 + Fintype.card ε * r ≤
        2 * Fintype.card α + Fintype.card ε * (Fintype.card ε + 1) := by omega
    _ ≤ (landmarkBase (Fintype.card α) (Fintype.card ε)).choose 2 :=
      landmarkBase_code_capacity _ _
    _ ≤ _ := Nat.choose_le_choose 2 (by omega)

/-- Each queried graph has a quadratic bound in the source vertex and edge counts. -/
theorem card_queryGraph_le (r j : Nat) (hr : r ≤ Fintype.card ε + 1)
    (hj : j < Fintype.card α + Fintype.card ε * r) :
    Fintype.card (GadgetVertex α (ε × Fin r)
        (landmarkBase (Fintype.card α) (Fintype.card ε) + j)) ≤
      8 * Fintype.card α + 6 * Fintype.card ε * (Fintype.card ε + 1) + 3 := by
  rw [card_gadgetVertex]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have he := Nat.mul_le_mul_left (Fintype.card ε) hr
  unfold landmarkBase
  nlinarith

end ProbMetricDimProof.Hardness
