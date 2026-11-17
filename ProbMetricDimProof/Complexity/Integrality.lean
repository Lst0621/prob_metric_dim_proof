import ProbMetricDimProof.PDim.PolynomialFormula

/-!
# Integrality of the scaled probabilistic dimension

Multiplying the closed form by `(n - 1)!` clears every denominator:
`(n - 1)! * pdim = ∑_{k < n} k! (n - 1 - k)! N_k`.  The right-hand side counts
the triples `(S, i, j)` with `S` non-resolving of size `k < n`, `i < k!` and
`j < (n - 1 - k)!`. This counting identity alone makes no running-time claim
for an arbitrary decidable family. `Complexity.MatrixMembership` and
`Complexity.GraphMembership` prove machine-based #P membership for explicit
observation-table and graph adjacency input, respectively.
-/

namespace ProbMetricDimProof

open scoped BigOperators Nat

/-- The weighted profile sum `∑_{k < n} k! (n - 1 - k)! N_k`. -/
def scaledProfileSum (n : Nat) (N : Nat → Nat) : Nat :=
  ∑ k ∈ Finset.range n, k ! * (n - 1 - k)! * N k

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem factorial_mul_pdimClosedForm (A : Finset V → Prop) [DecidablePred A] :
    ((Fintype.card V - 1)! : Rat) * pdimClosedForm V A =
      (scaledProfileSum (Fintype.card V) (nonResolvingCount V A) : Rat) := by
  by_cases hn : Fintype.card V = 0
  · simp [pdimClosedForm, scaledProfileSum, hn]
  rw [pdimClosedForm_eq_couponSum, couponSum_eq_sum_div_choose_pred (Nat.pos_of_ne_zero hn),
    Finset.mul_sum, scaledProfileSum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ Fintype.card V - 1 := by have := Finset.mem_range.mp hk; omega
  have hfac := Nat.choose_mul_factorial_mul_factorial hk'
  have hfacQ : (Nat.choose (Fintype.card V - 1) k : Rat) * (k ! : Rat) *
      ((Fintype.card V - 1 - k)! : Rat) = ((Fintype.card V - 1)! : Rat) := by
    exact_mod_cast hfac
  have hc : (Nat.choose (Fintype.card V - 1) k : Rat) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hk'
  push_cast
  rw [← hfacQ]
  field_simp

/-- The scaled closed form is a natural number. -/
theorem exists_nat_factorial_mul_pdimClosedForm (A : Finset V → Prop) [DecidablePred A] :
    ∃ N : Nat, ((Fintype.card V - 1)! : Rat) * pdimClosedForm V A = N :=
  ⟨_, factorial_mul_pdimClosedForm A⟩

end ProbMetricDimProof
