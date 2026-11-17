import ProbMetricDimProof.Complexity.Integrality
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting the witnesses for scaled probabilistic dimension

The full subset contributes zero. Each smaller non-resolving subset contributes
`|S|! (n - 1 - |S|)!`. Summing over all subsets is the weighted profile sum.
This identity is used by the machine-based counting proofs; no running
time claim is made for an arbitrary decidable family.
-/

namespace ProbMetricDimProof

open scoped BigOperators Nat

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Boolean masks represent subsets without duplicates or padding multiplicities. -/
def boolMaskEquivFinset : (V → Bool) ≃ Finset V where
  toFun w := Finset.univ.filter fun v => w v = true
  invFun S v := decide (v ∈ S)
  left_inv w := by
    funext v
    simp
  right_inv S := by
    ext v
    simp

@[simp]
theorem mem_boolMaskEquivFinset (w : V → Bool) (v : V) :
    v ∈ boolMaskEquivFinset w ↔ w v = true := by
  simp [boolMaskEquivFinset]

/-- Number of witnesses attached to a particular subset. -/
def subsetWitnessCount (A : Finset V → Prop) [DecidablePred A] (S : Finset V) : Nat :=
  if S.card < Fintype.card V ∧ ¬ A S then
    S.card ! * (Fintype.card V - 1 - S.card)!
  else 0

theorem sum_subsetWitnessCount (A : Finset V → Prop) [DecidablePred A] :
    (∑ S : Finset V, subsetWitnessCount A S) =
      scaledProfileSum (Fintype.card V) (nonResolvingCount V A) := by
  have hrestrict : (∑ S : Finset V, subsetWitnessCount A S) =
      ∑ S ∈ (Finset.univ : Finset (Finset V)).filter
        (fun S => S.card ∈ Finset.range (Fintype.card V)), subsetWitnessCount A S := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro S _ hS
    have hlarge : ¬ S.card < Fintype.card V := by simpa using hS
    simp [subsetWitnessCount, hlarge]
  rw [hrestrict, ← Finset.sum_fiberwise_eq_sum_filter
    (Finset.univ : Finset (Finset V)) (Finset.range (Fintype.card V)) Finset.card
    (subsetWitnessCount A)]
  · unfold scaledProfileSum
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hset : ((Finset.univ : Finset (Finset V)).filter fun S => S.card = k) =
        (Finset.univ : Finset V).powersetCard k := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [hset]
    calc
      (∑ S ∈ (Finset.univ : Finset V).powersetCard k, subsetWitnessCount A S) =
          ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
            if ¬ A S then k ! * (Fintype.card V - 1 - k)! else 0 := by
        apply Finset.sum_congr rfl
        intro S hS
        simp [subsetWitnessCount, (Finset.mem_powersetCard.mp hS).2, hk']
      _ = k ! * (Fintype.card V - 1 - k)! * nonResolvingCount V A k := by
        rw [← Finset.sum_filter]
        simp [nonResolvingCount, nonResolvingSubsets, Nat.mul_comm]

theorem sum_mask_subsetWitnessCount (A : Finset V → Prop) [DecidablePred A] :
    (∑ w : V → Bool, subsetWitnessCount A (boolMaskEquivFinset w)) =
      scaledProfileSum (Fintype.card V) (nonResolvingCount V A) := by
  rw [(boolMaskEquivFinset (V := V)).sum_comp, sum_subsetWitnessCount]

end ProbMetricDimProof
