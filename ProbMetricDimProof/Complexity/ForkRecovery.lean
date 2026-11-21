import ProbMetricDimProof.Complexity.ForkMixedProfile
import ProbMetricDimProof.Complexity.PairExpansionAlgorithm
import ProbMetricDimProof.Complexity.GadgetRecovery
import ProbMetricDimProof.Complexity.EdgeMixedMembership

set_option backward.isDefEq.respectTransparency false

/-! Shared exact postprocessing for the edge and mixed fork-gadget queries. -/

namespace ProbMetricDimProof.Hardness

open Turing.MultiTapeTM Polynomial
open ProbMetricDimProof.Counting ProbMetricDimProof.Graph
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def forkBase (v f : Nat) : Nat := 2 * v + 8 * f + 4
def forkBlocks (v f j : Nat) : Nat := forkBase v f + j + v + f
def forkOrder (v f j : Nat) : Nat := 3 * (forkBase v f + j) + 2 * v + 3 * f + 1

def forkProfileFactor : EdgeMixedNotion → Nat
  | .edge => 1
  | .mixed => 2

def normalizeForkAnswer (d v f j q : Nat) : Rat :=
  ((d * forkBlocks v f j : Nat) : Rat) * harmonicAlgorithm (d * forkBlocks v f j) -
    ((2 * forkBlocks v f j : Nat) : Rat) / (forkOrder v f j : Rat) *
      (q : Rat) / ((forkOrder v f j - 1).factorial : Rat)

def recoverForkProfile (d v f : Nat) (answers : List Nat) : List Rat :=
  solveStrideRequiredProfile (d * (v + f)) (d * forkBase v f) d
    ((List.range (d * (v + f))).map fun j => normalizeForkAnswer d v f j (answers.getD j 0))

/-- The cover-constraint profile; mixed answers first collapse each pair of choices. -/
def recoverForkCoverProfile (notion : EdgeMixedNotion) (v f : Nat) (answers : List Nat) :
    List Rat :=
  match notion with
  | .edge => recoverForkProfile 1 v f answers
  | .mixed => collapsePairProfile (v + f) (recoverForkProfile 2 v f answers)

theorem normalizeForkAnswer_spec (d v f j q : Nat) (z : Rat)
    (hq : ((forkOrder v f j - 1).factorial : Rat) *
      ((forkOrder v f j : Rat) / ((2 * forkBlocks v f j : Nat) : Rat) *
        (((d * forkBlocks v f j : Nat) : Rat) * harmonic (d * forkBlocks v f j) - z)) = q) :
    normalizeForkAnswer d v f j q = z := by
  have hf : ((forkOrder v f j - 1).factorial : Rat) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hn : (forkOrder v f j : Rat) ≠ 0 := by
    have : 0 < forkOrder v f j := by unfold forkOrder; omega
    exact_mod_cast Nat.ne_of_gt this
  have hk : ((2 * forkBlocks v f j : Nat) : Rat) ≠ 0 := by
    have : 0 < 2 * forkBlocks v f j := by unfold forkBlocks forkBase; omega
    exact_mod_cast Nat.ne_of_gt this
  rw [normalizeForkAnswer, harmonicAlgorithm_eq, ← hq]
  field_simp
  ring

variable {α ε : Type*} [Fintype α] [Fintype ε]

theorem normalizeForkAnswer_edge (D : EdgeList α ε) (j q : Nat)
    (hq : ((Fintype.card (ForkVertex α ε j) - 1).factorial : Rat) *
      pdimClosedForm (ForkVertex α ε j) (edgeSystem (forkGraph D j)).Resolving = q) :
    normalizeForkAnswer 1 (Fintype.card α) (Fintype.card ε) j q =
      ∑ k ∈ Finset.range (Fintype.card (α ⊕ ε)),
        (resolvingCount (α ⊕ ε) (coverConstraint D) k : Rat) /
          (Nat.choose (forkBlocks (Fintype.card α) (Fintype.card ε) j - 1)
            (forkBase (Fintype.card α) (Fintype.card ε) + j + k) : Rat) := by
  have hl : Fintype.card (ForkCoordinate α ε j) = forkBase (Fintype.card α) (Fintype.card ε) + j := by
    rw [card_forkCoordinate]
    unfold forkBase
    omega
  have hn : Fintype.card (ForkVertex α ε j) = forkOrder (Fintype.card α) (Fintype.card ε) j := by
    rw [card_forkVertex]
    unfold forkOrder forkBase
    omega
  apply normalizeForkAnswer_spec
  rw [fork_edge_pdimClosedForm, hn, hl, Fintype.card_sum] at hq
  simpa [forkBlocks, Nat.add_assoc] using hq

theorem normalizeForkAnswer_mixed (D : EdgeList α ε) (j q : Nat)
    (hq : ((Fintype.card (ForkVertex α ε j) - 1).factorial : Rat) *
      pdimClosedForm (ForkVertex α ε j) (mixedSystem (forkGraph D j)).Resolving = q) :
    normalizeForkAnswer 2 (Fintype.card α) (Fintype.card ε) j q =
      ∑ k ∈ Finset.range (2 * Fintype.card (α ⊕ ε)),
        (resolvingCount ((α ⊕ ε) × Bool) (forkMixedFreeFamily D) k : Rat) /
          (Nat.choose (2 * forkBlocks (Fintype.card α) (Fintype.card ε) j - 1)
            (2 * (forkBase (Fintype.card α) (Fintype.card ε) + j) + k) : Rat) := by
  have hl : Fintype.card (ForkCoordinate α ε j × Bool) =
      2 * (forkBase (Fintype.card α) (Fintype.card ε) + j) := by
    rw [Fintype.card_prod, Fintype.card_bool, card_forkCoordinate]
    unfold forkBase
    omega
  have hf : Fintype.card ((α ⊕ ε) × Bool) = 2 * Fintype.card (α ⊕ ε) := by simp; omega
  have hn : Fintype.card (ForkVertex α ε j) = forkOrder (Fintype.card α) (Fintype.card ε) j := by
    rw [card_forkVertex]
    unfold forkOrder forkBase
    omega
  have ht : Fintype.card (ForkCoordinate α ε j × Bool) + Fintype.card ((α ⊕ ε) × Bool) =
      2 * forkBlocks (Fintype.card α) (Fintype.card ε) j := by
    rw [hl, hf, Fintype.card_sum]
    unfold forkBlocks
    omega
  apply normalizeForkAnswer_spec
  rw [fork_mixed_pdimClosedForm, hn, ht, hf, hl] at hq
  exact hq

theorem recoverForkProfile_eq (d v f : Nat) (hd : 0 < d) (answers : List Nat) (a : Nat → Rat)
    (h : ∀ j : Fin (d * (v + f)), normalizeForkAnswer d v f j.val (answers.getD j.val 0) =
      ∑ k ∈ Finset.range (d * (v + f)), a k /
        (Nat.choose (d * forkBase v f + d * j.val + d * (v + f) - 1)
          (d * forkBase v f + d * j.val + k) : Rat)) :
    recoverForkProfile d v f answers = List.ofFn (fun k : Fin (d * (v + f)) => a k.val) := by
  unfold recoverForkProfile
  have hv : ((List.range (d * (v + f))).map fun j => normalizeForkAnswer d v f j (answers.getD j 0)) =
      List.ofFn (fun j : Fin (d * (v + f)) => ∑ k ∈ Finset.range (d * (v + f)), a k /
        (Nat.choose (d * forkBase v f + d * j.val + d * (v + f) - 1)
          (d * forkBase v f + d * j.val + k) : Rat)) := by
    rw [map_range_eq_ofFn]
    congr 1
    funext j
    exact h j
  rw [hv, solveStrideRequiredProfile_eq _ _ _ hd]

theorem recoverForkCoverProfile_edge_eq (D : EdgeList α ε) (answers : List Nat)
    (h : ∀ j < Fintype.card α + Fintype.card ε,
      ((Fintype.card (ForkVertex α ε j) - 1).factorial : Rat) *
        pdimClosedForm (ForkVertex α ε j) (edgeSystem (forkGraph D j)).Resolving = answers.getD j 0) :
    recoverForkCoverProfile .edge (Fintype.card α) (Fintype.card ε) answers =
      (List.range (Fintype.card α + Fintype.card ε)).map fun k =>
        (resolvingCount (α ⊕ ε) (coverConstraint D) k : Rat) := by
  have hp := recoverForkProfile_eq 1 (Fintype.card α) (Fintype.card ε) (by decide) answers
    (fun k => (resolvingCount (α ⊕ ε) (coverConstraint D) k : Rat)) (by
      intro j
      have hh := normalizeForkAnswer_edge D j.val (answers.getD j.val 0)
        (h j.val (by simpa using j.isLt))
      simpa [Fintype.card_sum, forkBlocks, Nat.add_assoc] using hh)
  rw [recoverForkCoverProfile, hp, map_range_eq_ofFn]
  simp only [Nat.one_mul, Fin.val_cast]

theorem recoverForkCoverProfile_mixed_eq (D : EdgeList α ε) (answers : List Nat)
    (h : ∀ j < 2 * (Fintype.card α + Fintype.card ε),
      ((Fintype.card (ForkVertex α ε j) - 1).factorial : Rat) *
        pdimClosedForm (ForkVertex α ε j) (mixedSystem (forkGraph D j)).Resolving = answers.getD j 0) :
    recoverForkCoverProfile .mixed (Fintype.card α) (Fintype.card ε) answers =
      (List.range (Fintype.card α + Fintype.card ε)).map fun k =>
        (resolvingCount (α ⊕ ε) (coverConstraint D) k : Rat) := by
  have hp := recoverForkProfile_eq 2 (Fintype.card α) (Fintype.card ε) (by decide) answers
    (fun k => (resolvingCount ((α ⊕ ε) × Bool) (forkMixedFreeFamily D) k : Rat)) (by
      intro j
      have hh := normalizeForkAnswer_mixed D j.val (answers.getD j.val 0) (h j.val j.isLt)
      simpa [Fintype.card_sum, forkBlocks, Nat.mul_add, Nat.add_assoc] using hh)
  have hc := collapsePairResolvingProfile (coverConstraint D) (forkMixedFreeFamily D)
    (by simp; omega) (fork_mixed_free_polynomial D)
  rw [recoverForkCoverProfile, hp, map_range_eq_ofFn]
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Nat.mul_comm, Fin.val_cast]
    using hc

@[fun_prop] theorem polyTime_normalizeForkAnswer (d : Nat) :
    ComputableInPolyTime
      (fun p : ((Nat × Nat) × Nat) × Nat => normalizeForkAnswer d p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encNat) encRat := by
  unfold normalizeForkAnswer forkBlocks forkOrder forkBase
  fun_prop

@[fun_prop] theorem polyTime_normalizeForkAnswer' (d : Nat) {X : Type} {enc : X ↪ List Bool}
    {v f j q : X → Nat}
    (hv : ComputableInPolyTime v enc encUnary) (hf : ComputableInPolyTime f enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hq : ComputableInPolyTime q enc encNat) :
    ComputableInPolyTime (fun x => normalizeForkAnswer d (v x) (f x) (j x) (q x)) enc encRat :=
  (polyTime_normalizeForkAnswer d).comp
    (g := fun x => (((v x, f x), j x), q x)) (((hv.prod hf).prod hj).prod hq)

@[fun_prop] theorem polyTime_recoverForkProfile (d : Nat) :
    ComputableInPolyTime (fun p : (Nat × Nat) × List Nat => recoverForkProfile d p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encNat)) (encList encRat) := by
  unfold recoverForkProfile forkBase
  have hn := polyTime_normalizeForkAnswer d
  fun_prop

@[fun_prop] theorem polyTime_recoverForkCoverProfile (notion : EdgeMixedNotion) :
    ComputableInPolyTime
      (fun p : (Nat × Nat) × List Nat => recoverForkCoverProfile notion p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encNat)) (encList encRat) := by
  cases notion <;> unfold recoverForkCoverProfile <;> fun_prop

end ProbMetricDimProof.Hardness
