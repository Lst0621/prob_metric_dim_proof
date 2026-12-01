import ProbMetricDimProof.Complexity.UnifiedProfile
import ProbMetricDimProof.Complexity.ForkRecovery

set_option backward.isDefEq.respectTransparency false

/-! Recover the cover profile by varying the number of spare centres. -/

namespace ProbMetricDimProof.Hardness.Unified

open Turing.MultiTapeTM ProbMetricDimProof.Counting ProbMetricDimProof.Graph
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def normalizeAnswer (d v f j q : Nat) : Rat :=
  ((d * activeBlocks v f j : Nat) : Rat) * harmonicAlgorithm (d * activeBlocks v f j) -
    ((2 * activeBlocks v f j : Nat) : Rat) / (graphOrder v f j : Rat) *
      (q : Rat) / ((graphOrder v f j - 1).factorial : Rat)

def recoverProfile (d v f : Nat) (answers : List Nat) : List Rat :=
  solveStrideRequiredProfile (d * (v + f)) (d * centreCount v f 0) d
    ((List.range (d * (v + f))).map fun j => normalizeAnswer d v f j (answers.getD j 0))

def recoverCoverProfile (notion : PdimNotion) (v f : Nat) (answers : List Nat) : List Rat :=
  let out := recoverProfile (profileFactor notion) v f answers
  if notion = .mixed then collapsePairProfile (v + f) out else out

private theorem normalizeAnswer_spec (d v f j q : Nat) (z : Rat)
    (hq : ((graphOrder v f j - 1).factorial : Rat) *
      ((graphOrder v f j : Rat) / ((2 * activeBlocks v f j : Nat) : Rat) *
        (((d * activeBlocks v f j : Nat) : Rat) * harmonic (d * activeBlocks v f j) - z)) = q) :
    normalizeAnswer d v f j q = z := by
  have hf : ((graphOrder v f j - 1).factorial : Rat) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hn : (graphOrder v f j : Rat) ≠ 0 := by
    have : 0 < graphOrder v f j := by unfold graphOrder centreCount; omega
    exact_mod_cast Nat.ne_of_gt this
  have hk : ((2 * activeBlocks v f j : Nat) : Rat) ≠ 0 := by
    have : 0 < 2 * activeBlocks v f j := by unfold activeBlocks centreCount; omega
    exact_mod_cast Nat.ne_of_gt this
  rw [normalizeAnswer, harmonicAlgorithm_eq, ← hq]
  field_simp
  ring

variable {α ε : Type*} [Fintype α] [Fintype ε]

private theorem normalize_graph (notion : PdimNotion) (D : EdgeList α ε) (j q : Nat)
    (hq : ((Fintype.card (PairedVertex α ε j) - 1).factorial : Rat) *
      pdimClosedForm (PairedVertex α ε j) (resolves notion (Source.paired D)) = q) :
    let d := profileFactor notion
    let v := Fintype.card α
    let f := Fintype.card ε
    normalizeAnswer d v f j q =
      ∑ k ∈ Finset.range (d * (v + f)), (profile notion D k : Rat) /
        (Nat.choose (d * centreCount v f 0 + d * j + d * (v + f) - 1)
          (d * centreCount v f 0 + d * j + k) : Rat) := by
  dsimp only
  have hL : profileFactor notion * centreCount (Fintype.card α) (Fintype.card ε) j =
      profileFactor notion * centreCount (Fintype.card α) (Fintype.card ε) 0 + profileFactor notion * j := by
    unfold centreCount
    ring
  have hB : profileFactor notion * activeBlocks (Fintype.card α) (Fintype.card ε) j =
      profileFactor notion * centreCount (Fintype.card α) (Fintype.card ε) 0 +
        profileFactor notion * j + profileFactor notion * (Fintype.card α + Fintype.card ε) := by
    unfold activeBlocks
    rw [Nat.add_assoc, Nat.mul_add, hL]
  apply normalizeAnswer_spec
  rw [card_paired_vertex, pdim_resolves, hL, hB] at hq
  simpa only [hB] using hq

set_option backward.isDefEq.respectTransparency true in
theorem recoverCoverProfile_eq (notion : PdimNotion) (D : EdgeList α ε) (answers : List Nat)
    (h : ∀ j < profileFactor notion * (Fintype.card α + Fintype.card ε),
      ((Fintype.card (PairedVertex α ε j) - 1).factorial : Rat) *
        pdimClosedForm (PairedVertex α ε j) (resolves notion (Source.paired D)) = answers.getD j 0) :
    recoverCoverProfile notion (Fintype.card α) (Fintype.card ε) answers =
      (List.range (Fintype.card α + Fintype.card ε)).map fun k =>
        (resolvingCount (α ⊕ ε) (coverConstraint D) k : Rat) := by
  let d := profileFactor notion
  let v := Fintype.card α
  let f := Fintype.card ε
  have hd : 0 < d := by cases notion <;> decide
  have hraw : recoverProfile d v f answers =
      List.ofFn (fun k : Fin (d * (v + f)) => (profile notion D k.val : Rat)) := by
    unfold recoverProfile
    have hvalues : ((List.range (d * (v + f))).map fun j => normalizeAnswer d v f j (answers.getD j 0)) =
        List.ofFn (fun j : Fin (d * (v + f)) => ∑ k ∈ Finset.range (d * (v + f)),
          (profile notion D k : Rat) /
            (Nat.choose (d * centreCount v f 0 + d * j.val + d * (v + f) - 1)
              (d * centreCount v f 0 + d * j.val + k) : Rat)) := by
      rw [map_range_eq_ofFn]
      congr 1
      funext j
      exact normalize_graph notion D j.val (answers.getD j.val 0) (h j.val j.isLt)
    rw [hvalues, solveStrideRequiredProfile_eq _ _ _ hd]
  by_cases hn : notion = .mixed
  · subst notion
    have hp := collapsePairResolvingProfile (coverConstraint D) (forkMixedFreeFamily D)
      (by simp; omega) (fork_mixed_free_polynomial D)
    change collapsePairProfile (v + f) (recoverProfile d v f answers) = _
    rw [hraw, map_range_eq_ofFn]
    simpa [d, v, f, profile, profileFactor, Fintype.card_prod, Fintype.card_sum,
      Nat.mul_comm (Fintype.card α + Fintype.card ε) 2] using hp
  · have h₁ : d = 1 := by cases notion <;> simp_all [d, profileFactor]
    rw [recoverCoverProfile, ite_eq_right hn, hraw, map_range_eq_ofFn]
    simp [h₁, profile, hn]
    funext i
    exact congrArg (fun z : Nat => (z : Rat)) (resolvingCount_congr (fun _ => Iff.rfl) i.val)

@[fun_prop] private theorem polyTime_normalizeAnswer (d : Nat) :
    ComputableInPolyTime
      (fun p : ((Nat × Nat) × Nat) × Nat => normalizeAnswer d p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encNat) encRat := by
  unfold normalizeAnswer graphOrder activeBlocks centreCount
  fun_prop

@[fun_prop] private theorem polyTime_normalizeAnswer' (d : Nat) {X : Type} {enc : X ↪ List Bool}
    {v f j q : X → Nat}
    (hv : ComputableInPolyTime v enc encUnary) (hf : ComputableInPolyTime f enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hq : ComputableInPolyTime q enc encNat) :
    ComputableInPolyTime (fun x => normalizeAnswer d (v x) (f x) (j x) (q x)) enc encRat :=
  (polyTime_normalizeAnswer d).comp
    (g := fun x => (((v x, f x), j x), q x)) (((hv.prod hf).prod hj).prod hq)

@[fun_prop] private theorem polyTime_recoverProfile (d : Nat) :
    ComputableInPolyTime (fun p : (Nat × Nat) × List Nat => recoverProfile d p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encNat)) (encList encRat) := by
  unfold recoverProfile centreCount
  fun_prop

theorem polyTime_recoverCoverProfile (notion : PdimNotion) :
    ComputableInPolyTime
      (fun p : (Nat × Nat) × List Nat => recoverCoverProfile notion p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encNat)) (encList encRat) := by
  cases notion <;> simp [recoverCoverProfile, profileFactor] <;> fun_prop

end ProbMetricDimProof.Hardness.Unified
