import ProbMetricDimProof.Complexity.RationalArithmetic
import ProbMetricDimProof.Complexity.GadgetPDim

/-!
# Recovering the cover-constraint profile from scaled gadget answers

This is a concrete decoder with a multi-tape polynomial-time certificate. Its inputs are the
profile length and landmark base in unary and the oracle answers in binary. For answers equal to
`(n - 1)! * pdim` of the consecutive gadget queries, it returns the whole profile of the cover
constraint. `Complexity.GadgetQuery` identifies the answers of the actual graph oracle.
-/

namespace ProbMetricDimProof.Hardness

open Turing.MultiTapeTM
open ProbMetricDimProof.Graph
open scoped BigOperators

def harmonicAlgorithm (n : Nat) : Rat :=
  rationalSum ((List.range n).map fun i => 1 / ((i + 1 : Nat) : Rat))

theorem harmonicAlgorithm_eq (n : Nat) : harmonicAlgorithm n = harmonic n := by
  rw [harmonicAlgorithm, rationalSum_eq_sum, ← List.sum_toFinset _ List.nodup_range]
  simp [harmonic, one_div, List.toFinset_range]

/-- Remove factorial scaling and the known affine term in a gadget answer. -/
def normalizeGadgetAnswer (K q : Nat) : Rat :=
  (K : Rat) * harmonicAlgorithm K -
    ((2 * K : Nat) : Rat) / ((2 * K + 1 : Nat) : Rat) *
      (q : Rat) / ((2 * K).factorial : Rat)

/-- Solve for the cover-constraint profile from `M` consecutive normalized answers. -/
def recoverCoverProfile (M m₀ : Nat) (values : List Nat) : List Rat :=
  solveRequiredProfile M m₀
    ((List.range M).map fun j => normalizeGadgetAnswer (m₀ + j + M) (values.getD j 0))

variable {α ε : Type*} [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε]

open Classical in
theorem normalizeGadgetAnswer_eq (D : EdgeList α ε) {m : Nat}
    (c : LandmarkCode α ε m) (hpos : 0 < m + Fintype.card (α ⊕ ε)) (q : Nat)
    (hq : (((2 * (m + Fintype.card (α ⊕ ε))).factorial : Nat) : Rat) *
      pdimClosedForm (GadgetVertex α ε m)
        (vertexSystem (gadgetGraph D c)).Resolving = (q : Rat)) :
    normalizeGadgetAnswer (m + Fintype.card (α ⊕ ε)) q =
      ∑ k ∈ Finset.range (Fintype.card (α ⊕ ε)),
        (resolvingCount (α ⊕ ε) (coverConstraint D) k : Rat) /
          (Nat.choose (m + Fintype.card (α ⊕ ε) - 1) (m + k) : Rat) := by
  have hf : (((2 * (m + Fintype.card (α ⊕ ε))).factorial : Nat) : Rat) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have hK : ((2 * (m + Fintype.card (α ⊕ ε)) : Nat) : Rat) ≠ 0 := by
    exact_mod_cast (by omega : 2 * (m + Fintype.card (α ⊕ ε)) ≠ 0)
  have hN : ((2 * (m + Fintype.card (α ⊕ ε)) + 1 : Nat) : Rat) ≠ 0 := by positivity
  rw [normalizeGadgetAnswer, harmonicAlgorithm_eq, ← hq,
    gadget_pdimClosedForm D c hpos]
  field_simp
  ring

open Classical in
/-- The decoder returns the exact profile from the answers to the consecutive gadget queries. -/
theorem recoverCoverProfile_eq (D : EdgeList α ε) {M : Nat} (hM : Fintype.card (α ⊕ ε) = M)
    (m₀ : Nat) (q : Nat → Nat)
    (h : ∀ j < M, ∃ c : LandmarkCode α ε (m₀ + j),
      (((2 * (m₀ + j + M)).factorial : Nat) : Rat) *
        pdimClosedForm (GadgetVertex α ε (m₀ + j))
          (vertexSystem (gadgetGraph D c)).Resolving = (q j : Rat)) :
    recoverCoverProfile M m₀ ((List.range M).map q) =
      (List.range M).map fun k => (resolvingCount (α ⊕ ε) (coverConstraint D) k : Rat) := by
  subst hM
  let a : Nat → Rat := fun k => (resolvingCount (α ⊕ ε) (coverConstraint D) k : Rat)
  have hvalues : (List.range (Fintype.card (α ⊕ ε))).map (fun j =>
      normalizeGadgetAnswer (m₀ + j + Fintype.card (α ⊕ ε))
        (((List.range (Fintype.card (α ⊕ ε))).map q).getD j 0)) =
      List.ofFn (fun j : Fin (Fintype.card (α ⊕ ε)) => ∑ k ∈ Finset.range (Fintype.card (α ⊕ ε)),
        a k / (Nat.choose (m₀ + j.val + Fintype.card (α ⊕ ε) - 1) (m₀ + j.val + k) : Rat)) := by
    rw [map_range_eq_ofFn]
    congr 1
    funext j
    rw [List.getD_map_range _ _ j.isLt]
    obtain ⟨c, hc⟩ := h j j.isLt
    exact normalizeGadgetAnswer_eq D c (by have := j.isLt; omega) (q j) hc
  rw [recoverCoverProfile, hvalues, solveRequiredProfile_eq, map_range_eq_ofFn]

@[fun_prop]
theorem polyTime_harmonicAlgorithm :
    ComputableInPolyTime harmonicAlgorithm encUnary encRat := by
  unfold harmonicAlgorithm
  fun_prop

@[fun_prop]
theorem polyTime_normalizeGadgetAnswer :
    ComputableInPolyTime (fun p : Nat × Nat => normalizeGadgetAnswer p.1 p.2)
      (encProd encUnary encNat) encRat := by
  unfold normalizeGadgetAnswer
  fun_prop

@[fun_prop]
theorem polyTime_recoverCoverProfile :
    ComputableInPolyTime (fun p : (Nat × Nat) × List Nat => recoverCoverProfile p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList encNat)) (encList encRat) := by
  unfold recoverCoverProfile
  apply polyTime_solveRequiredProfile' (by fun_prop) (by fun_prop)
  fun_prop

@[fun_prop]
theorem polyTime_recoverCoverProfile' {X : Type} {enc : X ↪ List Bool}
    {M m₀ : X → Nat} {values : X → List Nat}
    (hM : ComputableInPolyTime M enc encUnary)
    (hm₀ : ComputableInPolyTime m₀ enc encUnary)
    (hvalues : ComputableInPolyTime values enc (encList encNat)) :
    ComputableInPolyTime (fun x => recoverCoverProfile (M x) (m₀ x) (values x))
      enc (encList encRat) :=
  polyTime_recoverCoverProfile.comp (g := fun x => ((M x, m₀ x), values x))
    ((hM.prod hm₀).prod hvalues)

end ProbMetricDimProof.Hardness
