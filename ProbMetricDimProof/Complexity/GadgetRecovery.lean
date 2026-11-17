import ProbMetricDimProof.Complexity.InterpolationAlgorithm
import ProbMetricDimProof.Complexity.ReductionBounds

/-!
# Recovering vertex-cover counts from scaled gadget answers

This is a concrete decoder with a multi-tape polynomial-time certificate.
Its inputs are vertex and edge counts in unary and oracle answers in binary.
Correctness is proved for answers equal to `(n - 1)! * pdim` of the gadget
queries. `Complexity.CoverReduction` supplies the encoded adjacency queries and
their time certificates. `Complexity.PermanentCoverReduction` proves source
hardness, and `Complexity.Completeness` gives the complete Turing theorem.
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

def recoverCoverConstraint (M m₀ : Nat) (values : List Nat) : Rat :=
  1 + rationalSum (solveRequiredProfile M m₀
    ((List.range M).map fun j => normalizeGadgetAnswer (m₀ + j + M) (values.getD j 0)))

variable {α ε : Type*} [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε]
attribute [local instance] Classical.propDecidable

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

/-- Decode one repeated-edge constraint count from its consecutive gadget queries. -/
theorem recoverCoverConstraint_eq (D : EdgeList α ε) (m₀ : Nat)
    (q : Fin (Fintype.card (α ⊕ ε)) → Nat)
    (h : ∀ j : Fin (Fintype.card (α ⊕ ε)),
      ∃ c : LandmarkCode α ε (m₀ + j.val),
        (((2 * (m₀ + j.val + Fintype.card (α ⊕ ε))).factorial : Nat) : Rat) *
          pdimClosedForm (GadgetVertex α ε (m₀ + j.val))
            (vertexSystem (gadgetGraph D c)).Resolving = (q j : Rat)) :
    recoverCoverConstraint (Fintype.card (α ⊕ ε)) m₀ (List.ofFn q) =
      (coverConstraintCount D : Rat) := by
  let M := Fintype.card (α ⊕ ε)
  let a : Nat → Rat := fun k => (resolvingCount (α ⊕ ε) (coverConstraint D) k : Rat)
  have hvalues : (List.range M).map (fun j =>
      normalizeGadgetAnswer (m₀ + j + M) ((List.ofFn q).getD j 0)) =
      List.ofFn (fun j : Fin M => ∑ k ∈ Finset.range M,
        a k / (Nat.choose (m₀ + j.val + M - 1) (m₀ + j.val + k) : Rat)) := by
    rw [map_range_eq_ofFn]
    congr 1
    funext j
    rw [List.getD_ofFn]
    obtain ⟨c, hc⟩ := h j
    have hjM := j.isLt
    simpa only [M, a] using
      normalizeGadgetAnswer_eq D c (by dsimp [M] at hjM ⊢; omega) (q j) hc
  change 1 + rationalSum (solveRequiredProfile M m₀ _) = _
  rw [hvalues, solveRequiredProfile_eq, rationalSum_eq_sum, List.sum_ofFn,
    Fin.sum_univ_eq_sum_range]
  have hcount := card_filter_eq_sum_resolvingCount (coverConstraint D)
  rw [Finset.sum_range_succ, resolvingCount_top _ (coverConstraint_univ D)] at hcount
  simp only [coverConstraintCount]
  dsimp [a, M]
  exact_mod_cast (show 1 + ∑ k ∈ Finset.range (Fintype.card (α ⊕ ε)),
      resolvingCount (α ⊕ ε) (coverConstraint D) k =
        ((Finset.univ : Finset (Finset (α ⊕ ε))).filter (coverConstraint D)).card by omega)

/-- Recover the vertex-cover count from a rectangular list of scaled oracle answers. -/
def recoverVertexCover (v e : Nat) (answers : List (List Nat)) : Rat :=
  recoverTopCoefficient e ((List.range (e + 1)).map fun r =>
    recoverCoverConstraint (v + e * (r + 1)) (landmarkBase v e) (answers.getD r []))

theorem recoverVertexCover_eq (D : EdgeList α ε)
    (q : (r : Fin (Fintype.card ε + 1)) →
      Fin (Fintype.card (α ⊕ (ε × Fin (r.val + 1)))) → Nat)
    (h : ∀ (r : Fin (Fintype.card ε + 1))
      (j : Fin (Fintype.card (α ⊕ (ε × Fin (r.val + 1))))),
      ∃ c : LandmarkCode α (ε × Fin (r.val + 1))
        (landmarkBase (Fintype.card α) (Fintype.card ε) + j.val),
        (((2 * (landmarkBase (Fintype.card α) (Fintype.card ε) + j.val +
            Fintype.card (α ⊕ (ε × Fin (r.val + 1))))).factorial : Nat) : Rat) *
          pdimClosedForm _ (vertexSystem (gadgetGraph (D.copies (r.val + 1)) c)).Resolving =
            (q r j : Rat)) :
    recoverVertexCover (Fintype.card α) (Fintype.card ε)
        (List.ofFn fun r => List.ofFn (q r)) = (D.vertexCoverCount : Rat) := by
  rw [recoverVertexCover]
  have hvalues : (List.range (Fintype.card ε + 1)).map (fun r =>
      recoverCoverConstraint (Fintype.card α + Fintype.card ε * (r + 1))
        (landmarkBase (Fintype.card α) (Fintype.card ε))
        ((List.ofFn fun r => List.ofFn (q r)).getD r [])) =
      List.ofFn (fun r : Fin (Fintype.card ε + 1) =>
        (coverConstraintCount (D.copies (r.val + 1)) : Rat)) := by
    rw [map_range_eq_ofFn]
    congr 1
    funext r
    rw [List.getD_ofFn]
    have hc := recoverCoverConstraint_eq (D.copies (r.val + 1))
      (landmarkBase (Fintype.card α) (Fintype.card ε)) (q r) (h r)
    simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using hc
  rw [hvalues, recoverTopCoefficient_coverConstraint]

@[fun_prop]
theorem polyTime_harmonicAlgorithm :
    ComputableInPolyTime harmonicAlgorithm encUnary encRat := by
  unfold harmonicAlgorithm
  fun_prop

@[fun_prop]
theorem polyTime_normalizeGadgetAnswer :
    ComputableInPolyTime (fun p : Nat × Nat => normalizeGadgetAnswer p.1 p.2)
      (encPair encUnary encNat) encRat := by
  unfold normalizeGadgetAnswer
  fun_prop

@[fun_prop]
theorem polyTime_recoverCoverConstraint :
    ComputableInPolyTime (fun p : (Nat × Nat) × List Nat =>
      recoverCoverConstraint p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encNat)) encRat := by
  unfold recoverCoverConstraint
  apply ComputableInPolyTime.rat_add' (ComputableInPolyTime.const (1 : Rat))
  apply polyTime_rationalSum.comp
  apply polyTime_solveRequiredProfile' (by fun_prop) (by fun_prop)
  fun_prop

@[fun_prop]
theorem polyTime_recoverCoverConstraint' {X : Type} {enc : X ↪ List Bool}
    {M m₀ : X → Nat} {values : X → List Nat}
    (hM : ComputableInPolyTime M enc encUnary)
    (hm₀ : ComputableInPolyTime m₀ enc encUnary)
    (hvalues : ComputableInPolyTime values enc (encList encNat)) :
    ComputableInPolyTime (fun x => recoverCoverConstraint (M x) (m₀ x) (values x))
      enc encRat :=
  polyTime_recoverCoverConstraint.comp (g := fun x => ((M x, m₀ x), values x))
    ((hM.prod hm₀).prod hvalues)

@[fun_prop]
theorem polyTime_landmarkBase :
    ComputableInPolyTime (fun p : Nat × Nat => landmarkBase p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold landmarkBase
  fun_prop

/-- Polynomial-time postprocessing of the complete list of binary oracle answers. -/
theorem polyTime_recoverVertexCover :
    ComputableInPolyTime (fun p : (Nat × Nat) × List (List Nat) =>
      recoverVertexCover p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encList encNat))) encRat := by
  unfold recoverVertexCover
  apply polyTime_recoverTopCoefficient.comp (g := fun p : (Nat × Nat) × List (List Nat) => (p.1.2,
    (List.range (p.1.2 + 1)).map fun r =>
      recoverCoverConstraint (p.1.1 + p.1.2 * (r + 1)) (landmarkBase p.1.1 p.1.2)
        (p.2.getD r [])))
  apply ComputableInPolyTime.prod (by fun_prop)
  apply ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop)
  apply polyTime_recoverCoverConstraint'
  · fun_prop
  · exact polyTime_landmarkBase.comp
      (g := fun p : ((Nat × Nat) × List (List Nat)) × Nat => p.1.1) (by fun_prop)
  · fun_prop

end ProbMetricDimProof.Hardness
