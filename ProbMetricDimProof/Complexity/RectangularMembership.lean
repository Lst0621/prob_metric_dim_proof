import ProbMetricDimProof.Complexity.MatrixMembership

set_option backward.isDefEq.respectTransparency true

/-!
# Counting with different numbers of objects and landmarks

The number of sampled vertices is explicit. Rows enumerate the objects being
resolved, so edge and mixed systems need not have square observation tables.
The old square-table interface is retained unchanged.
-/

namespace ProbMetricDimProof.Counting

open Turing.MultiTapeTM Cslib.Complexity
open scoped BigOperators

def rectangularNonresolving (n : Nat) (D : List (List Nat)) (w : List Bool) : Bool :=
  (List.range D.length).any fun x =>
    (List.range D.length).any fun y =>
      !(x == y) && (List.range n).all fun s =>
        !(w.getD s false) || entry D x s == entry D y s

def rectangularSubsetWeight (n : Nat) (D : List (List Nat)) (w : List Bool) : Nat :=
  let k := (w.take n).countP id
  if k < n ∧ rectangularNonresolving n D w then
    k.factorial * (n - 1 - k).factorial
  else 0

def rectangularTableCount (n : Nat) (D : List (List Nat)) : Nat :=
  ∑ w : Fin n → Bool, rectangularSubsetWeight n D (List.ofFn w)

def rectangularObservationSystem (n : Nat) (D : List (List Nat)) :
    ResolverSystem (Fin n) (Fin D.length) := ⟨fun s x => entry D x s⟩

instance (n : Nat) (D : List (List Nat)) :
    DecidablePred (rectangularObservationSystem n D).Resolving := fun _ => by
  unfold ResolverSystem.Resolving ResolverSystem.Separates
  infer_instance

theorem rectangularNonresolving_ofFn (n : Nat) (D : List (List Nat)) (w : Fin n → Bool) :
    rectangularNonresolving n D (List.ofFn w) = true ↔
      ¬ (rectangularObservationSystem n D).Resolving (boolMaskEquivFinset w) := by
  simp only [rectangularNonresolving, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne, Bool.or_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, h⟩ hres
    obtain ⟨s, hs, hsep⟩ := hres ⟨x, hx⟩ ⟨y, hy⟩ (by
      intro heq
      exact hxy (congrArg Fin.val heq))
    have heq := h s s.isLt
    have hw := (mem_boolMaskEquivFinset w s).mp hs
    simp only [List.getD, List.getElem?_ofFn, s.isLt, ↓reduceDIte, Option.getD_some] at heq
    rw [hw] at heq
    exact hsep (heq.resolve_left (by decide))
  · intro hnon
    simp only [ResolverSystem.Resolving, ResolverSystem.Separates] at hnon
    push Not at hnon
    obtain ⟨x, y, hxy, h⟩ := hnon
    refine ⟨x.val, x.isLt, y.val, y.isLt, ?_, ?_⟩
    · intro heq
      exact hxy (Fin.ext heq)
    · intro s hs
      have hget : (List.ofFn w).getD s false = w ⟨s, hs⟩ := by
        simp [List.getD, hs]
      rw [hget]
      by_cases hw : w ⟨s, hs⟩ = true
      · exact Or.inr (h ⟨s, hs⟩ ((mem_boolMaskEquivFinset _ _).mpr hw))
      · exact Or.inl (Bool.eq_false_iff.mpr hw)

private theorem mask_count {n : Nat} (w : Fin n → Bool) :
    (List.ofFn w).countP id = (boolMaskEquivFinset w).card := by
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp [boolMaskEquivFinset]

theorem rectangularSubsetWeight_ofFn (n : Nat) (D : List (List Nat)) (w : Fin n → Bool) :
    rectangularSubsetWeight n D (List.ofFn w) =
      subsetWitnessCount (rectangularObservationSystem n D).Resolving
        (boolMaskEquivFinset w) := by
  have hlen : (List.ofFn w).length ≤ n := by simp
  rw [rectangularSubsetWeight, List.take_of_length_le hlen, mask_count]
  simp only [subsetWitnessCount, Fintype.card_fin, rectangularNonresolving_ofFn]

theorem factorial_mul_pdimClosedForm_rectangular (n : Nat) (D : List (List Nat)) :
    ((n - 1).factorial : Rat) *
      pdimClosedForm (Fin n) (rectangularObservationSystem n D).Resolving =
        (rectangularTableCount n D : Rat) := by
  have h := sum_mask_subsetWitnessCount (rectangularObservationSystem n D).Resolving
  simp only [Fintype.card_fin] at h
  rw [rectangularTableCount]
  simp_rw [rectangularSubsetWeight_ofFn]
  rw [h]
  simpa only [Fintype.card_fin] using
    factorial_mul_pdimClosedForm (rectangularObservationSystem n D).Resolving

abbrev rectangularTableEncoding := encPair encUnary tableEncoding

@[fun_prop]
theorem polyTime_rectangularNonresolving :
    ComputableInPolyTime
      (fun p : (Nat × List (List Nat)) × List Bool =>
        rectangularNonresolving p.1.1 p.1.2 p.2)
      (encPair rectangularTableEncoding encBits) encBool := by
  unfold rectangularNonresolving entry rectangularTableEncoding tableEncoding
  fun_prop

@[fun_prop]
theorem polyTime_rectangularSubsetWeight :
    ComputableInPolyTime
      (fun p : (Nat × List (List Nat)) × List Bool =>
        rectangularSubsetWeight p.1.1 p.1.2 p.2)
      (encPair rectangularTableEncoding encBits) encNat := by
  have hn : ComputableInPolyTime
      (fun p : (Nat × List (List Nat)) × List Bool => p.1.1)
      (encPair rectangularTableEncoding encBits) encUnary := by
    unfold rectangularTableEncoding
    fun_prop
  have hk : ComputableInPolyTime
      (fun p : (Nat × List (List Nat)) × List Bool => (p.2.take p.1.1).countP id)
      (encPair rectangularTableEncoding encBits) encUnary := by
    fun_prop
  have hremaining : ComputableInPolyTime
      (fun p : (Nat × List (List Nat)) × List Bool => p.1.1 - 1 - (p.2.take p.1.1).countP id)
      (encPair rectangularTableEncoding encBits) encUnary := by
    fun_prop
  have hf := ComputableInPolyTime.binary_factorial.comp hk
  have hg := ComputableInPolyTime.binary_factorial.comp hremaining
  have hnon := polyTime_rectangularNonresolving
  have hc : ComputableInPolyTime
      (fun p : (Nat × List (List Nat)) × List Bool =>
        decide ((p.2.take p.1.1).countP id < p.1.1) &&
          rectangularNonresolving p.1.1 p.1.2 p.2)
      (encPair rectangularTableEncoding encBits) encBool := by fun_prop
  have hm : ComputableInPolyTime
      (fun p : (Nat × List (List Nat)) × List Bool =>
        ((p.2.take p.1.1).countP id).factorial *
          (p.1.1 - 1 - (p.2.take p.1.1).countP id).factorial)
      (encPair rectangularTableEncoding encBits) encNat := by fun_prop
  simpa only [rectangularSubsetWeight, Bool.and_eq_true, decide_eq_true_eq] using
    hc.ite' hm (ComputableInPolyTime.const 0)

theorem rectangularTableCount_mem_SharpP :
    (fun p : Nat × List (List Nat) => rectangularTableCount p.1 p.2) ∈
      SharpP rectangularTableEncoding := by
  exact SharpP.sum_bits_mem (mem_SharpP_of_polyTime polyTime_rectangularSubsetWeight) (by
    unfold rectangularTableEncoding
    fun_prop)

end ProbMetricDimProof.Counting
