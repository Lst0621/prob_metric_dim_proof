import ProbMetricDimProof.Complexity.BreadthFirstDistances
import ProbMetricDimProof.Complexity.PermutationWitness
import ProbMetricDimProof.Complexity.ResolvingCounts
import CslibFrontier.Computability.Complexity.Classes.SharpP.Relation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary

/-! The subset and ordering witnesses of the paper's Proposition 7.3. -/

namespace ProbMetricDimProof.Counting

open Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

private def decodeWitnessOrder (n : ℕ) (word : List Bool) : List ℕ :=
  (List.range n).map fun i => Cslib.Matrix.binaryEntry 1 n word i 0

private def encodeWitnessOrder (n : ℕ) (order : List ℕ) : List Bool :=
  Cslib.Matrix.toBinary (w := n) (rows := n) (cols := 1) (fun i _ => order.getD i.val 0)

private theorem length_encodeWitnessOrder (n : ℕ) (order : List ℕ) :
    (encodeWitnessOrder n order).length = n * n := by simp [encodeWitnessOrder]

private theorem decode_encodeWitnessOrder (n : ℕ) (order : List ℕ) (hlen : order.length = n)
    (hbound : ∀ i ∈ order, i < n) :
    decodeWitnessOrder n (encodeWitnessOrder n order) = order := by
  apply List.ext_get
  · simp [decodeWitnessOrder, hlen]
  · intro i hi hj
    have hi' : i < n := by simpa [decodeWitnessOrder] using hi
    let M : Matrix (Fin n) (Fin 1) (ZMod (2 ^ n)) := fun j _ => order.getD j.val 0
    have he := congrArg ZMod.val (Cslib.Matrix.binaryEntry_toBinary M ⟨i, hi'⟩ 0)
    have hlt : order.getD i 0 < 2 ^ n := by
      have hm := hbound order[i] (List.getElem_mem hj)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact hm.trans Nat.lt_two_pow_self
    have hm : (M ⟨i, hi'⟩ 0).val = order.getD i 0 := by
      change ((order.getD i 0 : ℕ) : ZMod (2 ^ n)).val = _
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    simp only [ZMod.val_natCast, Fin.val_zero, hm,
      Nat.mod_eq_of_lt (Cslib.Matrix.binaryEntry_lt 1 n (Cslib.Matrix.toBinary M) i 0)] at he
    simpa [decodeWitnessOrder, encodeWitnessOrder, List.getD, hi', hj, M] using he

private theorem encode_decodeWitnessOrder (n : ℕ) (word : List Bool) (hlen : word.length = n * n) :
    encodeWitnessOrder n (decodeWitnessOrder n word) = word := by
  have hM : (fun (i : Fin n) (_ : Fin 1) => ((decodeWitnessOrder n word).getD i.val 0 : ZMod (2 ^ n))) =
      Cslib.Matrix.ofBinary n 1 n word := by
    funext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [Cslib.Matrix.ofBinary_apply]
    simp [decodeWitnessOrder, List.getD, i.isLt]
  unfold encodeWitnessOrder
  rw [hM, Cslib.Matrix.toBinary_ofBinary (by simpa using hlen)]

@[fun_prop] private theorem polyTime_decodeWitnessOrder :
    ComputableInPolyTime (fun p : ℕ × List Bool => decodeWitnessOrder p.1 p.2)
      (encProd encUnary encBits) (encList encNat) := by
  unfold decodeWitnessOrder
  fun_prop

private theorem polyTime_breadthObservationRows (notion : PdimNotion) :
    ComputableInPolyTime (fun A => infinityRows notion A (breadthDistanceTable A))
      adjacencyEncoding tableEncoding :=
  (polyTime_infinityRows notion).comp (ComputableInPolyTime.id'.prod polyTime_breadthDistanceTable)

/-- Read the subset as its bit mask and each ordering entry as an `n`-bit integer.
The distance table is computed deterministically from the input. -/
def verifyPermutationWitness (notion : PdimNotion) (A : List (List Bool)) (word : List Bool) : Bool :=
  let n := A.length
  let mask := word.take n
  let order := decodeWitnessOrder n (word.drop n)
  rectangularNonresolving n (infinityRows notion A (breadthDistanceTable A)) mask &&
    verifyWitnessOrder n mask order

set_option backward.isDefEq.respectTransparency true in
@[fun_prop] theorem polyTime_verifyPermutationWitness (notion : PdimNotion) :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => verifyPermutationWitness notion p.1 p.2)
      adjacencyWordEncoding encBool := by
  have hA := ComputableInPolyTime.fst adjacencyEncoding encBits
  have hW := ComputableInPolyTime.snd adjacencyEncoding encBits
  have hn := polyTime_adjacencyOrder hA
  have hm := ComputableInPolyTime.bitsTakeWithInput hW hn
  have hp := polyTime_decodeWitnessOrder.comp
    (hn.prod (ComputableInPolyTime.bitsDropWithInput hW hn))
  have hrows := (polyTime_breadthObservationRows notion).comp hA
  have hcheck := ComputableInPolyTime.bool_and'
    (polyTime_rectangularNonresolving.comp ((hn.prod hrows).prod hm))
    (polyTime_verifyWitnessOrder.comp ((hn.prod hm).prod hp))
  simpa only [verifyPermutationWitness, Function.comp_apply] using hcheck

private def pairWitnessLength (A : List (List Bool)) : ℕ := A.length + A.length * A.length

def permutationWitnessCount (notion : PdimNotion) (A : List (List Bool)) : ℕ :=
  acceptCount (fun p => verifyPermutationWitness notion p.1 p.2) A (pairWitnessLength A)

theorem permutationWitnessCount_mem_SharpP (notion : PdimNotion) :
    permutationWitnessCount notion ∈ SharpP adjacencyEncoding := by
  have hw := polyTime_verifyPermutationWitness notion
  have hweight : ComputableInPolyTime
      (fun p : List (List Bool) × List Bool => if verifyPermutationWitness notion p.1 p.2 then 1 else 0)
      adjacencyWordEncoding encNat := hw.ite' (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
  have hlen : ComputableInPolyTime pairWitnessLength adjacencyEncoding encUnary := by
    unfold pairWitnessLength adjacencyEncoding
    fun_prop
  change (fun A => acceptCount (fun p => verifyPermutationWitness notion p.1 p.2)
    A (pairWitnessLength A)) ∈ SharpP adjacencyEncoding
  simpa only [acceptCount, Finset.sum_boole, Nat.cast_id] using
    SharpP.sum_bits_mem (mem_SharpP_of_polyTime hweight) hlen

private def ValidOrder (n : ℕ) (rows : List (List ℕ)) (mask : Fin n → Bool) :=
  {π : List ℕ // rectangularNonresolving n rows (List.ofFn mask) = true ∧
    verifyWitnessOrder n (List.ofFn mask) π = true}

private instance finiteValidOrder (n : ℕ) (rows : List (List ℕ)) (mask : Fin n → Bool) :
    Finite (ValidOrder n rows mask) := by
  let f (p : ValidOrder n rows mask) (i : Fin n) : ℕ := p.val.getD i.val 0
  let g (p : ValidOrder n rows mask) (i : Fin n) : Fin n :=
    ⟨f p i, by
      have hi : i.val < p.val.length := by rw [verifyWitnessOrder_length p.property.2]; exact i.isLt
      apply verifyWitnessOrder_mem_lt p.property.2
      simp only [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi⟩
  apply Finite.of_injective g
  intro a b h
  apply Subtype.ext
  apply List.ext_get
  · rw [verifyWitnessOrder_length a.property.2, verifyWitnessOrder_length b.property.2]
  · intro i ha hb
    have hi : i < n := by simpa only [verifyWitnessOrder_length a.property.2] using ha
    have he := congrArg (fun s : Fin n → Fin n => (s ⟨i, hi⟩).val) h
    simpa [g, f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] using he

private theorem card_validOrder (n : ℕ) (rows : List (List ℕ)) (mask : Fin n → Bool) :
    Nat.card (ValidOrder n rows mask) = rectangularSubsetWeight n rows (List.ofFn mask) := by
  classical
  by_cases hr : rectangularNonresolving n rows (List.ofFn mask) = true
  · let e : ValidOrder n rows mask ≃ {π : List ℕ // verifyWitnessOrder n (List.ofFn mask) π = true} :=
      Equiv.subtypeEquivRight (fun _ => and_iff_right hr)
    rw [Nat.card_congr e, card_witnessOrders_ofFn]
    have hlen : (List.ofFn mask).length ≤ n := by simp
    simp only [rectangularSubsetWeight, hr, List.take_of_length_le hlen,
      countP_ofFn_eq_card_boolMask, and_true]
  · have : IsEmpty (ValidOrder n rows mask) := ⟨fun w => hr w.property.1⟩
    simp [rectangularSubsetWeight, hr]

private theorem take_mask_append {n : ℕ} (mask : Fin n → Bool) (tail : List Bool) :
    (List.ofFn mask ++ tail).take n = List.ofFn mask := by
  rw [List.take_append_of_le_length (by simp)]
  exact List.take_of_length_le (by simp)

private theorem drop_mask_append {n : ℕ} (mask : Fin n → Bool) (tail : List Bool) :
    (List.ofFn mask ++ tail).drop n = tail :=
  List.drop_left' List.length_ofFn

private theorem encodeWitness_injective {n : ℕ} {rows : List (List ℕ)} :
    Function.Injective (fun p : Σ mask : Fin n → Bool, ValidOrder n rows mask =>
      List.ofFn p.1 ++ encodeWitnessOrder n p.2.val) := by
  rintro ⟨m, a⟩ ⟨m', b⟩ h
  have hm' : m = m' := List.ofFn_injective (by
    simpa only [take_mask_append] using congrArg (List.take n) h)
  subst m'
  have htail := List.append_cancel_left h
  have hp := congrArg (decodeWitnessOrder n) htail
  rw [decode_encodeWitnessOrder _ _ (verifyWitnessOrder_length a.property.2)
    (fun _ => verifyWitnessOrder_mem_lt a.property.2),
    decode_encodeWitnessOrder _ _ (verifyWitnessOrder_length b.property.2)
    (fun _ => verifyWitnessOrder_mem_lt b.property.2)] at hp
  exact congrArg (Sigma.mk m) (Subtype.ext hp)

private theorem permutationWitnessCount_eq_tableCount (notion : PdimNotion) (A : List (List Bool)) :
    permutationWitnessCount notion A =
      rectangularTableCount A.length (infinityRows notion A (breadthDistanceTable A)) := by
  classical
  let n := A.length
  let rows := infinityRows notion A (breadthDistanceTable A)
  let R : List (List Bool) → List Bool → Prop := fun B w =>
    w.length = pairWitnessLength B ∧ verifyPermutationWitness notion B w = true
  have hR : permutationWitnessCount notion A = searchCount R A :=
    (searchCount_eq_acceptCount (a := A) (fun _ => Iff.rfl)).symm
  rw [hR, searchCount]
  have hcard : Nat.card (Σ mask : Fin n → Bool, ValidOrder n rows mask) = Nat.card {w // R A w} := by
    apply Nat.card_eq_of_bijective
      (fun p : Σ mask : Fin n → Bool, ValidOrder n rows mask =>
        (⟨List.ofFn p.1 ++ encodeWitnessOrder n p.2.val, by
          refine ⟨by simp [pairWitnessLength, n, length_encodeWitnessOrder], ?_⟩
          change (rectangularNonresolving n rows ((List.ofFn p.1 ++ _).take n) &&
            verifyWitnessOrder n ((List.ofFn p.1 ++ _).take n)
              (decodeWitnessOrder n ((List.ofFn p.1 ++ _).drop n))) = true
          rw [take_mask_append, drop_mask_append, decode_encodeWitnessOrder n _ (verifyWitnessOrder_length p.2.property.2)
            (fun _ => verifyWitnessOrder_mem_lt p.2.property.2)]
          rw [Bool.and_eq_true]
          exact p.2.property⟩ : {w // R A w}))
    constructor
    · intro a b he
      exact encodeWitness_injective (congrArg Subtype.val he)
    · rintro ⟨word, hlen, hv⟩
      have hp : n ≤ word.length := by
        change word.length = n + n * n at hlen
        omega
      let mask : Fin n → Bool := fun i => word.getD i.val false
      have hm : List.ofFn mask = word.take n := by
        apply List.ext_get
        · simp [List.length_take, Nat.min_eq_left hp]
        · intro i hi hj
          have hin : i < n := by simpa using hi
          have hiw : i < word.length := hin.trans_le hp
          simp [mask, List.getD, hiw]
      let π := decodeWitnessOrder n (word.drop n)
      have hπ : rectangularNonresolving n rows (List.ofFn mask) = true ∧
          verifyWitnessOrder n (List.ofFn mask) π = true := by
        rw [hm]
        simpa only [verifyPermutationWitness, Bool.and_eq_true] using hv
      refine ⟨⟨mask, ⟨π, hπ⟩⟩, Subtype.ext ?_⟩
      change List.ofFn mask ++ encodeWitnessOrder n π = word
      rw [hm, encode_decodeWitnessOrder]
      · exact List.take_append_drop n word
      · rw [List.length_drop, hlen]
        simp [pairWitnessLength, n]
  rw [← hcard, Nat.card_sigma, rectangularTableCount]
  exact Finset.sum_congr rfl fun w _ => card_validOrder n rows w

theorem permutationWitnessCount_eq (notion : PdimNotion) (A : List (List Bool)) :
    permutationWitnessCount notion A = scaledInfinityAdjacencyPdim notion A := by
  rw [permutationWitnessCount_eq_tableCount, breadthDistanceTable_eq, ← scaledInfinityAdjacencyPdim_eq_tableCount]

/-- Proposition 7.3(i) via one witness per non-resolving subset and qualifying vertex ordering. -/
theorem scaledInfinityAdjacencyPdim_mem_SharpP_permutation (notion : PdimNotion) :
    scaledInfinityAdjacencyPdim notion ∈ SharpP adjacencyEncoding := by
  rw [← funext (permutationWitnessCount_eq notion)]
  exact permutationWitnessCount_mem_SharpP notion

/-- Proposition 7.3(ii) with a subset witness and deterministic distance computation. -/
theorem resolvingCoefficient_mem_SharpP_breadthFirst (notion : PdimNotion) :
    resolvingCoefficient notion ∈ SharpP coefficientEncoding := by
  have hrows := (polyTime_breadthObservationRows notion).comp
    (ComputableInPolyTime.fst adjacencyEncoding encUnary)
  have hn := polyTime_adjacencyOrder (ComputableInPolyTime.fst adjacencyEncoding encUnary)
  have hcount := SharpP.comp_mem rectangularCoefficientCount_mem_SharpP
    ((hn.prod (ComputableInPolyTime.snd adjacencyEncoding encUnary)).prod hrows)
  refine (show (fun p : List (List Bool) × ℕ =>
      rectangularCoefficientCount p.1.length p.2 (infinityRows notion p.1 (breadthDistanceTable p.1))) =
      resolvingCoefficient notion from funext fun p => ?_) ▸ hcount
  rw [breadthDistanceTable_eq, rectangularCoefficientCount_extended]

/-- Proposition 7.3(iii) with a subset witness and deterministic distance computation. -/
theorem resolvingSetCount_mem_SharpP_breadthFirst (notion : PdimNotion) :
    resolvingSetCount notion ∈ SharpP adjacencyEncoding := by
  have hcount := SharpP.comp_mem rectangularResolvingCount_mem_SharpP
    ((polyTime_adjacencyOrder ComputableInPolyTime.id').prod (polyTime_breadthObservationRows notion))
  refine (show (fun A => rectangularResolvingCount A.length (infinityRows notion A (breadthDistanceTable A))) =
      resolvingSetCount notion from funext fun A => ?_) ▸ hcount
  rw [breadthDistanceTable_eq, rectangularResolvingCount_extended]

end ProbMetricDimProof.Counting
