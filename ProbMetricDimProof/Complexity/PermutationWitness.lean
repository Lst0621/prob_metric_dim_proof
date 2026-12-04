import ProbMetricDimProof.Complexity.ObservationTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Perm.Subperm

/-! Orderings for the membership proof of Proposition 7.3. -/

namespace ProbMetricDimProof.Counting

open Turing.MultiTapeTM

set_option backward.isDefEq.respectTransparency false

private def markedIndices (n : ℕ) (mask : List Bool) : List ℕ :=
  (List.range n).filter fun i => mask.getD i false

private def missingIndices (n : ℕ) (mask : List Bool) : List ℕ :=
  (List.range n).filter fun i => !(mask.getD i false)

private def reorderCheck (l target : List ℕ) : Bool :=
  (l.length == target.length) && decide l.Nodup && l.all (fun i => target.any (· == i))

private theorem reorderCheck_iff (l target : List ℕ) (ht : target.Nodup) :
    reorderCheck l target = true ↔ l.Perm target := by
  simp only [reorderCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true]
  constructor
  · rintro ⟨⟨hl, hn⟩, hs⟩
    apply (hn.subperm (fun i hi => ?_)).perm_of_length_le hl.ge
    obtain ⟨j, hj, he⟩ := hs i hi
    rwa [he] at hj
  · intro h
    exact ⟨⟨h.length_eq, h.symm.nodup ht⟩, fun i hi => ⟨i, h.subset hi, by simp⟩⟩

private def verifyOrderBlocks (left missing order : List ℕ) : Bool :=
  let a := order.take left.length
  let b := (order.drop left.length).take (missing.length - 1)
  !(missing.isEmpty) && reorderCheck a left && reorderCheck b (missing.take (missing.length - 1)) &&
    decide (order = a ++ b ++ [missing.getD (missing.length - 1) 0])

/-- The prefix lists the marked vertices. The final entry is the largest unmarked
vertex, with every other unmarked vertex in the middle block. -/
def verifyWitnessOrder (n : ℕ) (mask : List Bool) (order : List ℕ) : Bool :=
  verifyOrderBlocks (markedIndices n mask) (missingIndices n mask) order

private theorem filter_lengths (l : List ℕ) (f : ℕ → Bool) :
    (l.filter f).length + (l.filter fun i => !f i).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases h : f i <;> simp [h] at * <;> omega

private theorem marked_missing_lengths (n : ℕ) (mask : List Bool) :
    (markedIndices n mask).length + (missingIndices n mask).length = n := by
  simpa [markedIndices, missingIndices] using filter_lengths (List.range n) (mask.getD · false)

private theorem marked_nodup (n : ℕ) (mask : List Bool) :
    (markedIndices n mask).Nodup := List.nodup_range.filter _

private theorem missing_nodup (n : ℕ) (mask : List Bool) :
    (missingIndices n mask).Nodup := List.nodup_range.filter _

private theorem witnessOrder_iff (n : ℕ) (mask : List Bool) (order : List ℕ) :
    verifyWitnessOrder n mask order = true ↔
      let L := markedIndices n mask
      let U := missingIndices n mask
      U ≠ [] ∧ ∃ a b : List ℕ, a.Perm L ∧ b.Perm U.dropLast ∧
        order = a ++ b ++ [U.getD (U.length - 1) 0] := by
  let L := markedIndices n mask
  let U := missingIndices n mask
  let a := order.take L.length
  let b := (order.drop L.length).take (U.length - 1)
  have hL : L.Nodup := marked_nodup n mask
  have hU : U.dropLast.Nodup := (List.dropLast_sublist U).nodup (missing_nodup n mask)
  change (!(U.isEmpty) && reorderCheck a L && reorderCheck b (U.take (U.length - 1)) &&
    decide (order = a ++ b ++ [U.getD (U.length - 1) 0])) = true ↔ _
  rw [← List.dropLast_eq_take]
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.isEmpty_iff,
    decide_eq_true_eq, reorderCheck_iff a L hL, reorderCheck_iff b U.dropLast hU]
  constructor
  · rintro ⟨⟨⟨hU, ha⟩, hb⟩, he⟩
    exact ⟨hU, a, b, ha, hb, he⟩
  · rintro ⟨hU, l, r, hl, hr, he⟩
    have ha : a = l := by
      dsimp only [a]
      rw [he, ← hl.length_eq, List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length]
    have hb : b = r := by
      dsimp only [b]
      rw [he, ← hl.length_eq, List.append_assoc, List.drop_left,
        ← List.length_dropLast, ← hr.length_eq, List.take_append_of_le_length le_rfl, List.take_length]
    exact ⟨⟨⟨hU, by rwa [ha]⟩, by rwa [hb]⟩, by rw [ha, hb]; exact he⟩

theorem verifyWitnessOrder_length {n : ℕ} {mask : List Bool} {order : List ℕ}
    (h : verifyWitnessOrder n mask order = true) : order.length = n := by
  obtain ⟨hU, a, b, ha, hb, rfl⟩ := (witnessOrder_iff n mask order).mp h
  have h := marked_missing_lengths n mask
  have hpos : 0 < (missingIndices n mask).length := List.length_pos_iff.mpr hU
  simp only [List.length_append, List.length_singleton, ha.length_eq, hb.length_eq, List.length_dropLast]
  omega

theorem verifyWitnessOrder_mem_lt {n : ℕ} {mask : List Bool} {order : List ℕ}
    (h : verifyWitnessOrder n mask order = true) {i : ℕ} (hi : i ∈ order) : i < n := by
  obtain ⟨hU, a, b, ha, hb, rfl⟩ := (witnessOrder_iff n mask order).mp h
  rcases List.mem_append.mp hi with hi | hi
  · rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_range.mp (List.mem_of_mem_filter (ha.subset hi))
    · exact List.mem_range.mp (List.mem_of_mem_filter ((List.dropLast_sublist _).subset (hb.subset hi)))
  · have hlt : (missingIndices n mask).length - 1 < (missingIndices n mask).length := by
      have := List.length_pos_iff.mpr hU
      omega
    replace hi := List.mem_singleton.mp hi
    subst i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.mem_range.mp (List.mem_of_mem_filter (List.getElem_mem hlt))

private theorem last_lookup {l : List ℕ} (h : l ≠ []) :
    l.getD (l.length - 1) 0 = l.getLast h := by
  rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?,
    List.getLast?_eq_some_getLast h, Option.getD_some]

theorem verifyWitnessOrder_last {n : ℕ} {mask : List Bool} {order : List ℕ}
    (h : verifyWitnessOrder n mask order = true) :
    let v := order.getLastD 0
    v < n ∧ mask.getD v false = false ∧ ∀ i < n, mask.getD i false = false → i ≤ v := by
  obtain ⟨hU, a, b, _, _, rfl⟩ := (witnessOrder_iff n mask order).mp h
  simp only [List.getLastD_concat]
  rw [last_lookup hU]
  have hm := List.mem_filter.mp (List.getLast_mem hU)
  refine ⟨List.mem_range.mp hm.1, by simpa using hm.2, ?_⟩
  intro i hi hmask
  have hs : (missingIndices n mask).Pairwise (· ≤ ·) := List.pairwise_le_range.filter _
  apply hs.rel_getLast
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hi, ?_⟩
  rw [hmask]
  rfl

private theorem filter_partition_perm (l : List ℕ) (f : ℕ → Bool) :
    (l.filter f ++ l.filter fun i => !f i).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons i l ih =>
    cases h : f i
    · simpa only [List.filter_cons, h, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
        using List.perm_middle.trans (ih.cons i)
    · simpa [h] using ih.cons i

theorem verifyWitnessOrder_perm {n : ℕ} {mask : List Bool} {order : List ℕ}
    (h : verifyWitnessOrder n mask order = true) : order.Perm (List.range n) := by
  obtain ⟨hU, a, b, ha, hb, rfl⟩ := (witnessOrder_iff n mask order).mp h
  rw [last_lookup hU]
  refine ((ha.append hb).append_right _).trans ?_
  rw [List.append_assoc, List.dropLast_concat_getLast hU]
  exact filter_partition_perm (List.range n) (mask.getD · false)

private theorem card_reorderings (l : List ℕ) (h : l.Nodup) :
    Nat.card {π : List ℕ // π.Perm l} = l.length.factorial := by
  classical
  let e : {π : List ℕ // π.Perm l} ≃ {π // π ∈ l.permutations.toFinset} :=
    Equiv.subtypeEquivRight (by intro π; simp [List.mem_permutations])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup (l.nodup_permutations h), List.length_permutations]

theorem card_witnessOrders (n : ℕ) (mask : List Bool) :
    Nat.card {π : List ℕ // verifyWitnessOrder n mask π = true} =
      if (markedIndices n mask).length < n then
        (markedIndices n mask).length.factorial * (n - 1 - (markedIndices n mask).length).factorial
      else 0 := by
  let L := markedIndices n mask
  let U := missingIndices n mask
  have hsum : L.length + U.length = n := marked_missing_lengths n mask
  by_cases hU : U = []
  · have hlen : L.length = n := by simp [hU] at hsum; exact hsum
    have : IsEmpty {π : List ℕ // verifyWitnessOrder n mask π = true} :=
      ⟨fun p => ((witnessOrder_iff n mask p.val).mp p.property).1 hU⟩
    change _ = if L.length < n then _ else _
    simp [hlen]
  · let m := U.dropLast
    have hlen : m.length = n - 1 - L.length := by
      have := List.length_pos_iff.mpr hU
      simp only [m, List.length_dropLast]
      omega
    have hlt : L.length < n := by have := List.length_pos_iff.mpr hU; omega
    let e : {a : List ℕ // a.Perm L} × {b : List ℕ // b.Perm m} ≃
        {π : List ℕ // verifyWitnessOrder n mask π = true} :=
      Equiv.ofBijective
        (fun p => ⟨p.1.val ++ p.2.val ++ [U.getD (U.length - 1) 0],
          (witnessOrder_iff n mask _).mpr ⟨hU, _, _, p.1.property, p.2.property, rfl⟩⟩)
        (by
          constructor
          · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ he
            have he' := congrArg Subtype.val he
            have hac := congrArg (List.take L.length) he'
            have hbd := congrArg (fun l => (l.drop L.length).take m.length) he'
            change a ++ b ++ [_] = c ++ d ++ [_] at he'
            change (a ++ b ++ [_]).take L.length = (c ++ d ++ [_]).take L.length at hac
            change ((a ++ b ++ [_]).drop L.length).take m.length =
              ((c ++ d ++ [_]).drop L.length).take m.length at hbd
            have htake (x y : List ℕ) (hx : x.Perm L) :
                (x ++ y ++ [U.getD (U.length - 1) 0]).take L.length = x := by
              rw [← hx.length_eq, List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length]
            have hdrop (x y : List ℕ) (hx : x.Perm L) (hy : y.Perm m) :
                ((x ++ y ++ [U.getD (U.length - 1) 0]).drop L.length).take m.length = y := by
              rw [← hx.length_eq, List.append_assoc, List.drop_left, ← hy.length_eq,
                List.take_append_of_le_length le_rfl, List.take_length]
            rw [htake a b ha, htake c d hc] at hac
            rw [hdrop a b ha hb, hdrop c d hc hd] at hbd
            exact Prod.ext (Subtype.ext hac) (Subtype.ext hbd)
          · rintro ⟨π, hp⟩
            obtain ⟨_, a, b, ha, hb, he⟩ := (witnessOrder_iff n mask π).mp hp
            exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext he.symm⟩)
    change _ = if L.length < n then _ else _
    rw [← Nat.card_congr e, Nat.card_prod, card_reorderings L (marked_nodup n mask),
      card_reorderings m ((List.dropLast_sublist _).nodup (missing_nodup n mask)), hlen, ite_eq_left hlt]

theorem card_witnessOrders_ofFn (n : ℕ) (w : Fin n → Bool) :
    Nat.card {π : List ℕ // verifyWitnessOrder n (List.ofFn w) π = true} =
      if (boolMaskEquivFinset w).card < n then
        (boolMaskEquivFinset w).card.factorial * (n - 1 - (boolMaskEquivFinset w).card).factorial
      else 0 := by
  rw [card_witnessOrders]
  have h : (markedIndices n (List.ofFn w)).length = (boolMaskEquivFinset w).card := by
    unfold markedIndices
    rw [← List.countP_eq_length_filter, ← countP_ofFn_eq_card_boolMask]
    have hh : (List.range n).map (fun i => (List.ofFn w).getD i false) = List.ofFn w := by
      apply List.ext_get
      · simp
      · intro i hi hj
        have hin : i < n := by simpa using hj
        simp [List.getD, hin]
    have he := congrArg (List.countP id) hh
    rw [List.countP_map] at he
    exact he
  rw [h]

@[fun_prop] private theorem polyTime_reorderCheck :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => reorderCheck p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool := by
  have hn := ComputableInPolyTime.decide_nodup (ComputableInPolyTime.fst (encList encNat) (encList encNat))
  unfold reorderCheck
  fun_prop

@[fun_prop] private theorem polyTime_markedIndices :
    ComputableInPolyTime (fun p : ℕ × List Bool => markedIndices p.1 p.2)
      (encPair encUnary encBits) (encList encUnary) := by unfold markedIndices; fun_prop

@[fun_prop] private theorem polyTime_missingIndices :
    ComputableInPolyTime (fun p : ℕ × List Bool => missingIndices p.1 p.2)
      (encPair encUnary encBits) (encList encUnary) := by unfold missingIndices; fun_prop

private abbrev OrderBlocksInput := (List ℕ × List ℕ) × List ℕ
private abbrev orderBlocksEncoding : OrderBlocksInput ↪ List Bool :=
  encPair (encPair (encList encNat) (encList encNat)) (encList encNat)

private theorem polyTime_verifyOrderBlocks :
    ComputableInPolyTime (fun p : OrderBlocksInput => verifyOrderBlocks p.1.1 p.1.2 p.2)
      orderBlocksEncoding encBool := by
  have hL : ComputableInPolyTime (fun p : OrderBlocksInput => p.1.1)
      orderBlocksEncoding (encList encNat) := by unfold orderBlocksEncoding; fun_prop
  have hU : ComputableInPolyTime (fun p : OrderBlocksInput => p.1.2)
      orderBlocksEncoding (encList encNat) := by unfold orderBlocksEncoding; fun_prop
  have hπ := ComputableInPolyTime.snd (encPair (encList encNat) (encList encNat)) (encList encNat)
  have hlen := (ComputableInPolyTime.length_list encNat).comp hL
  have hmiddle := ComputableInPolyTime.unary_sub'
    ((ComputableInPolyTime.length_list encNat).comp hU) (ComputableInPolyTime.const 1)
  have ha := ComputableInPolyTime.listTakeWithInput hπ hlen
  have hb := ComputableInPolyTime.listTakeWithInput (ComputableInPolyTime.listDropWithInput hπ hlen) hmiddle
  have ht := ComputableInPolyTime.listTakeWithInput hU hmiddle
  have hlast := ComputableInPolyTime.listGetDWithInput hU hmiddle 0
  have hnonempty : ComputableInPolyTime (fun p : OrderBlocksInput => !p.1.2.isEmpty)
      orderBlocksEncoding encBool :=
    ComputableInPolyTime.bool_not.comp
      ((ComputableTidilyInPolyTime.listIsEmpty' encNat).computableInPolyTime.comp hU)
  have hl := polyTime_reorderCheck.comp (ha.prod hL)
  have hr := polyTime_reorderCheck.comp (hb.prod ht)
  have hassembled := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' ha hb) (ComputableInPolyTime.cons' hlast (ComputableInPolyTime.const []))
  have he := ComputableInPolyTime.decide_eq' hπ hassembled
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' hnonempty hl) hr) he

@[fun_prop] theorem polyTime_verifyWitnessOrder :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List ℕ => verifyWitnessOrder p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) (encList encNat)) encBool := by
  have hmap : ComputableInPolyTime (fun x : List ℕ => x) (encList encUnary) (encList encNat) :=
    (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).of_enc_eq (by simp)
  have hL := hmap.comp polyTime_markedIndices
  have hU := hmap.comp polyTime_missingIndices
  have hf := ComputableInPolyTime.fst (encPair encUnary encBits) (encList encNat)
  have hargs : ComputableInPolyTime (fun p : (ℕ × List Bool) × List ℕ =>
      ((markedIndices p.1.1 p.1.2, missingIndices p.1.1 p.1.2), p.2))
      (encPair (encPair encUnary encBits) (encList encNat)) orderBlocksEncoding :=
    ((hL.comp hf).prod (hU.comp hf)).prod (ComputableInPolyTime.snd _ _)
  exact polyTime_verifyOrderBlocks.comp hargs

end ProbMetricDimProof.Counting
