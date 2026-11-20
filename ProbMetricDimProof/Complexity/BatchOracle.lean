import CslibFrontier.Computability.Complexity.Classes.SharpP.MetricOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

set_option backward.isDefEq.respectTransparency true

/-!
# Polynomial-time batches of counting-oracle queries

A square array pads the input batch, and each answer occupies one fixed-width
binary block. A single certified bit-reading program obtains the complete
array. The bound includes arbitrary oracle replies, so resource guarantees
do not depend on correctness of the counting oracle.
-/

namespace ProbMetricDimProof.Counting

open Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability
open scoped BigOperators

variable {β : Type} (enc : β ↪ List Bool)

abbrev batchEncoding : List (List β) ↪ List Bool := encList (encList enc)

/-- Enough slots for every row and column, including empty batches. -/
def batchSlots (qs : List (List β)) : Nat := (batchEncoding enc qs).length + 1

/-- A common answer width derived from a polynomial output bound. -/
def batchWidth (p : Polynomial Nat) (dummy : β) (qs : List (List β)) : Nat :=
  p.eval ((batchEncoding enc qs).length + (enc dummy).length) + 1

def batchBitCount (p : Polynomial Nat) (dummy : β) (qs : List (List β)) : Nat :=
  batchSlots enc qs * batchSlots enc qs * batchWidth enc p dummy qs

def batchRequest (p : Polynomial Nat) (dummy : β) (qs : List (List β)) (i : Nat) :
    List Bool :=
  let W := batchWidth enc p dummy qs
  let slots := batchSlots enc qs
  encPair enc encNat
    (((qs.getD ((i / W) / slots) []).getD ((i / W) % slots) dummy), i % W)

/-- Keep the actual batch shape and discard padded entries. -/
def decodeBatch (p : Polynomial Nat) (dummy : β) (qs : List (List β))
    (bits : List Bool) : List (List Nat) :=
  let W := batchWidth enc p dummy qs
  let slots := batchSlots enc qs
  (List.range qs.length).map fun r =>
    (List.range (qs.getD r []).length).map fun j =>
      ofBits ((bits.drop ((r * slots + j) * W)).take W)

/-- Correct oracle answers are needed only for entries actually present in the batch. -/
def AnswersBatchBits (dummy : β) (g : β → Nat) (qs : List (List β)) (A : Set (List Bool)) : Prop :=
  ∀ r, r < qs.length → ∀ j, j < (qs.getD r []).length → ∀ i,
    encPair enc encNat (((qs.getD r []).getD j dummy), i) ∈ A ↔
      (g ((qs.getD r []).getD j dummy)).testBit i

@[fun_prop]
theorem polyTime_batchSlots :
    ComputableInPolyTime (batchSlots enc) (batchEncoding enc) encUnary := by
  unfold batchSlots batchEncoding
  fun_prop

@[fun_prop]
theorem polyTime_batchWidth (p : Polynomial Nat) (dummy : β) :
    ComputableInPolyTime (batchWidth enc p dummy) (batchEncoding enc) encUnary := by
  unfold batchWidth batchEncoding
  fun_prop

@[fun_prop]
theorem polyTime_batchBitCount (p : Polynomial Nat) (dummy : β) :
    ComputableInPolyTime (batchBitCount enc p dummy) (batchEncoding enc) encUnary := by
  unfold batchBitCount
  fun_prop

theorem polyTime_batchRequest (p : Polynomial Nat) (dummy : β) :
    ComputableInPolyTime (fun q : List (List β) × Nat => batchRequest enc p dummy q.1 q.2)
      (encPair (batchEncoding enc) encUnary) encBits := by
  unfold batchRequest
  apply ComputableInPolyTime.encoding_comp
  apply ComputableInPolyTime.prod
  · unfold batchEncoding
    fun_prop (config := { maxSteps := 1024 })
  · apply ComputableInPolyTime.unary_to_binary.comp (f := fun n : Nat => n)
      (g := fun q : List (List β) × Nat => q.2 % batchWidth enc p dummy q.1)
    fun_prop

theorem polyTime_decodeBatch (p : Polynomial Nat) (dummy : β) :
    ComputableInPolyTime (fun q : List (List β) × List Bool =>
      decodeBatch enc p dummy q.1 q.2)
      (encPair (batchEncoding enc) encBits) (encList (encList encNat)) := by
  unfold decodeBatch batchEncoding
  apply ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop)
  apply ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop)
  apply ComputableInPolyTime.bitsToNat.comp
  fun_prop

private theorem natPolynomial_eval_mono (p : Polynomial Nat) {a b : Nat} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  simp only [Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

theorem batchSlots_row (qs : List (List β)) {r : Nat} (hr : r < qs.length) :
    r < batchSlots enc qs := by
  have h := SizedListEncoding.length_le (encList enc) (encL := batchEncoding enc) qs
  unfold batchSlots
  omega

theorem batchSlots_column (qs : List (List β)) {r j : Nat} (hr : r < qs.length)
    (hj : j < (qs.getD r []).length) : j < batchSlots enc qs := by
  rw [List.getD_eq_getElem _ _ hr] at hj
  have hrow := length_le_encList_of_mem (encList enc) (List.getElem_mem hr)
  have hlen := SizedListEncoding.length_le enc (encL := encList enc) qs[r]
  unfold batchSlots batchEncoding
  omega

theorem batchWidth_bound (p : Polynomial Nat) (dummy : β) (g : β → Nat)
    (hg : ∀ b, g b ≤ 2 ^ p.eval (enc b).length) (qs : List (List β))
    {r j : Nat} (hr : r < qs.length) (hj : j < (qs.getD r []).length) :
    g ((qs.getD r []).getD j dummy) < 2 ^ batchWidth enc p dummy qs := by
  have hrow := length_le_encList_of_mem (encList enc) (List.getElem_mem hr)
  have hq : (enc ((qs.getD r []).getD j dummy)).length ≤
      (encList enc (qs.getD r [])).length := by
    rw [List.getD_eq_getElem _ _ hj]
    exact length_le_encList_of_mem enc (List.getElem_mem hj)
  rw [List.getD_eq_getElem _ _ hr] at hq
  have hsize : (enc ((qs.getD r []).getD j dummy)).length ≤
      (batchEncoding enc qs).length + (enc dummy).length := by
    rw [List.getD_eq_getElem _ _ hr]
    exact (hq.trans hrow).trans (Nat.le_add_right _ _)
  exact (hg _).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat))
    (Nat.lt_succ_of_le (natPolynomial_eval_mono p hsize)))

theorem batchRequest_at (p : Polynomial Nat) (dummy : β) (qs : List (List β))
    {r j k : Nat} (hj : j < batchSlots enc qs) (hk : k < batchWidth enc p dummy qs) :
    batchRequest enc p dummy qs ((r * batchSlots enc qs + j) * batchWidth enc p dummy qs + k) =
      encPair enc encNat (((qs.getD r []).getD j dummy), k) := by
  let S := batchSlots enc qs
  let W := batchWidth enc p dummy qs
  change j < S at hj
  change k < W at hk
  have hS : 0 < S := by simp [S, batchSlots]
  have hW : 0 < W := by simp [W, batchWidth]
  have hdiv : ((r * S + j) * W + k) / W = r * S + j := by
    rw [Nat.mul_comm _ W, Nat.mul_add_div hW, Nat.div_eq_of_lt hk, Nat.add_zero]
  have hmod : ((r * S + j) * W + k) % W = k := by simp [Nat.add_mod, Nat.mod_eq_of_lt hk]
  have hrdiv : (r * S + j) / S = r := by
    rw [Nat.mul_comm r S, Nat.mul_add_div hS, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hrmod : (r * S + j) % S = j := by simp [Nat.add_mod, Nat.mod_eq_of_lt hj]
  change encPair enc encNat
    (((qs.getD ((((r * S + j) * W + k) / W) / S) []).getD
      ((((r * S + j) * W + k) / W) % S) dummy), (((r * S + j) * W + k) % W)) = _
  rw [hdiv, hmod, hrdiv, hrmod]

theorem batchBlock_le (p : Polynomial Nat) (dummy : β) (qs : List (List β))
    {r j : Nat} (hr : r < batchSlots enc qs) (hj : j < batchSlots enc qs) :
    (r * batchSlots enc qs + j) * batchWidth enc p dummy qs + batchWidth enc p dummy qs ≤
      batchBitCount enc p dummy qs := by
  have hq : r * batchSlots enc qs + j + 1 ≤ batchSlots enc qs * batchSlots enc qs := by
    nlinarith
  have hmul := Nat.mul_le_mul_right (batchWidth enc p dummy qs) hq
  simpa [batchBitCount, Nat.add_mul] using hmul

open Classical in
theorem readBatch_block (p : Polynomial Nat) (dummy : β) (g : β → Nat)
    (hg : ∀ b, g b ≤ 2 ^ p.eval (enc b).length) (qs : List (List β))
    (A : Set (List Bool)) (hA : AnswersBatchBits enc dummy g qs A) {r j : Nat}
    (hr : r < qs.length) (hj : j < (qs.getD r []).length) :
    ofBits (((List.ofFn fun i : Fin (batchBitCount enc p dummy qs) =>
      decide (batchRequest enc p dummy qs i.val ∈ A)).drop
        ((r * batchSlots enc qs + j) * batchWidth enc p dummy qs)).take
          (batchWidth enc p dummy qs)) = g ((qs.getD r []).getD j dummy) := by
  have hrS := batchSlots_row enc qs hr
  have hjS := batchSlots_column enc qs hr hj
  have hblock := batchBlock_le enc p dummy qs hrS hjS
  have hbits : ((List.ofFn fun i : Fin (batchBitCount enc p dummy qs) =>
      decide (batchRequest enc p dummy qs i.val ∈ A)).drop
        ((r * batchSlots enc qs + j) * batchWidth enc p dummy qs)).take
          (batchWidth enc p dummy qs) =
      Cslib.BitString.lowBits (batchWidth enc p dummy qs) (g ((qs.getD r []).getD j dummy)) := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn,
        Cslib.BitString.lowBits, List.length_map, List.length_range]
      omega
    · intro k hk hk'
      have hkW : k < batchWidth enc p dummy qs := by
        simpa [Cslib.BitString.lowBits] using hk'
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn,
        Cslib.BitString.lowBits, List.getElem_map, List.getElem_range]
      rw [batchRequest_at enc p dummy qs hjS hkW]
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact hA r hr j hj k
  rw [hbits, ofBits_lowBits (batchWidth_bound enc p dummy g hg qs hr hj)]

open Classical in
theorem decodeBatch_correct (p : Polynomial Nat) (dummy : β) (g : β → Nat)
    (hg : ∀ b, g b ≤ 2 ^ p.eval (enc b).length) (qs : List (List β))
    (A : Set (List Bool)) (hA : AnswersBatchBits enc dummy g qs A) :
    decodeBatch enc p dummy qs (List.ofFn fun i : Fin (batchBitCount enc p dummy qs) =>
        decide (batchRequest enc p dummy qs i.val ∈ A)) = qs.map (List.map g) := by
  apply List.ext_getElem
  · simp [decodeBatch]
  · intro r hr hr'
    have hrqs : r < qs.length := by simpa using hr'
    simp only [decodeBatch, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ hrqs]
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      have hjqs : j < qs[r].length := by simpa using hj'
      simp only [List.getElem_map, List.getElem_range]
      have h := readBatch_block enc p dummy g hg qs A hA hrqs
        (by simpa only [List.getD_eq_getElem _ _ hrqs] using hjqs)
      simpa only [List.getD_eq_getElem _ _ hrqs, List.getD_eq_getElem _ _ hjqs] using h

/-- Run a batch of queries and decode its answers. Correctness only requires answers for
the entries actually generated, while the time bound holds against every oracle. -/
theorem batchReduction_polyTimeOracleProgram {α δ : Type}
    {input : α ↪ List Bool} {output : δ ↪ List Bool}
    {queries : α → List (List β)} {decode : α → List (List Nat) → δ} {f : α → δ}
    {Admissible : Set (List Bool) → Prop}
    (p : Polynomial Nat) (dummy : β) (g : β → Nat)
    (hg : ∀ b, g b ≤ 2 ^ p.eval (enc b).length)
    (hqueries : ComputableInPolyTime queries input (batchEncoding enc))
    (hdecode : ComputableInPolyTime (fun x : α × List (List Nat) => decode x.1 x.2)
      (encPair input (encList (encList encNat))) output)
    (hcorrect : ∀ a, decode a ((queries a).map (List.map g)) = f a)
    (hbits : ∀ A, Admissible A → ∀ a, AnswersBatchBits enc dummy g (queries a) A) :
    PolyTimeOracleProgram input output Admissible (· = f) := by
  classical
  let program := readBitsProgram (batchRequest enc p dummy) (batchBitCount enc p dummy)
  let answers := fun qs => decodeBatch enc p dummy qs <$> program qs
  have hread := isOraclePPTOn_readBitsProgram (polyTime_batchRequest enc p dummy)
    (polyTime_batchBitCount enc p dummy)
  have hanswers : IsOraclePPTOn (batchEncoding enc) (encList (encList encNat))
      (fun qs => OracleComp.interpret ProbOracleComp.query (answers qs)) := by
    simpa only [answers, OracleComp.interpret_map] using hread.map_with' (polyTime_decodeBatch enc p dummy)
  refine ⟨fun a => decode a <$> answers (queries a), ?_, ?_⟩
  · simpa only [OracleComp.interpret_map] using (hanswers.preprocess' hqueries).map_with' hdecode
  · intro A hA
    funext a
    simp only [answers, OracleComp.interpret_map]
    change decode a (decodeBatch enc p dummy (queries a)
      (OracleComp.interpret (m := Id) (languageOracle A) (program (queries a)))) = f a
    rw [interpret_readBitsProgram, decodeBatch_correct enc p dummy g hg _ A (hbits A hA a)]
    exact hcorrect a

/-- One fixed strict polynomial-time program evaluates every query in the batch. -/
theorem batch_polyTimeOracleProgram (p : Polynomial Nat) (dummy : β) (g : β → Nat)
    (hg : ∀ b, g b ≤ 2 ^ p.eval (enc b).length) :
    PolyTimeOracleProgram (batchEncoding enc) (encList (encList encNat))
      (AnswersBits enc g) (· = fun qs => qs.map (List.map g)) :=
  batchReduction_polyTimeOracleProgram enc (queries := id) (decode := fun _ values => values)
    p dummy g hg ComputableInPolyTime.id' (ComputableInPolyTime.snd _ _)
    (fun _ => rfl) (fun _ hA _ _ _ _ _ i => hA _ i)

/-- Batches of any #P function are computable relative to that function's bit graph. -/
theorem batch_computableInPolyTimeWithOracle (dummy : β) (g : β → Nat)
    (hg : g ∈ SharpP enc) :
    ComputableInPolyTimeWithOracle (bitGraph enc g) (fun qs => qs.map (List.map g))
      (batchEncoding enc) (encList (encList encNat)) := by
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow hg
  obtain ⟨_, hprogram, rfl⟩ :=
    (batch_polyTimeOracleProgram enc p dummy g hp).exists_computableInPolyTimeWithOracle
      (answersBits_bitGraph enc g)
  exact hprogram

end ProbMetricDimProof.Counting
