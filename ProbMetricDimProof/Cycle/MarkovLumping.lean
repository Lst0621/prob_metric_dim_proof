import ProbMetricDimProof.Cycle.SpanTransitions
import ProbMetricDimProof.Cycle.OppositeTransitions
import ProbMetricDimProof.PDim.Lumping

/-!
# The mixed-cycle span quotient is an actual Markov chain

The rows below are the draw counts in the paper's reduced chain.  We prove
that they agree with the subset chain on every attained state.  Consequently
the powers of the reduced matrix describe both finite uniform draws and the
actual infinite independent sampling process.  No resolving-profile counts
or previously proved mixed-cycle expectation formula are used.
-/

namespace ProbMetricDimProof.Cycle

open scoped BigOperators
open Matrix

attribute [local instance] Classical.propDecidable

theorem spanState_le_length_succ {n : Nat} (hn : 0 < n) (S : Finset (Fin n)) :
    spanState hn S ≤ n + 1 := by
  have hspan := span_le_length hn S
  unfold spanState
  split_ifs <;> omega

/-- A finite class projection: zero is absorption and `n+1` is the empty set. -/
noncomputable def spanClass {n : Nat} (hn : 0 < n) (S : Finset (Fin n)) : Fin (n + 2) :=
  ⟨spanState hn S, by have := spanState_le_length_succ hn S; omega⟩

@[simp] theorem spanClass_val {n : Nat} (hn : 0 < n) (S : Finset (Fin n)) :
    (spanClass hn S).val = spanState hn S := rfl

/-- Natural-number row counts for the odd-cycle quotient. -/
def oddSpanDrawCount (k r s : Nat) : Nat :=
  if r = 0 then if s = 0 then 2 * k + 1 else 0
  else if r = 2 * k + 2 then if s = 1 then 2 * k + 1 else 0
  else if k + 1 < r then if s = r then 2 * k + 1 else 0
  else if s = r then r
  else if r < s ∧ s ≤ k + 1 then 2
  else if s = 0 then r - 1 else 0

/-- Natural-number row counts for the even-cycle quotient, including its
exceptional antipodal-pair state and the singleton-to-antipode move. -/
def evenSpanDrawCount (k r s : Nat) : Nat :=
  if r = 0 then if s = 0 then 2 * k else 0
  else if r = 2 * k + 1 then if s = 1 then 2 * k else 0
  else if k + 1 < r then if s = r then 2 * k else 0
  else if r = k + 1 then if s = k + 1 then 2 else if s = 0 then 2 * k - 2 else 0
  else if r = 1 then
    if s = 1 then 1 else if 2 ≤ s ∧ s ≤ k then 2 else if s = k + 1 then 1 else 0
  else if s = r then r
  else if r < s ∧ s ≤ k then 2
  else if s = 0 then r else 0

/-- Every odd-cycle source subset has the row stated in the paper. -/
theorem odd_span_draw_count {k : Nat} (hk : 1 ≤ k)
    (S : Finset (Fin (2 * k + 1))) (s : Nat) :
    ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun v =>
      spanState (odd_len_pos k)
        (absorbingDraw (coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S v) = s).card =
      oddSpanDrawCount k (spanState (odd_len_pos k) S) s := by
  by_cases hempty : S = ∅
  · subst S
    have hnot : ¬ (coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving ∅ := by
      intro hres
      have hz := (spanState_eq_zero_iff (odd_len_pos k) ∅).mpr hres
      simp at hz
    simp [absorbingDraw, hnot, spanState_singleton (by omega : 3 ≤ 2 * k + 1),
      oddSpanDrawCount, eq_comm]
    split_ifs <;> simp
  · have hS := Finset.nonempty_iff_ne_empty.mpr hempty
    by_cases hres : (coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S
    · have hz := spanState_of_resolving (odd_len_pos k) hS hres
      simp [absorbingDraw, hres, hz, oddSpanDrawCount, eq_comm]
      split_ifs <;> simp
    · have hstate := spanState_of_nonempty_nonResolving (odd_len_pos k) hS hres
      have hpos : 0 < spanState (odd_len_pos k) S := by
        rw [hstate]
        exact (span_pos_iff _ _).mpr hS
      have hbound := odd_spanState_le_of_nonempty hk hS
      have hne : spanState (odd_len_pos k) S ≠ 2 * k + 2 := by omega
      simp only [absorbingDraw, if_neg hres]
      rw [odd_span_transition_count hk hS hres s]
      simp only [oddSpanDrawCount, if_neg (Nat.ne_of_gt hpos), if_neg hne,
        if_neg (by omega : ¬ k + 1 < spanState (odd_len_pos k) S)]

/-- Every even-cycle source subset has the row stated in the paper. -/
theorem even_span_draw_count {k : Nat} (hk : 2 ≤ k)
    (S : Finset (Fin (2 * k))) (s : Nat) :
    ((Finset.univ : Finset (Fin (2 * k))).filter fun v =>
      spanState (even_len_pos hk)
        (absorbingDraw (coordMixedSystem (2 * k) (even_len_pos hk)).Resolving S v) = s).card =
      evenSpanDrawCount k (spanState (even_len_pos hk) S) s := by
  by_cases hempty : S = ∅
  · subst S
    have hnot : ¬ (coordMixedSystem (2 * k) (even_len_pos hk)).Resolving ∅ := by
      intro hres
      have hz := (spanState_eq_zero_iff (even_len_pos hk) ∅).mpr hres
      simp at hz
    simp [absorbingDraw, hnot, spanState_singleton (by omega : 3 ≤ 2 * k),
      evenSpanDrawCount, eq_comm]
    split_ifs <;> simp
  · have hS := Finset.nonempty_iff_ne_empty.mpr hempty
    by_cases hres : (coordMixedSystem (2 * k) (even_len_pos hk)).Resolving S
    · have hz := spanState_of_resolving (even_len_pos hk) hS hres
      simp [absorbingDraw, hres, hz, evenSpanDrawCount, eq_comm]
      split_ifs <;> simp
    · have hstate := spanState_of_nonempty_nonResolving (even_len_pos hk) hS hres
      have hpos : 0 < spanState (even_len_pos hk) S := by
        rw [hstate]
        exact (span_pos_iff _ _).mpr hS
      have hbound := even_spanState_le_of_nonempty hk hS
      have hne : spanState (even_len_pos hk) S ≠ 2 * k + 1 := by omega
      simp only [absorbingDraw, if_neg hres]
      by_cases hopp : spanState (even_len_pos hk) S = k + 1
      · rw [even_opposite_transition_count hk hopp s]
        simp only [evenSpanDrawCount, if_neg (Nat.ne_of_gt hpos), if_neg hne,
          if_neg (by omega : ¬ k + 1 < spanState (even_len_pos hk) S), if_pos hopp]
      · have hregular : spanState (even_len_pos hk) S ≤ k := by omega
        rw [even_span_transition_count hk hS hres hregular s]
        simp only [evenSpanDrawCount, if_neg (Nat.ne_of_gt hpos), if_neg hne,
          if_neg (by omega : ¬ k + 1 < spanState (even_len_pos hk) S), if_neg hopp]

theorem odd_spanClass_counts {k : Nat} (hk : 1 ≤ k)
    (S : Finset (Fin (2 * k + 1))) (c : Fin (2 * k + 1 + 2)) :
    ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun v =>
      spanClass (odd_len_pos k)
        (absorbingDraw (coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S v) = c).card =
      oddSpanDrawCount k (spanClass (odd_len_pos k) S).val c.val := by
  simpa only [Fin.ext_iff, spanClass_val] using odd_span_draw_count hk S c.val

theorem even_spanClass_counts {k : Nat} (hk : 2 ≤ k)
    (S : Finset (Fin (2 * k))) (c : Fin (2 * k + 2)) :
    ((Finset.univ : Finset (Fin (2 * k))).filter fun v =>
      spanClass (even_len_pos hk)
        (absorbingDraw (coordMixedSystem (2 * k) (even_len_pos hk)).Resolving S v) = c).card =
      evenSpanDrawCount k (spanClass (even_len_pos hk) S).val c.val := by
  simpa only [Fin.ext_iff, spanClass_val] using even_span_draw_count hk S c.val

noncomputable def oddSpanMatrix (k : Nat) :
    Matrix (Fin (2 * k + 1 + 2)) (Fin (2 * k + 1 + 2)) Real :=
  lumpedMatrix (V := Fin (2 * k + 1)) (fun r s => oddSpanDrawCount k r.val s.val)

noncomputable def evenSpanMatrix (k : Nat) :
    Matrix (Fin (2 * k + 2)) (Fin (2 * k + 2)) Real :=
  lumpedMatrix (V := Fin (2 * k)) (fun r s => evenSpanDrawCount k r.val s.val)

private theorem spanState_short_block {n r : Nat} (hn : 3 ≤ n)
    (hr : 0 < r) (hrhalf : r ≤ (n + 1) / 2) (a : Fin n) :
    spanState (by omega : 0 < n) (block n (by omega) a r) = r := by
  apply spanState_eq_of_shortArc hn hr hrhalf (Finset.Subset.refl _)
    (mem_block_self (by omega) a hr)
  apply mem_block_of_cwDist_lt (by omega)
  rw [cwDist_shiftPoint_of_lt (by omega) a (by omega : r - 1 < n)]
  omega

/-- Every non-padding odd state has an actual subset representative. -/
theorem odd_spanClass_representative {k : Nat} (hk : 1 ≤ k)
    (c : Fin (2 * k + 1 + 2)) (hc : c.val ≤ k + 1 ∨ c.val = 2 * k + 2) :
    ∃ S : Finset (Fin (2 * k + 1)), spanClass (odd_len_pos k) S = c := by
  by_cases hz : c.val = 0
  · refine ⟨Finset.univ, Fin.ext ?_⟩
    exact (spanState_univ (by omega : 3 ≤ 2 * k + 1)).trans hz.symm
  · by_cases hempty : c.val = 2 * k + 2
    · refine ⟨∅, Fin.ext ?_⟩
      simpa only [spanClass_val, spanState_empty] using hempty.symm
    · have hbound : c.val ≤ k + 1 := hc.resolve_right hempty
      let a : Fin (2 * k + 1) := ⟨0, odd_len_pos k⟩
      refine ⟨block (2 * k + 1) (odd_len_pos k) a c.val, Fin.ext ?_⟩
      exact spanState_short_block (by omega : 3 ≤ 2 * k + 1) (by omega)
        (by omega) a

theorem even_spanClass_representative {k : Nat} (hk : 2 ≤ k)
    (c : Fin (2 * k + 2)) (hc : c.val ≤ k + 1 ∨ c.val = 2 * k + 1) :
    ∃ S : Finset (Fin (2 * k)), spanClass (even_len_pos hk) S = c := by
  by_cases hz : c.val = 0
  · refine ⟨Finset.univ, Fin.ext ?_⟩
    exact (spanState_univ (by omega : 3 ≤ 2 * k)).trans hz.symm
  · by_cases hempty : c.val = 2 * k + 1
    · refine ⟨∅, Fin.ext ?_⟩
      simpa only [spanClass_val, spanState_empty] using hempty.symm
    · have hbound : c.val ≤ k + 1 := hc.resolve_right hempty
      let a : Fin (2 * k) := ⟨0, even_len_pos hk⟩
      by_cases hopp : c.val = k + 1
      · refine ⟨{a, shiftPoint (2 * k) (even_len_pos hk) a k}, Fin.ext ?_⟩
        exact (even_spanState_opposite_pair hk a).trans hopp.symm
      · refine ⟨block (2 * k) (even_len_pos hk) a c.val, Fin.ext ?_⟩
        exact spanState_short_block (by omega : 3 ≤ 2 * k) (by omega)
          (by omega) a

/-- Padding labels are made absorbing, so the odd quotient is stochastic on
its whole finite index type as well as on the attained span classes. -/
theorem oddSpanMatrix_rowStochastic {k : Nat} (hk : 1 ≤ k) :
    oddSpanMatrix k ∈ Matrix.rowStochastic Real (Fin (2 * k + 1 + 2)) := by
  rw [Matrix.mem_rowStochastic]
  constructor
  · intro c d
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · funext c
    by_cases hc : c.val ≤ k + 1 ∨ c.val = 2 * k + 2
    · obtain ⟨S, hS⟩ := odd_spanClass_representative hk c hc
      rw [← hS]
      have h := markingMatrix_lumped_mulVec
        (coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving (spanClass (odd_len_pos k))
        (fun r s => oddSpanDrawCount k r.val s.val) (odd_spanClass_counts hk)
        (fun _ => (1 : Real)) S
      rw [markingMatrix_mulVec] at h
      have hnz : 2 * (k : Real) + 1 ≠ 0 := by positivity
      simpa [oddSpanMatrix, Matrix.mulVec, dotProduct, hnz] using h.symm
    · have hz : c.val ≠ 0 := by omega
      have hempty : c.val ≠ 2 * k + 2 := by omega
      have hlarge : k + 1 < c.val := by omega
      have hrow (d : Fin (2 * k + 1 + 2)) :
          (oddSpanDrawCount k c.val d.val : Real) =
            if d = c then ((2 * k + 1 : Nat) : Real) else 0 := by
        by_cases hd : d = c
        · subst d
          simp [oddSpanDrawCount, hz, hempty, hlarge]
        · have hval : d.val ≠ c.val := fun heq => hd (Fin.ext heq)
          simp [oddSpanDrawCount, hz, hempty, hlarge, hd, hval]
      change (∑ d : Fin (2 * k + 1 + 2),
        (oddSpanDrawCount k c.val d.val : Real) / (Fintype.card (Fin (2 * k + 1)) : Real) * 1) = 1
      simp_rw [hrow]
      simp only [mul_one]
      rw [← Finset.sum_div]
      simp [Fintype.card_fin, show 2 * (k : Real) + 1 ≠ 0 by positivity]

theorem evenSpanMatrix_rowStochastic {k : Nat} (hk : 2 ≤ k) :
    evenSpanMatrix k ∈ Matrix.rowStochastic Real (Fin (2 * k + 2)) := by
  letI : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  rw [Matrix.mem_rowStochastic]
  constructor
  · intro c d
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · funext c
    by_cases hc : c.val ≤ k + 1 ∨ c.val = 2 * k + 1
    · obtain ⟨S, hS⟩ := even_spanClass_representative hk c hc
      rw [← hS]
      have h := markingMatrix_lumped_mulVec
        (coordMixedSystem (2 * k) (even_len_pos hk)).Resolving (spanClass (even_len_pos hk))
        (fun r s => evenSpanDrawCount k r.val s.val) (even_spanClass_counts hk)
        (fun _ => (1 : Real)) S
      rw [markingMatrix_mulVec] at h
      have hnz : 2 * (k : Real) ≠ 0 := by
        exact_mod_cast (by omega : 2 * k ≠ 0)
      simpa [evenSpanMatrix, Matrix.mulVec, dotProduct, hnz] using h.symm
    · have hz : c.val ≠ 0 := by omega
      have hempty : c.val ≠ 2 * k + 1 := by omega
      have hlarge : k + 1 < c.val := by omega
      have hrow (d : Fin (2 * k + 2)) :
          (evenSpanDrawCount k c.val d.val : Real) =
            if d = c then ((2 * k : Nat) : Real) else 0 := by
        by_cases hd : d = c
        · subst d
          simp [evenSpanDrawCount, hz, hempty, hlarge]
        · have hval : d.val ≠ c.val := fun heq => hd (Fin.ext heq)
          simp [evenSpanDrawCount, hz, hempty, hlarge, hd, hval]
      change (∑ d : Fin (2 * k + 2),
        (evenSpanDrawCount k c.val d.val : Real) / (Fintype.card (Fin (2 * k)) : Real) * 1) = 1
      simp_rw [hrow]
      simp only [mul_one]
      rw [← Finset.sum_div]
      simp [Fintype.card_fin, show k ≠ 0 by omega]

/-- All full-chain probabilities in one span class sum to the reduced-chain
matrix entry, at every time and from every starting subset. -/
theorem odd_markingMatrix_pow_spanClass {k : Nat} (hk : 1 ≤ k) (t : Nat)
    (S : Finset (Fin (2 * k + 1))) (c : Fin (2 * k + 1 + 2)) :
    (∑ T ∈ (Finset.univ : Finset (Finset (Fin (2 * k + 1)))).filter
      (fun T => spanClass (odd_len_pos k) T = c),
      (markingMatrix (Graph.MixedResolving (SimpleGraph.cycleGraph (2 * k + 1))) ^ t) S T) =
        (oddSpanMatrix k ^ t) (spanClass (odd_len_pos k) S) c := by
  rw [mixed_family_cycleGraph (by omega)]
  exact markingMatrix_pow_lumped_row _ (spanClass (odd_len_pos k))
    (fun r s => oddSpanDrawCount k r.val s.val) (odd_spanClass_counts hk) t S c

theorem even_markingMatrix_pow_spanClass {k : Nat} (hk : 2 ≤ k) (t : Nat)
    (S : Finset (Fin (2 * k))) (c : Fin (2 * k + 2)) :
    (∑ T ∈ (Finset.univ : Finset (Finset (Fin (2 * k)))).filter
      (fun T => spanClass (even_len_pos hk) T = c),
      (markingMatrix (Graph.MixedResolving (SimpleGraph.cycleGraph (2 * k))) ^ t) S T) =
        (evenSpanMatrix k ^ t) (spanClass (even_len_pos hk) S) c := by
  rw [mixed_family_cycleGraph (by omega)]
  exact markingMatrix_pow_lumped_row _ (spanClass (even_len_pos hk))
    (fun r s => evenSpanDrawCount k r.val s.val) (even_spanClass_counts hk) t S c

/-- The odd reduced matrix power is the exact uniform-draw event fraction. -/
theorem oddSpanMatrix_pow_eq_uniform_fraction {k : Nat} (hk : 1 ≤ k) (t : Nat)
    (S : Finset (Fin (2 * k + 1))) (c : Fin (2 * k + 1 + 2)) :
    (oddSpanMatrix k ^ t) (spanClass (odd_len_pos k) S) c =
      (((Finset.univ : Finset (Fin t → Fin (2 * k + 1))).filter fun draws =>
        spanClass (odd_len_pos k)
          (frozenState (Graph.MixedResolving (SimpleGraph.cycleGraph (2 * k + 1))) t S draws) = c).card : Real) /
            ((2 * k + 1 : Nat) : Real)^t := by
  rw [mixed_family_cycleGraph (by omega)]
  simpa only [oddSpanMatrix, Fintype.card_fin] using lumpedMatrix_pow_eq_uniform_fraction
    (coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving (spanClass (odd_len_pos k))
    (fun r s => oddSpanDrawCount k r.val s.val) (odd_spanClass_counts hk) t S c

theorem evenSpanMatrix_pow_eq_uniform_fraction {k : Nat} (hk : 2 ≤ k) (t : Nat)
    (S : Finset (Fin (2 * k))) (c : Fin (2 * k + 2)) :
    (evenSpanMatrix k ^ t) (spanClass (even_len_pos hk) S) c =
      (((Finset.univ : Finset (Fin t → Fin (2 * k))).filter fun draws =>
        spanClass (even_len_pos hk)
          (frozenState (Graph.MixedResolving (SimpleGraph.cycleGraph (2 * k))) t S draws) = c).card : Real) /
            ((2 * k : Nat) : Real)^t := by
  rw [mixed_family_cycleGraph (by omega)]
  letI : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  simpa only [evenSpanMatrix, Fintype.card_fin] using lumpedMatrix_pow_eq_uniform_fraction
    (coordMixedSystem (2 * k) (even_len_pos hk)).Resolving (spanClass (even_len_pos hk))
    (fun r s => evenSpanDrawCount k r.val s.val) (even_spanClass_counts hk) t S c

/-- Infinite i.i.d. sampling gives the same odd span-chain probabilities. -/
theorem odd_iidDrawMeasure_real_spanClass {k : Nat} (hk : 1 ≤ k)
    [MeasurableSpace (Fin (2 * k + 1))] [MeasurableSingletonClass (Fin (2 * k + 1))]
    (t : Nat) (S : Finset (Fin (2 * k + 1))) (c : Fin (2 * k + 1 + 2)) :
    (iidDrawMeasure (Fin (2 * k + 1))).real {ω |
      spanClass (odd_len_pos k)
        (frozenStreamState (Graph.MixedResolving (SimpleGraph.cycleGraph (2 * k + 1))) t S ω) = c} =
      (oddSpanMatrix k ^ t) (spanClass (odd_len_pos k) S) c := by
  rw [mixed_family_cycleGraph (by omega)]
  exact iidDrawMeasure_real_lumped_frozenStreamState _ (spanClass (odd_len_pos k))
    (fun r s => oddSpanDrawCount k r.val s.val) (odd_spanClass_counts hk) t S c

theorem even_iidDrawMeasure_real_spanClass {k : Nat} (hk : 2 ≤ k)
    [Nonempty (Fin (2 * k))]
    [MeasurableSpace (Fin (2 * k))] [MeasurableSingletonClass (Fin (2 * k))]
    (t : Nat) (S : Finset (Fin (2 * k))) (c : Fin (2 * k + 2)) :
    (iidDrawMeasure (Fin (2 * k))).real {ω |
      spanClass (even_len_pos hk)
        (frozenStreamState (Graph.MixedResolving (SimpleGraph.cycleGraph (2 * k))) t S ω) = c} =
      (evenSpanMatrix k ^ t) (spanClass (even_len_pos hk) S) c := by
  rw [mixed_family_cycleGraph (by omega)]
  exact iidDrawMeasure_real_lumped_frozenStreamState _ (spanClass (even_len_pos hk))
    (fun r s => evenSpanDrawCount k r.val s.val) (even_spanClass_counts hk) t S c

end ProbMetricDimProof.Cycle
