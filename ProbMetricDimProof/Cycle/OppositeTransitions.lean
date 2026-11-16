import ProbMetricDimProof.Cycle.SpanGeometry

/-!
# The exceptional antipodal-pair state of an even cycle

The even cycle has one transient class beyond its short-arc states.  It
consists of antipodal pairs: drawing either endpoint repeats the state, and
drawing any other vertex resolves the mixed system.
-/

namespace ProbMetricDimProof.Cycle

attribute [local instance] Classical.propDecidable

theorem even_nonResolving_span_le {k : Nat} (hk : 2 ≤ k)
    {S : Finset (Fin (2 * k))}
    (hnot : ¬ (coordMixedSystem (2 * k) (even_len_pos hk)).Resolving S) :
    span (even_len_pos hk) S ≤ k + 1 := by
  rcases (coord_even_nonResolving_iff_block_or_small hk S).mp hnot with hsmall | hblock
  · by_cases hS : S = ∅
    · subst S
      rw [span_empty]
      omega
    · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      by_cases hone : S.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hone
        rw [span_singleton]
        omega
      · have htwo : S.card = 2 := by omega
        obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp htwo
        rw [span_pair]
        have hdist := twice_dist_le_length (even_len_pos hk) a b
        omega
  · have hspan := (span_le_iff_block (even_len_pos hk) S k).mpr hblock
    omega

theorem even_spanState_le_of_nonempty {k : Nat} (hk : 2 ≤ k)
    {S : Finset (Fin (2 * k))} (hS : S.Nonempty) :
    spanState (even_len_pos hk) S ≤ k + 1 := by
  by_cases hres : (coordMixedSystem (2 * k) (even_len_pos hk)).Resolving S
  · rw [spanState_of_resolving _ hS hres]
    omega
  · rw [spanState_of_nonempty_nonResolving _ hS hres]
    exact even_nonResolving_span_le hk hres

theorem even_opposite_ne {k : Nat} (hk : 2 ≤ k) (a : Fin (2 * k)) :
    a ≠ shiftPoint (2 * k) (even_len_pos hk) a k := by
  have hc := cwDist_shiftPoint_of_lt (even_len_pos hk) a (by omega : k < 2 * k)
  intro heq
  rw [← heq] at hc
  simp only [cwDist, Nat.add_sub_cancel_left, Nat.mod_self] at hc
  omega

theorem even_spanState_opposite_pair {k : Nat} (hk : 2 ≤ k) (a : Fin (2 * k)) :
    spanState (even_len_pos hk)
      {a, shiftPoint (2 * k) (even_len_pos hk) a k} = k + 1 := by
  have hnot : ¬ (coordMixedSystem (2 * k) (even_len_pos hk)).Resolving
      {a, shiftPoint (2 * k) (even_len_pos hk) a k} :=
    (coord_even_nonResolving_iff_block_or_small hk _).mpr (Or.inl Finset.card_le_two)
  rw [spanState_of_nonempty_nonResolving _ (by simp) hnot, span_pair]
  have hdist := dist_arc_endpoints (even_len_pos hk)
    (by omega : 0 < k + 1) (by omega : k + 1 ≤ 2 * k)
    (by omega : 2 * (k + 1 - 1) ≤ 2 * k) a
  simpa using hdist

/-- The exceptional span class consists exactly of antipodal pairs. -/
theorem even_spanState_eq_opposite_iff {k : Nat} (hk : 2 ≤ k)
    (S : Finset (Fin (2 * k))) :
    spanState (even_len_pos hk) S = k + 1 ↔
      ∃ a : Fin (2 * k), S = {a, shiftPoint (2 * k) (even_len_pos hk) a k} := by
  constructor
  · intro hstate
    have hSne : S ≠ ∅ := by
      intro heq
      subst S
      rw [spanState_empty] at hstate
      omega
    have hS := Finset.nonempty_iff_ne_empty.mpr hSne
    have hnot : ¬ (coordMixedSystem (2 * k) (even_len_pos hk)).Resolving S := by
      intro hres
      rw [spanState_of_resolving _ hS hres] at hstate
      omega
    have hspan : span (even_len_pos hk) S = k + 1 := by
      rwa [spanState_of_nonempty_nonResolving _ hS hnot] at hstate
    have hsmall : S.card ≤ 2 := by
      rcases (coord_even_nonResolving_iff_block_or_small hk S).mp hnot with h | h
      · exact h
      · have hb := (span_le_iff_block (even_len_pos hk) S k).mpr h
        omega
    have hpos := Finset.card_pos.mpr hS
    have htwo : S.card = 2 := by
      by_contra hne
      have hone : S.card = 1 := by omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hone
      rw [span_singleton] at hspan
      omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp htwo
    rw [span_pair] at hspan
    have hdist : dist a b = k := by omega
    have hleft : k ≤ cwDist a b := by
      calc
        k = dist a b := hdist.symm
        _ ≤ cwDist a b := min_le_left _ _
    have hright : k ≤ cwDist b a := by
      calc
        k = dist a b := hdist.symm
        _ ≤ cwDist b a := min_le_right _ _
    have hsum := cwDist_add_rev_eq_of_ne (even_len_pos hk) hab
    have hcw : cwDist a b = k := by omega
    have hpoint : shiftPoint (2 * k) (even_len_pos hk) a k = b := by
      calc
        shiftPoint (2 * k) (even_len_pos hk) a k =
            shiftPoint (2 * k) (even_len_pos hk) a (cwDist a b) :=
          congrArg (shiftPoint (2 * k) (even_len_pos hk) a) hcw.symm
        _ = b := shiftPoint_cwDist _ _ _
    exact ⟨a, by rw [hpoint]⟩
  · rintro ⟨a, rfl⟩
    exact even_spanState_opposite_pair hk a

/-- Every third vertex added to an antipodal pair gives a geodesic triple. -/
theorem even_opposite_insert_spanState {k : Nat} (hk : 2 ≤ k)
    {S : Finset (Fin (2 * k))}
    (hstate : spanState (even_len_pos hk) S = k + 1) (v : Fin (2 * k)) :
    spanState (even_len_pos hk) (insert v S) = if v ∈ S then k + 1 else 0 := by
  by_cases hv : v ∈ S
  · rw [Finset.insert_eq_of_mem hv, if_pos hv, hstate]
  · rw [if_neg hv]
    obtain ⟨a, rfl⟩ := (even_spanState_eq_opposite_iff hk S).mp hstate
    let b := shiftPoint (2 * k) (even_len_pos hk) a k
    have hab : a ≠ b := even_opposite_ne hk a
    have hbv : b ≠ v := by
      intro heq
      exact hv (by simp [b, ← heq])
    have hva : v ≠ a := by
      intro heq
      exact hv (by simp [heq])
    have hanti : 2 * cwDist a b = 2 * k := by
      dsimp [b]
      rw [cwDist_shiftPoint_of_lt (even_len_pos hk) a (by omega : k < 2 * k)]
    have htriple := geodesicTriple_of_antipodal (even_len_pos hk) a b v hab hbv hva hanti
    have hres : (coordMixedSystem (2 * k) (even_len_pos hk)).Resolving
        (insert v {a, shiftPoint (2 * k) (even_len_pos hk) a k}) := by
      apply (coord_mixed_resolving_iff_geodesicTriple (by omega : 3 ≤ 2 * k) _).mpr
      exact ⟨a, by simp, b, by simp [b], v, by simp, htriple⟩
    exact spanState_of_resolving _ (by simp) hres

/-- The exact row of the lumped transition-count matrix at the exceptional
even state: two repetitions and `2k-2` absorbing draws. -/
theorem even_opposite_transition_count {k : Nat} (hk : 2 ≤ k)
    {S : Finset (Fin (2 * k))}
    (hstate : spanState (even_len_pos hk) S = k + 1) (s : Nat) :
    ((Finset.univ : Finset (Fin (2 * k))).filter fun v =>
      spanState (even_len_pos hk) (insert v S) = s).card =
      if s = k + 1 then 2 else if s = 0 then 2 * k - 2 else 0 := by
  have hcard : S.card = 2 := by
    obtain ⟨a, rfl⟩ := (even_spanState_eq_opposite_iff hk S).mp hstate
    simp [Finset.card_pair (even_opposite_ne hk a)]
  by_cases hs : s = k + 1
  · rw [if_pos hs]
    have hfilter : ((Finset.univ : Finset (Fin (2 * k))).filter fun v =>
        spanState (even_len_pos hk) (insert v S) = s) = S := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        even_opposite_insert_spanState hk hstate v, hs]
      by_cases hv : v ∈ S <;> simp [hv]
    rw [hfilter, hcard]
  · rw [if_neg hs]
    by_cases hz : s = 0
    · rw [if_pos hz]
      have hfilter : ((Finset.univ : Finset (Fin (2 * k))).filter fun v =>
          spanState (even_len_pos hk) (insert v S) = s) = Finset.univ \ S := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          even_opposite_insert_spanState hk hstate v, hz]
        by_cases hv : v ∈ S <;> simp [hv]
      rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin, hcard]
    · rw [if_neg hz]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have heq := (Finset.mem_filter.mp hv).2
      rw [even_opposite_insert_spanState hk hstate v] at heq
      split_ifs at heq with hvS
      · exact hs heq.symm
      · exact hz heq.symm

end ProbMetricDimProof.Cycle
