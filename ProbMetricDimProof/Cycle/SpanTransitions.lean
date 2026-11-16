import ProbMetricDimProof.Cycle.SpanGeometry
import ProbMetricDimProof.Cycle.SpanTransitionCounts

/-!
# Geometric transitions between cycle span classes

The shortest containing arc has marked endpoints. Inserting a vertex outside
that arc either extends it clockwise, extends it counterclockwise, or produces
a geodesic triple. These are the transitions counted in the paper's Markov
proof, independently of the resolving-profile enumeration.
-/

namespace ProbMetricDimProof.Cycle

attribute [local instance] Classical.propDecidable

theorem block_mono_length {n : Nat} (hn : 0 < n) (a : Fin n) {r s : Nat}
    (hrs : r ≤ s) : block n hn a r ⊆ block n hn a s := by
  unfold block
  exact Finset.image_subset_image (Finset.range_mono hrs)

theorem not_resolving_of_short_block {n : Nat} (hn : 3 ≤ n)
    {S : Finset (Fin n)} {a : Fin n} {r : Nat}
    (hr : r ≤ (n + 1) / 2) (hsub : S ⊆ block n (by omega) a r) :
    ¬ (coordMixedSystem n (by omega)).Resolving S := by
  intro hres
  exact ((mixed_resolving_iff_card_and_not_block hn S).mp hres).2
    ⟨a, hsub.trans (block_mono_length (by omega) a hr)⟩

theorem insert_arc_right {n : Nat} (hn : 0 < n)
    {S : Finset (Fin n)} {a : Fin n} {r t : Nat}
    (hsub : S ⊆ block n hn a r) (ha : a ∈ S) (hrt : r ≤ t + 1) (ht : t < n) :
    insert (shiftPoint n hn a t) S ⊆ block n hn a (t + 1) ∧
      a ∈ insert (shiftPoint n hn a t) S ∧
      shiftPoint n hn a (t + 1 - 1) ∈ insert (shiftPoint n hn a t) S := by
  refine ⟨Finset.insert_subset_iff.mpr ⟨?_, hsub.trans (block_mono_length hn a hrt)⟩,
    Finset.mem_insert_of_mem ha, ?_⟩
  · exact mem_block_of_cwDist_lt hn (by rw [cwDist_shiftPoint_of_lt hn a ht]; omega)
  · simp

theorem insert_arc_left {n : Nat} (hn : 0 < n)
    {S : Finset (Fin n)} {a : Fin n} {r t : Nat}
    (hr : 0 < r) (hsub : S ⊆ block n hn a r)
    (hb : shiftPoint n hn a (r - 1) ∈ S) (hrt : r ≤ t) (ht : t < n) :
    let v := shiftPoint n hn a t
    insert v S ⊆ block n hn v (n - t + r) ∧
      v ∈ insert v S ∧
      shiftPoint n hn v (n - t + r - 1) ∈ insert v S := by
  dsimp only
  let v := shiftPoint n hn a t
  have hv : cwDist a v = t := cwDist_shiftPoint_of_lt hn a ht
  have hrn : r ≤ n := by omega
  refine ⟨Finset.insert_subset_iff.mpr ⟨mem_block_self hn v (by omega), ?_⟩,
    Finset.mem_insert_self _ _, ?_⟩
  · intro x hx
    have hxoff := cwDist_lt_of_mem_block hn hrn (hsub hx)
    have hc := cwDist_coordinates_public hn a v x
    rw [hv, if_neg (by omega)] at hc
    apply mem_block_of_cwDist_lt hn
    change cwDist v x < n - t + r
    rw [hc]
    omega
  · have hboff : cwDist a (shiftPoint n hn a (r - 1)) = r - 1 :=
      cwDist_shiftPoint_of_lt hn a (by omega)
    have hc := cwDist_coordinates_public hn a v (shiftPoint n hn a (r - 1))
    rw [hv, hboff, if_neg (by omega)] at hc
    have hdist : cwDist v (shiftPoint n hn a (r - 1)) = n - t + r - 1 := by omega
    rw [← hdist, shiftPoint_cwDist hn]
    exact Finset.mem_insert_of_mem hb

theorem resolving_insert_of_both_extensions_large {n : Nat} (hn : 3 ≤ n)
    {S : Finset (Fin n)} {a : Fin n} {r t : Nat}
    (hr : 2 ≤ r) (hrhalf : r ≤ (n + 1) / 2)
    (ha : a ∈ S) (hb : shiftPoint n (by omega : 0 < n) a (r - 1) ∈ S)
    (hrt : r ≤ t) (ht : t < n)
    (hright : (n + 1) / 2 < t + 1) (hleft : (n + 1) / 2 < n - t + r) :
    (coordMixedSystem n (by omega)).Resolving
      (insert (shiftPoint n (by omega) a t) S) := by
  apply (coord_mixed_resolving_iff_geodesicTriple hn _).mpr
  refine ⟨a, Finset.mem_insert_of_mem ha,
    shiftPoint n (by omega) a (r - 1), Finset.mem_insert_of_mem hb,
    shiftPoint n (by omega) a t, Finset.mem_insert_self _ _, ?_⟩
  apply geodesicTriple_of_ordered_offsets (by omega)
  all_goals simp only [cwDist_shiftPoint_of_lt (by omega) a (by omega : r - 1 < n),
    cwDist_shiftPoint_of_lt (by omega) a ht]
  all_goals omega

theorem spanState_eq_of_shortArc {n : Nat} (hn : 3 ≤ n)
    {S : Finset (Fin n)} {a : Fin n} {r : Nat}
    (hr : 0 < r) (hrhalf : r ≤ (n + 1) / 2)
    (hsub : S ⊆ block n (by omega) a r) (ha : a ∈ S)
    (hb : shiftPoint n (by omega) a (r - 1) ∈ S) :
    spanState (by omega : 0 < n) S = r := by
  rw [spanState_of_nonempty_nonResolving _ ⟨a, ha⟩
    (not_resolving_of_short_block hn hrhalf hsub)]
  exact span_eq_of_endpoints (by omega) hr (by omega) (by omega) hsub ha hb

theorem singleton_of_one_arc {n : Nat} (hn : 0 < n)
    {S : Finset (Fin n)} {a : Fin n}
    (hsub : S ⊆ block n hn a 1) (ha : a ∈ S) : S = {a} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨ha, ?_⟩
  intro x hx
  have hoff := cwDist_lt_of_mem_block hn (by omega : 1 ≤ n) (hsub hx)
  exact ((cwDist_eq_zero_iff hn a x).mp (by omega)).symm

theorem spanState_insert_singleton_offset {n : Nat} (hn : 3 ≤ n)
    (a : Fin n) {t : Nat} (ht : t < n) :
    spanState (by omega : 0 < n) (insert (shiftPoint n (by omega) a t) {a}) =
      min (t + 1) (n - t + 1) := by
  let v := shiftPoint n (by omega : 0 < n) a t
  have hsmall : (insert v {a} : Finset (Fin n)).card ≤ 2 := by
    calc
      (insert v {a} : Finset (Fin n)).card ≤ ({a} : Finset (Fin n)).card + 1 :=
        Finset.card_insert_le _ _
      _ = 2 := by simp
  have hnot : ¬ (coordMixedSystem n (by omega)).Resolving (insert v {a}) := by
    intro hres
    have hc := ((mixed_resolving_iff_card_and_not_block hn _).mp hres).1
    omega
  rw [spanState_of_nonempty_nonResolving _ (by simp) hnot, span_pair]
  rw [dist_coordinates_public (by omega) a v a]
  have hv : cwDist a v = t := cwDist_shiftPoint_of_lt (by omega) a ht
  have hz : cwDist a a = 0 := by simp [cwDist]
  rw [hv, hz]
  split_ifs <;> omega

/-- The geometric transition rule before specializing to odd or even order.
The singleton case includes the even antipodal-pair exception. -/
theorem spanState_insert_arc {n : Nat} (hn : 3 ≤ n)
    {S : Finset (Fin n)} {a : Fin n} {r t : Nat}
    (hr : 0 < r) (hrhalf : r ≤ (n + 1) / 2)
    (hsub : S ⊆ block n (by omega) a r) (ha : a ∈ S)
    (hb : shiftPoint n (by omega) a (r - 1) ∈ S) (ht : t < n) :
    spanState (by omega : 0 < n) (insert (shiftPoint n (by omega) a t) S) =
      if t < r then r else if r = 1 then min (t + 1) (n - t + r)
      else if min (t + 1) (n - t + r) ≤ (n + 1) / 2 then
        min (t + 1) (n - t + r) else 0 := by
  by_cases htr : t < r
  · rw [if_pos htr]
    apply spanState_eq_of_shortArc hn hr hrhalf
    · exact Finset.insert_subset_iff.mpr ⟨mem_block_of_cwDist_lt (by omega)
        (by rw [cwDist_shiftPoint_of_lt (by omega) a ht]; exact htr), hsub⟩
    · exact Finset.mem_insert_of_mem ha
    · exact Finset.mem_insert_of_mem hb
  · rw [if_neg htr]
    by_cases hrone : r = 1
    · rw [if_pos hrone]
      subst r
      rw [singleton_of_one_arc (by omega) hsub ha]
      exact spanState_insert_singleton_offset hn a ht
    · rw [if_neg hrone]
      by_cases hsmall : min (t + 1) (n - t + r) ≤ (n + 1) / 2
      · rw [if_pos hsmall]
        by_cases hright : t + 1 ≤ n - t + r
        · rw [min_eq_left hright] at hsmall ⊢
          obtain ⟨hsub', ha', hb'⟩ := insert_arc_right (by omega) hsub ha (by omega) ht
          exact spanState_eq_of_shortArc hn (by omega) hsmall hsub' ha' hb'
        · rw [min_eq_right (by omega : n - t + r ≤ t + 1)] at hsmall ⊢
          obtain ⟨hsub', ha', hb'⟩ := insert_arc_left (by omega) hr hsub hb (by omega) ht
          exact spanState_eq_of_shortArc hn (by omega) hsmall hsub' ha' hb'
      · rw [if_neg hsmall]
        apply (spanState_eq_zero_iff _ _).mpr
        exact resolving_insert_of_both_extensions_large hn (by omega) hrhalf ha hb
          (by omega) ht (by omega) (by omega)

/-- Clockwise offsets enumerate all vertices bijectively. -/
def offsetEquiv {n : Nat} (hn : 0 < n) (a : Fin n) : Fin n ≃ Fin n where
  toFun t := shiftPoint n hn a t.val
  invFun x := ⟨cwDist a x, Nat.mod_lt _ hn⟩
  left_inv t := by apply Fin.ext; exact cwDist_shiftPoint_of_lt hn a t.isLt
  right_inv x := shiftPoint_cwDist hn a x

theorem odd_spanState_insert_arc {k r : Nat} (hk : 1 ≤ k)
    {S : Finset (Fin (2 * k + 1))} {a : Fin (2 * k + 1)}
    (hr : 1 ≤ r) (hrk : r ≤ k + 1)
    (hsub : S ⊆ block (2 * k + 1) (odd_len_pos k) a r) (ha : a ∈ S)
    (hb : shiftPoint (2 * k + 1) (odd_len_pos k) a (r - 1) ∈ S)
    (t : Fin (2 * k + 1)) :
    spanState (odd_len_pos k) (insert (shiftPoint (2 * k + 1) (odd_len_pos k) a t.val) S) =
      oddNextSpan k r t := by
  rw [spanState_insert_arc (by omega) (by omega : 0 < r) (by omega) hsub ha hb t.isLt]
  have ht := t.isLt
  unfold oddNextSpan arcNextSpan
  split_ifs <;> omega

theorem even_spanState_insert_arc {k r : Nat} (hk : 2 ≤ k)
    {S : Finset (Fin (2 * k))} {a : Fin (2 * k)}
    (hr : 1 ≤ r) (hrk : r ≤ k)
    (hsub : S ⊆ block (2 * k) (even_len_pos hk) a r) (ha : a ∈ S)
    (hb : shiftPoint (2 * k) (even_len_pos hk) a (r - 1) ∈ S)
    (t : Fin (2 * k)) :
    spanState (even_len_pos hk) (insert (shiftPoint (2 * k) (even_len_pos hk) a t.val) S) =
      evenNextSpan k r t := by
  rw [spanState_insert_arc (by omega) (by omega : 0 < r) (by omega) hsub ha hb t.isLt]
  have ht := t.isLt
  unfold evenNextSpan
  split_ifs <;> omega

/-- Every odd transient subset belongs to a short-arc state. -/
theorem odd_spanState_le_of_nonempty {k : Nat} (hk : 1 ≤ k)
    {S : Finset (Fin (2 * k + 1))} (hS : S.Nonempty) :
    spanState (odd_len_pos k) S ≤ k + 1 := by
  by_cases hres : (coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S
  · rw [spanState_of_resolving _ hS hres]
    omega
  · rw [spanState_of_nonempty_nonResolving _ hS hres]
    apply (span_le_iff_block _ _ _).mpr
    exact (coord_odd_nonResolving_iff_block hk S).mp hres

/-- The ordinary span-class projection is genuinely lumpable: its draw counts
depend on the state, not on the interior positions of the landmarks. -/
theorem odd_span_transition_count {k : Nat} (hk : 1 ≤ k)
    {S : Finset (Fin (2 * k + 1))} (hS : S.Nonempty)
    (hnot : ¬ (coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S) (s : Nat) :
    ((Finset.univ : Finset (Fin (2 * k + 1))).filter
      (fun v => spanState (odd_len_pos k) (insert v S) = s)).card =
      if s = spanState (odd_len_pos k) S then spanState (odd_len_pos k) S
      else if spanState (odd_len_pos k) S < s ∧ s ≤ k + 1 then 2
      else if s = 0 then spanState (odd_len_pos k) S - 1 else 0 := by
  let r := span (odd_len_pos k) S
  have hr : 1 ≤ r := (span_pos_iff _ _).mpr hS
  have hstate := spanState_of_nonempty_nonResolving _ hS hnot
  have hrk : r ≤ k + 1 := by
    simpa only [r, hstate] using odd_spanState_le_of_nonempty hk hS
  obtain ⟨a, hsub, ha, hb⟩ := exists_span_endpoints (odd_len_pos k) hS
  have heq :
      ((Finset.univ : Finset (Fin (2 * k + 1))).filter
        (fun v => spanState (odd_len_pos k) (insert v S) = s)) =
      ((Finset.univ : Finset (Fin (2 * k + 1))).filter
        (fun t => oddNextSpan k r t = s)).image (offsetEquiv (odd_len_pos k) a) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv
      refine ⟨(offsetEquiv (odd_len_pos k) a).symm v, ?_, by simp⟩
      rw [← odd_spanState_insert_arc hk hr hrk hsub ha hb]
      change spanState (odd_len_pos k)
        (insert ((offsetEquiv (odd_len_pos k) a) ((offsetEquiv (odd_len_pos k) a).symm v)) S) = s
      simpa only [Equiv.apply_symm_apply] using hv
    · rintro ⟨t, ht, rfl⟩
      rw [← odd_spanState_insert_arc hk hr hrk hsub ha hb] at ht
      exact ht
  rw [heq, Finset.card_image_of_injective _ (offsetEquiv _ _).injective,
    oddNextSpan_fiber_card hk hr hrk]
  rw [hstate]

theorem card_filter_offsetEquiv {n : Nat} (hn : 0 < n) (a : Fin n)
    (p : Fin n → Prop) [DecidablePred p] :
    ((Finset.univ : Finset (Fin n)).filter p).card =
      ((Finset.univ : Finset (Fin n)).filter
        (fun t => p ((offsetEquiv hn a) t))).card := by
  have heq : ((Finset.univ : Finset (Fin n)).filter p) =
      ((Finset.univ : Finset (Fin n)).filter
        (fun t => p ((offsetEquiv hn a) t))).image (offsetEquiv hn a) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv
      exact ⟨(offsetEquiv hn a).symm v, by simpa using hv, by simp⟩
    · rintro ⟨t, ht, rfl⟩
      exact ht
  rw [heq, Finset.card_image_of_injective _ (offsetEquiv hn a).injective]

/-- Exact ordinary even-cycle rows, including the singleton exception. -/
theorem even_span_transition_count {k : Nat} (hk : 2 ≤ k)
    {S : Finset (Fin (2 * k))} (hS : S.Nonempty)
    (hnot : ¬ (coordMixedSystem (2 * k) (even_len_pos hk)).Resolving S)
    (hregular : spanState (even_len_pos hk) S ≤ k) (s : Nat) :
    ((Finset.univ : Finset (Fin (2 * k))).filter
      (fun v => spanState (even_len_pos hk) (insert v S) = s)).card =
      if spanState (even_len_pos hk) S = 1 then
        (if s = 1 then 1 else if 2 ≤ s ∧ s ≤ k then 2 else if s = k + 1 then 1 else 0)
      else
        (if s = spanState (even_len_pos hk) S then spanState (even_len_pos hk) S
        else if spanState (even_len_pos hk) S < s ∧ s ≤ k then 2
        else if s = 0 then spanState (even_len_pos hk) S else 0) := by
  let r := span (even_len_pos hk) S
  have hr : 1 ≤ r := (span_pos_iff _ _).mpr hS
  have hstate := spanState_of_nonempty_nonResolving _ hS hnot
  have hrk : r ≤ k := by simpa only [r, hstate] using hregular
  obtain ⟨a, hsub, ha, hb⟩ := exists_span_endpoints (even_len_pos hk) hS
  rw [card_filter_offsetEquiv (even_len_pos hk) a
    (fun v => spanState (even_len_pos hk) (insert v S) = s)]
  have hpoint (t : Fin (2 * k)) :
      spanState (even_len_pos hk) (insert ((offsetEquiv (even_len_pos hk) a) t) S) =
        evenNextSpan k r t := even_spanState_insert_arc hk hr hrk hsub ha hb t
  simp_rw [hpoint]
  rw [hstate]
  change ((Finset.univ : Finset (Fin (2 * k))).filter
      (fun t => evenNextSpan k r t = s)).card =
    if r = 1 then
      (if s = 1 then 1 else if 2 ≤ s ∧ s ≤ k then 2 else if s = k + 1 then 1 else 0)
    else
      (if s = r then r else if r < s ∧ s ≤ k then 2 else if s = 0 then r else 0)
  by_cases hrone : r = 1
  · rw [if_pos hrone, hrone]
    exact evenNextSpan_singleton_fiber_card hk s
  · rw [if_neg hrone]
    exact evenNextSpan_fiber_card hk (by omega) hrk s

end ProbMetricDimProof.Cycle
