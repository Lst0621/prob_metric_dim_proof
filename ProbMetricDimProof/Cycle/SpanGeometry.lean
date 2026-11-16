import ProbMetricDimProof.Cycle.GeodesicGaps

/-!
# Endpoints of a shortest containing arc

These geometric lemmas support the independent span-state Markov proof for
mixed cycles.  No resolving-profile counts are used.
-/

namespace ProbMetricDimProof.Cycle

attribute [local instance] Classical.propDecidable

theorem span_empty {n : Nat} (hn : 0 < n) :
    span hn (∅ : Finset (Fin n)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (span_le_iff_block hn ∅ 0).mpr ⟨⟨0, hn⟩, Finset.empty_subset _⟩

theorem span_le_length {n : Nat} (hn : 0 < n) (S : Finset (Fin n)) :
    span hn S ≤ n := by
  apply (span_le_iff_block hn S n).mpr
  refine ⟨⟨0, hn⟩, ?_⟩
  intro x _
  exact (mem_block_iff_cwDist_lt hn le_rfl).mpr (Nat.mod_lt _ hn)

theorem span_eq_zero_iff {n : Nat} (hn : 0 < n) (S : Finset (Fin n)) :
    span hn S = 0 ↔ S = ∅ := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (span_le_iff_block hn S 0).mp (by omega)
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have := ha hx
    simp [block] at this
  · rintro rfl
    exact span_empty hn

theorem span_pos_iff {n : Nat} (hn : 0 < n) (S : Finset (Fin n)) :
    0 < span hn S ↔ S.Nonempty := by
  rw [Nat.pos_iff_ne_zero, Finset.nonempty_iff_ne_empty]
  exact not_congr (span_eq_zero_iff hn S)

theorem span_mono {n : Nat} (hn : 0 < n) {S T : Finset (Fin n)} (hST : S ⊆ T) :
    span hn S ≤ span hn T := by
  obtain ⟨a, ha⟩ := (span_le_iff_block hn T (span hn T)).mp le_rfl
  exact (span_le_iff_block hn S (span hn T)).mpr ⟨a, hST.trans ha⟩

/-- Any two vertices in a block of `r` consecutive vertices are at distance
strictly less than `r`, including when the containing block is not short. -/
theorem dist_lt_of_mem_block {n r : Nat} (hn : 0 < n) (hr : r ≤ n)
    {a x y : Fin n} (hx : x ∈ block n hn a r) (hy : y ∈ block n hn a r) :
    dist x y < r := by
  have hxc := cwDist_lt_of_mem_block hn hr hx
  have hyc := cwDist_lt_of_mem_block hn hr hy
  rw [dist_coordinates_public hn a x y]
  apply lt_of_le_of_lt (min_le_left _ _)
  split_ifs <;> omega

/-- On a short arc the distance between its first and last vertices is its
number of edges. -/
theorem dist_arc_endpoints {n r : Nat} (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (hhalf : 2 * (r - 1) ≤ n) (a : Fin n) :
    dist a (shiftPoint n hn a (r - 1)) = r - 1 := by
  rw [dist_coordinates_public hn a a (shiftPoint n hn a (r - 1)),
    cwDist_shiftPoint_of_lt hn a (by omega : r - 1 < n)]
  have hz : cwDist a a = 0 := by simp [cwDist]
  rw [hz, if_pos (Nat.zero_le _), Nat.sub_zero]
  exact min_eq_left (by omega)

/-- A short containing arc whose two endpoints are landmarks is shortest. -/
theorem span_eq_of_endpoints {n r : Nat} (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (hhalf : 2 * (r - 1) ≤ n) {S : Finset (Fin n)} {a : Fin n}
    (hsub : S ⊆ block n hn a r) (ha : a ∈ S)
    (hb : shiftPoint n hn a (r - 1) ∈ S) :
    span hn S = r := by
  apply Nat.le_antisymm ((span_le_iff_block hn S r).mpr ⟨a, hsub⟩)
  obtain ⟨c, hc⟩ := (span_le_iff_block hn S (span hn S)).mp le_rfl
  have hdist := dist_lt_of_mem_block hn (span_le_length hn S) (hc ha) (hc hb)
  rw [dist_arc_endpoints hn hr hrn hhalf] at hdist
  omega

/-- Both endpoints of every shortest containing arc are landmarks. -/
theorem exists_span_endpoints {n : Nat} (hn : 0 < n) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    ∃ a : Fin n, S ⊆ block n hn a (span hn S) ∧ a ∈ S ∧
      shiftPoint n hn a (span hn S - 1) ∈ S := by
  obtain ⟨a, hsub⟩ := (span_le_iff_block hn S (span hn S)).mp le_rfl
  have hspan := span_le_length hn S
  have hpos := (span_pos_iff hn S).mpr hS
  have ha : a ∈ S := by
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image S (cwDist a) hS
    have hxc := cwDist_lt_of_mem_block hn hspan (hsub hx)
    have hshort : span hn S ≤ span hn S - cwDist a x := by
      apply (span_le_iff_block hn S _).mpr
      refine ⟨x, ?_⟩
      intro y hy
      apply (mem_block_iff_cwDist_lt hn (by omega : span hn S - cwDist a x ≤ n)).mpr
      have hyc := cwDist_lt_of_mem_block hn hspan (hsub hy)
      rw [cwDist_coordinates_public hn a x y, if_pos (hmin y hy)]
      omega
    have heq : a = x := (cwDist_eq_zero_iff hn a x).mp (by omega)
    exact heq ▸ hx
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image S (cwDist a) hS
  have hbc := cwDist_lt_of_mem_block hn hspan (hsub hb)
  have hshort : span hn S ≤ cwDist a b + 1 := by
    apply (span_le_iff_block hn S _).mpr
    refine ⟨a, ?_⟩
    intro x hx
    exact mem_block_of_cwDist_lt hn (by have := hmax x hx; omega)
  have hoff : cwDist a b = span hn S - 1 := by omega
  refine ⟨a, hsub, ha, ?_⟩
  rw [← hoff, shiftPoint_cwDist]
  exact hb

theorem span_singleton {n : Nat} (hn : 0 < n) (a : Fin n) :
    span hn {a} = 1 := by
  apply span_eq_of_endpoints hn (by omega) (by omega) (by omega)
  · intro x hx
    have hxa : x = a := Finset.mem_singleton.mp hx
    subst x
    exact mem_block_self hn a (by omega)
  · simp
  · simp [shiftPoint_zero]

theorem span_pair {n : Nat} (hn : 0 < n) (a b : Fin n) :
    span hn {a, b} = dist a b + 1 := by
  apply Nat.le_antisymm
  · apply (span_le_iff_block hn _ _).mpr
    by_cases h : cwDist a b ≤ cwDist b a
    · refine ⟨a, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact mem_block_self hn _ (by omega)
      · have hxb : x = b := Finset.mem_singleton.mp hx
        subst x
        apply mem_block_of_cwDist_lt hn
        simp only [dist, min_eq_left h]
        omega
    · refine ⟨b, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · apply mem_block_of_cwDist_lt hn
        simp only [dist, min_eq_right (le_of_not_ge h)]
        omega
      · have hxb : x = b := Finset.mem_singleton.mp hx
        subst x
        exact mem_block_self hn b (by omega)
  · obtain ⟨c, hc⟩ := (span_le_iff_block hn {a, b} (span hn {a, b})).mp le_rfl
    have hlt := dist_lt_of_mem_block hn (span_le_length hn {a, b})
      (hc (by simp : a ∈ ({a, b} : Finset (Fin n))))
      (hc (by simp : b ∈ ({a, b} : Finset (Fin n))))
    omega

theorem twice_dist_le_length {n : Nat} (hn : 0 < n) (a b : Fin n) :
    2 * dist a b ≤ n := by
  by_cases h : a = b
  · subst b
    simp [dist_self]
  · have hsum := cwDist_add_rev_eq_of_ne hn h
    unfold dist
    by_cases hle : cwDist a b ≤ cwDist b a
    · rw [min_eq_left hle]
      omega
    · rw [min_eq_right (le_of_not_ge hle)]
      omega

/-- State zero is absorbing, states `1,...,n` record the transient span,
and `n+1` records the empty initial state. -/
noncomputable def spanState {n : Nat} (hn : 0 < n) (S : Finset (Fin n)) : Nat :=
  if S = ∅ then n + 1 else if (coordMixedSystem n hn).Resolving S then 0 else span hn S

@[simp] theorem spanState_empty {n : Nat} (hn : 0 < n) :
    spanState hn (∅ : Finset (Fin n)) = n + 1 := by simp [spanState]

theorem spanState_of_resolving {n : Nat} (hn : 0 < n) {S : Finset (Fin n)}
    (hS : S.Nonempty) (hres : (coordMixedSystem n hn).Resolving S) :
    spanState hn S = 0 := by simp [spanState, hS.ne_empty, hres]

theorem spanState_of_nonempty_nonResolving {n : Nat} (hn : 0 < n)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hnot : ¬ (coordMixedSystem n hn).Resolving S) :
    spanState hn S = span hn S := by simp [spanState, hS.ne_empty, hnot]

theorem spanState_eq_zero_iff {n : Nat} (hn : 0 < n) (S : Finset (Fin n)) :
    spanState hn S = 0 ↔ (coordMixedSystem n hn).Resolving S := by
  by_cases hS : S = ∅
  · subst S
    simp only [spanState_empty, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff]
    intro hres
    obtain ⟨s, hs, _⟩ := hres (ResolverSystem.MixedObj.vertex ⟨0, hn⟩)
      (ResolverSystem.MixedObj.edge ⟨0, hn⟩) (by simp)
    simp at hs
  · have hpos := (span_pos_iff hn S).mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    have hne := Nat.ne_of_gt hpos
    simp only [spanState, hS, ↓reduceIte]
    split_ifs with hres <;> simp_all

theorem spanState_singleton {n : Nat} (hn : 3 ≤ n) (a : Fin n) :
    spanState (by omega : 0 < n) {a} = 1 := by
  have hnot : ¬ (coordMixedSystem n (by omega : 0 < n)).Resolving {a} := by
    intro hres
    have hc := ((mixed_resolving_iff_card_and_not_block hn {a}).mp hres).1
    simp at hc
  rw [spanState_of_nonempty_nonResolving _ (by simp) hnot, span_singleton]

theorem spanState_univ {n : Nat} (hn : 3 ≤ n) :
    spanState (by omega : 0 < n) (Finset.univ : Finset (Fin n)) = 0 := by
  apply (spanState_eq_zero_iff _ _).mpr
  apply (mixed_resolving_iff_card_and_not_block hn _).mpr
  constructor
  · simpa using hn
  · rintro ⟨a, ha⟩
    have hcard := Finset.card_le_card ha
    rw [Finset.card_univ, Fintype.card_fin,
      card_block_eq (by omega : 0 < n) (by omega : (n + 1) / 2 ≤ n)] at hcard
    omega

end ProbMetricDimProof.Cycle
