import ProbMetricDimProof.Cycle.StandardResolving
import ProbMetricDimProof.Cycle.MixedPDim
import Mathlib.Data.Finset.Max

/-! # Cyclic gaps, the span, and geodesic triples -/

namespace ProbMetricDimProof.Cycle

attribute [local instance] Classical.propDecidable

theorem shiftPoint_period {n : Nat} (hn : 0 < n) (a : Fin n) : shiftPoint n hn a n = a := by
  apply Fin.ext
  simp [shiftPoint, Nat.mod_eq_of_lt a.isLt]

theorem shiftPoint_add {n : Nat} (hn : 0 < n) (a : Fin n) (r t : Nat) :
    shiftPoint n hn (shiftPoint n hn a r) t = shiftPoint n hn a (r + t) := by
  apply Fin.ext
  have h := (Nat.mod_modEq (a.val + r) n).add (Nat.ModEq.rfl (a := t) (n := n))
  change ((a.val + r) % n + t) % n = (a.val + r + t) % n at h
  simpa only [shiftPoint, Nat.add_assoc] using h

theorem cwDist_coordinates_public {n : Nat} (hn : 0 < n) (a s t : Fin n) :
    cwDist s t = if cwDist a s ≤ cwDist a t then cwDist a t - cwDist a s
      else n - (cwDist a s - cwDist a t) := by
  have hs : cwDist a s < n := Nat.mod_lt _ hn
  have ht : cwDist a t < n := Nat.mod_lt _ hn
  conv_lhs => rw [← shiftPoint_cwDist hn a s, ← shiftPoint_cwDist hn a t]
  by_cases hle : cwDist a s ≤ cwDist a t
  · rw [if_pos hle]
    exact cwDist_shift_of_le hn hle ht
  · rw [if_neg hle]
    exact cwDist_shift_rev_of_lt hn (by omega) hs

/-- A cyclic gap starts at a landmark and ends at the next landmark clockwise.
For a singleton the next landmark is itself and the gap is the whole circumference. -/
structure IsCyclicGap {n : Nat} (hn : 0 < n) (S : Finset (Fin n)) (a : Fin n) (g : Nat) : Prop where
  start_mem : a ∈ S
  pos : 0 < g
  le_length : g ≤ n
  next_mem : shiftPoint n hn a g ∈ S
  minimal : ∀ x ∈ S, x ≠ a → g ≤ cwDist a x

theorem exists_cyclicGap {n : Nat} (hn : 0 < n) (S : Finset (Fin n)) (a : Fin n) (ha : a ∈ S) :
    ∃ g, IsCyclicGap hn S a g := by
  have hex : ∃ g : Nat, 0 < g ∧ shiftPoint n hn a g ∈ S :=
    ⟨n, hn, by simpa only [shiftPoint_period] using ha⟩
  refine ⟨Nat.find hex, ha, (Nat.find_spec hex).1,
    Nat.find_min' hex ⟨hn, by simpa only [shiftPoint_period] using ha⟩,
    (Nat.find_spec hex).2, ?_⟩
  intro x hx hxa
  apply Nat.find_min' hex
  exact ⟨cwDist_pos_of_ne hn hxa.symm, by simpa only [shiftPoint_cwDist] using hx⟩

theorem large_cyclicGap_implies_block {n : Nat} (hn : 0 < n) {S : Finset (Fin n)}
    {a : Fin n} {g : Nat} (hg : IsCyclicGap hn S a g) (hlarge : n / 2 < g) :
    InSomeBlock hn ((n + 1) / 2) S := by
  have hr : 0 < (n + 1) / 2 := by omega
  by_cases hgn : g = n
  · refine ⟨a, ?_⟩
    intro x hx
    have heq : x = a := by
      by_contra hxa
      have hmin := hg.minimal x hx hxa
      have hlt : cwDist a x < n := Nat.mod_lt _ hn
      omega
    subst x
    exact mem_block_self hn a hr
  · have hglt : g < n := by have := hg.le_length; omega
    let b := shiftPoint n hn a g
    have hbg : cwDist a b = g := cwDist_shiftPoint_of_lt hn a hglt
    refine ⟨b, ?_⟩
    intro x hx
    apply (mem_block_iff_cwDist_lt hn (by omega : (n + 1) / 2 ≤ n)).mpr
    have hcoord := cwDist_coordinates_public hn a b x
    rw [hbg] at hcoord
    have hxt : cwDist a x < n := Nat.mod_lt _ hn
    by_cases hxa : x = a
    · subst x
      have hz : cwDist a a = 0 := (cwDist_eq_zero_iff hn a a).mpr rfl
      rw [hz, if_neg (by have := hg.pos; omega)] at hcoord
      omega
    · have hmin := hg.minimal x hx hxa
      rw [if_pos hmin] at hcoord
      omega

theorem block_implies_large_cyclicGap {n : Nat} (hn : 0 < n) {S : Finset (Fin n)}
    (hS : S.Nonempty) (hblock : InSomeBlock hn ((n + 1) / 2) S) :
    ∃ a g, IsCyclicGap hn S a g ∧ n / 2 < g := by
  obtain ⟨c, hc⟩ := hblock
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S (cwDist c) hS
  obtain ⟨g, hg⟩ := exists_cyclicGap hn S a ha
  refine ⟨a, g, hg, ?_⟩
  by_contra hnot
  have hgle : g ≤ n / 2 := by omega
  have haoff := cwDist_lt_of_mem_block hn (by omega : (n + 1) / 2 ≤ n) (hc ha)
  have hsumlt : cwDist c a + g < n := by omega
  have hsum := cwDist_shiftPoint_of_lt hn c hsumlt
  have hshift := shiftPoint_add hn c (cwDist c a) g
  rw [shiftPoint_cwDist] at hshift
  rw [← hshift] at hsum
  have hle := hmax _ hg.next_mem
  rw [hsum] at hle
  have := hg.pos
  omega

def CyclicGapsAtMostHalf {n : Nat} (hn : 0 < n) (S : Finset (Fin n)) : Prop :=
  ∀ a g, IsCyclicGap hn S a g → g ≤ n / 2

theorem cyclicGapsAtMostHalf_iff_not_block {n : Nat} (hn : 0 < n) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    CyclicGapsAtMostHalf hn S ↔ ¬ InSomeBlock hn ((n + 1) / 2) S := by
  constructor
  · intro h hb
    obtain ⟨a, g, hg, hlarge⟩ := block_implies_large_cyclicGap hn hS hb
    have hle := h a g hg
    omega
  · intro h a g hg
    by_contra hnot
    exact h (large_cyclicGap_implies_block hn hg (by omega))

theorem mixed_resolving_iff_card_and_not_block {n : Nat} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    (coordMixedSystem n (by omega)).Resolving S ↔
      3 ≤ S.card ∧ ¬ InSomeBlock (by omega : 0 < n) ((n + 1) / 2) S := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have heq : n = 2 * k := by omega
    clear hk
    subst n
    have hkk : 2 ≤ k := by omega
    have hceil : (2 * k + 1) / 2 = k := by omega
    rw [hceil]
    constructor
    · intro hres
      have hnot : ¬ (S.card ≤ 2 ∨ InSomeBlock (even_len_pos hkk) k S) :=
        fun h => (coord_even_nonResolving_iff_block_or_small hkk S).mpr h hres
      exact ⟨by omega, fun hb => hnot (Or.inr hb)⟩
    · rintro ⟨hc, hb⟩
      by_contra hnres
      rcases (coord_even_nonResolving_iff_block_or_small hkk S).mp hnres with hsmall | hblock
      · omega
      · exact hb hblock
  · have heq : n = 2 * k + 1 := by omega
    clear hk
    subst n
    have hkk : 1 ≤ k := by omega
    have hceil : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hceil]
    constructor
    · intro hres
      have hb : ¬ InSomeBlock (odd_len_pos k) (k + 1) S :=
        fun h => (coord_odd_nonResolving_iff_block hkk S).mpr h hres
      exact ⟨odd_not_inSomeBlock_card_ge_three hkk hb, hb⟩
    · rintro ⟨_, hb⟩
      by_contra hnres
      exact hb ((coord_odd_nonResolving_iff_block hkk S).mp hnres)

theorem coord_mixed_resolving_iff_cyclicGaps {n : Nat} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    (coordMixedSystem n (by omega)).Resolving S ↔
      3 ≤ S.card ∧ CyclicGapsAtMostHalf (by omega : 0 < n) S := by
  rw [mixed_resolving_iff_card_and_not_block hn]
  constructor
  · rintro ⟨hc, hb⟩
    exact ⟨hc, (cyclicGapsAtMostHalf_iff_not_block (by omega) (Finset.card_pos.mp (by omega))).mpr hb⟩
  · rintro ⟨hc, hg⟩
    exact ⟨hc, (cyclicGapsAtMostHalf_iff_not_block (by omega) (Finset.card_pos.mp (by omega))).mp hg⟩

private theorem exists_containing_block {n : Nat} (hn : 0 < n) (S : Finset (Fin n)) :
    ∃ r, InSomeBlock hn r S := by
  let a : Fin n := ⟨0, hn⟩
  refine ⟨n, a, ?_⟩
  intro x hx
  exact (mem_block_iff_cwDist_lt hn le_rfl).mpr (Nat.mod_lt _ hn)

/-- Number of vertices in a shortest clockwise block containing the landmarks. -/
noncomputable def span {n : Nat} (hn : 0 < n) (S : Finset (Fin n)) : Nat :=
  Nat.find (exists_containing_block hn S)

theorem span_le_iff_block {n : Nat} (hn : 0 < n) (S : Finset (Fin n)) (r : Nat) :
    span hn S ≤ r ↔ InSomeBlock hn r S := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Nat.find_spec (exists_containing_block hn S)
    refine ⟨a, ha.trans ?_⟩
    unfold block
    exact Finset.image_subset_image (Finset.range_mono h)
  · intro h
    exact Nat.find_min' _ h

theorem coord_mixed_nonResolving_iff_span {n : Nat} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    ¬ (coordMixedSystem n (by omega)).Resolving S ↔
      S.card ≤ 2 ∨ span (by omega) S ≤ (n + 1) / 2 := by
  rw [span_le_iff_block]
  constructor
  · intro hnot
    by_cases hsmall : S.card ≤ 2
    · exact Or.inl hsmall
    · right
      by_contra hb
      exact hnot ((mixed_resolving_iff_card_and_not_block hn S).mpr ⟨by omega, hb⟩)
  · intro hnon hres
    have h := (mixed_resolving_iff_card_and_not_block hn S).mp hres
    rcases hnon with hsmall | hb
    · omega
    · exact h.2 hb

theorem dist_coordinates_public {n : Nat} (hn : 0 < n) (a s t : Fin n) :
    dist s t = min (if cwDist a s ≤ cwDist a t then cwDist a t - cwDist a s
      else cwDist a s - cwDist a t)
      (n - (if cwDist a s ≤ cwDist a t then cwDist a t - cwDist a s
        else cwDist a s - cwDist a t)) := by
  have hs : cwDist a s < n := Nat.mod_lt _ hn
  have ht : cwDist a t < n := Nat.mod_lt _ hn
  conv_lhs => rw [← shiftPoint_cwDist hn a s, ← shiftPoint_cwDist hn a t]
  exact dist_shift_eq_min_diff hn hs ht

theorem geodesicTriple_of_ordered_offsets {n : Nat} (hn : 0 < n) (x y z : Fin n)
    (hpos : 0 < cwDist x y) (hlt : cwDist x y < cwDist x z)
    (hfirst : 2 * cwDist x y ≤ n) (hmiddle : 2 * (cwDist x z - cwDist x y) ≤ n)
    (hlast : 2 * (n - cwDist x z) ≤ n) : GeodesicTriple x y z := by
  have hzero : cwDist x x = 0 := by simp [cwDist]
  have hybound : cwDist x y < n := Nat.mod_lt _ hn
  have hzbound : cwDist x z < n := Nat.mod_lt _ hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    rw [← heq, hzero] at hpos
    omega
  · intro heq
    rw [heq] at hlt
    omega
  · intro heq
    rw [heq, hzero] at hlt
    omega
  · rw [dist_coordinates_public hn x x y, dist_coordinates_public hn x y z,
      dist_coordinates_public hn x z x]
    simp only [hzero, Nat.zero_le, if_true, Nat.sub_zero]
    split_ifs <;> omega

theorem geodesicTriple_of_antipodal {n : Nat} (hn : 0 < n) (x y z : Fin n)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hanti : 2 * cwDist x y = n) : GeodesicTriple x y z := by
  have hzero : cwDist x x = 0 := by simp [cwDist]
  have hybound : cwDist x y < n := Nat.mod_lt _ hn
  have hzbound : cwDist x z < n := Nat.mod_lt _ hn
  have hypos := cwDist_pos_of_ne hn hxy
  have hzpos := cwDist_pos_of_ne hn hzx.symm
  have hne : cwDist x y ≠ cwDist x z := by
    intro heq
    apply hyz
    rw [← shiftPoint_cwDist hn x y, ← shiftPoint_cwDist hn x z, heq]
  refine ⟨hxy, hyz, hzx, ?_⟩
  rw [dist_coordinates_public hn x x y, dist_coordinates_public hn x y z,
    dist_coordinates_public hn x z x]
  simp only [hzero, Nat.zero_le, if_true, Nat.sub_zero]
  split_ifs <;> omega

theorem no_geodesicTriple_in_block {n : Nat} (hn : 0 < n) {S : Finset (Fin n)}
    (hblock : InSomeBlock hn ((n + 1) / 2) S) : ¬ ContainsGeodesicTriple S := by
  obtain ⟨a, ha⟩ := hblock
  rintro ⟨x, hx, y, hy, z, hz, hgeo⟩
  have hxb := cwDist_lt_of_mem_block hn (by omega : (n + 1) / 2 ≤ n) (ha hx)
  have hyb := cwDist_lt_of_mem_block hn (by omega : (n + 1) / 2 ≤ n) (ha hy)
  have hzb := cwDist_lt_of_mem_block hn (by omega : (n + 1) / 2 ≤ n) (ha hz)
  have hper := hgeo.2.2.2
  rw [dist_coordinates_public hn a x y, dist_coordinates_public hn a y z,
    dist_coordinates_public hn a z x] at hper
  split_ifs at hper <;> omega

theorem containsGeodesicTriple_of_mixed_resolving {n : Nat} (hn : 3 ≤ n) (S : Finset (Fin n))
    (hres : (coordMixedSystem n (by omega)).Resolving S) : ContainsGeodesicTriple S := by
  have hcrit := (coord_mixed_resolving_iff_cyclicGaps hn S).mp hres
  have hnpos : 0 < n := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hzero : cwDist x x = 0 := by simp [cwDist]
  let T := S.filter (fun v => cwDist x v ≤ n / 2)
  have hxT : x ∈ T := by simp [T, hx, hzero]
  obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image T (cwDist x) ⟨x, hxT⟩
  have hyS : y ∈ S := (Finset.mem_filter.mp hyT).1
  have hyhalf : cwDist x y ≤ n / 2 := (Finset.mem_filter.mp hyT).2
  obtain ⟨gx, hgx⟩ := exists_cyclicGap hnpos S x hx
  have hgxhalf := hcrit.2 x gx hgx
  have hgxlt : gx < n := by omega
  have hxnext : shiftPoint n hnpos x gx ∈ T := by
    simp only [T, Finset.mem_filter]
    exact ⟨hgx.next_mem, by rwa [cwDist_shiftPoint_of_lt hnpos x hgxlt]⟩
  have hypos : 0 < cwDist x y := by
    have hh := hmax _ hxnext
    rw [cwDist_shiftPoint_of_lt hnpos x hgxlt] at hh
    have := hgx.pos
    omega
  obtain ⟨g, hg⟩ := exists_cyclicGap hnpos S y hyS
  have hghalf := hcrit.2 y g hg
  have hsumle : cwDist x y + g ≤ n := by omega
  have hshift := shiftPoint_add hnpos x (cwDist x y) g
  rw [shiftPoint_cwDist] at hshift
  by_cases hsumeq : cwDist x y + g = n
  · have hanti : 2 * cwDist x y = n := by omega
    have hcardpair : ({x, y} : Finset (Fin n)).card < S.card := by
      have hle : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨z, hz, hzpair⟩ := Finset.exists_mem_notMem_of_card_lt_card hcardpair
    have hzx : z ≠ x := fun heq => hzpair (by simp [heq])
    have hzy : z ≠ y := fun heq => hzpair (by simp [heq])
    have hxy : x ≠ y := by intro heq; rw [← heq, hzero] at hypos; omega
    exact ⟨x, hx, y, hyS, z, hz, geodesicTriple_of_antipodal hnpos x y z hxy hzy.symm hzx hanti⟩
  · let z := shiftPoint n hnpos y g
    have hzS : z ∈ S := hg.next_mem
    have hzoff : cwDist x z = cwDist x y + g := by
      rw [show z = shiftPoint n hnpos x (cwDist x y + g) from hshift]
      exact cwDist_shiftPoint_of_lt hnpos x (by omega)
    have hzlarge : n / 2 < cwDist x z := by
      by_contra hnot
      have hzT : z ∈ T := Finset.mem_filter.mpr ⟨hzS, by omega⟩
      have hle := hmax _ hzT
      have := hg.pos
      omega
    refine ⟨x, hx, y, hyS, z, hzS, geodesicTriple_of_ordered_offsets hnpos x y z hypos
      (by have := hg.pos; omega) (by omega) (by omega) (by omega)⟩

theorem coord_mixed_resolving_iff_geodesicTriple {n : Nat} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    (coordMixedSystem n (by omega)).Resolving S ↔ ContainsGeodesicTriple S := by
  constructor
  · exact containsGeodesicTriple_of_mixed_resolving hn S
  · intro htriple
    apply (mixed_resolving_iff_card_and_not_block hn S).mpr
    constructor
    · by_contra hsmall
      exact card_le_two_no_geodesicTriple (by omega : S.card ≤ 2) htriple
    · exact fun hb => no_geodesicTriple_in_block (by omega) hb htriple

/-- Lemma 4.6, cyclic-gap form: a set of vertices of `C_n` is mixed resolving exactly
when it has at least three vertices and every cyclic gap is at most half the cycle. -/
theorem mixed_resolving_iff_cyclicGaps {n : Nat} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    Graph.MixedResolving (SimpleGraph.cycleGraph n) S ↔
      3 ≤ S.card ∧ CyclicGapsAtMostHalf (by omega : 0 < n) S := by
  rw [mixed_resolving_cycleGraph_iff hn, coord_mixed_resolving_iff_cyclicGaps hn]

/-- Lemma 4.6, span form: a set of vertices of `C_n` is not mixed resolving exactly
when it has at most two vertices or its span is at most `⌈n/2⌉`. -/
theorem mixed_nonResolving_iff_span {n : Nat} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    ¬ Graph.MixedResolving (SimpleGraph.cycleGraph n) S ↔
      S.card ≤ 2 ∨ span (by omega) S ≤ (n + 1) / 2 := by
  rw [mixed_resolving_cycleGraph_iff hn, coord_mixed_nonResolving_iff_span hn]

/-- Lemma 4.6, geodesic-triple form: a set of vertices of `C_n` is mixed resolving
exactly when it contains three distinct vertices whose pairwise distances sum to `n`. -/
theorem mixed_resolving_iff_geodesicTriple {n : Nat} (hn : 3 ≤ n)
    (S : Finset (Fin n)) :
    Graph.MixedResolving (SimpleGraph.cycleGraph n) S ↔
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
        (SimpleGraph.cycleGraph n).dist x y + (SimpleGraph.cycleGraph n).dist y z +
          (SimpleGraph.cycleGraph n).dist z x = n := by
  rw [mixed_resolving_cycleGraph_iff hn, coord_mixed_resolving_iff_geodesicTriple hn]
  simp only [ContainsGeodesicTriple, GeodesicTriple, cycleGraph_dist (by omega : 2 ≤ n)]

end ProbMetricDimProof.Cycle
