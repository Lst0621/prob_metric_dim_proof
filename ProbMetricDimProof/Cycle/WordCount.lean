import ProbMetricDimProof.PDim.WordTailSum
import ProbMetricDimProof.PDim.InfiniteSampling
import ProbMetricDimProof.Cycle.GeodesicGaps
import ProbMetricDimProof.Cycle.MarkovProof

/-!
# The mixed-cycle expectation by counting words

Put `b = ⌈n/2⌉`.  With replacement, the marked set after `t` draws is the letter
set of a uniform word of length `t`, so `pdim_m(C_n) = ∑ₜ F(t) / nᵗ`, where `F(t)`
counts the words whose letter set is not mixed resolving (`PDim.WordTailSum`).
By Lemma 4.6 a nonempty letter set is non-resolving exactly when

* (a) it lies in a block of `b` consecutive vertices (equivalently, it has a cyclic
  gap longer than `n/2`); for `t ≥ 1` there are `n (bᵗ - (b-1)ᵗ)` such words, since
  each such letter set has a unique letter starting a containing block; or
* (b) `n` is even and it is an antipodal pair `{x, x + n/2}`; there are `n/2` such
  pairs, each the letter set of `2ᵗ - 2` words.

(c) The empty word contributes `1`, and summing the geometric series gives
`pdim_m(C_n) = 1 + n² / ((n-b)(n-b+1)) + [n even] n / ((n-2)(n-1))`.

Neither the profile-counting proof in `Cycle.MixedPDim` nor the Markov proof in
`Cycle.MarkovProof` is used; the latter is imported only for the final consistency
theorems comparing the three proofs.
-/

namespace ProbMetricDimProof.Cycle

open scoped BigOperators
open SimpleGraph (cycleGraph)

attribute [local instance] Classical.propDecidable

/-! ## Clockwise distances in coordinates -/

theorem cwDist_val {n : Nat} (x y : Fin n) :
    cwDist x y = if x.val ≤ y.val then y.val - x.val else y.val + n - x.val := by
  unfold cwDist
  have hx := x.isLt
  have hy := y.isLt
  split_ifs with h
  · rw [show y.val + n - x.val = (y.val - x.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-! ## (a) Words whose letters lie in a block of `b` consecutive vertices -/

/-- Words of length `t` with all letters in the block of `r` vertices starting at `a`
and using `a` itself. -/
noncomputable def startedWords (n : Nat) (hn : 0 < n) (r t : Nat) (a : Fin n) :
    Finset (Fin t → Fin n) :=
  (Fintype.piFinset fun _ => block n hn a r).filter fun w => a ∈ letterSet w

theorem startedWords_card {n r t : Nat} (hn : 0 < n) (hr0 : 0 < r) (hr : r ≤ n)
    (a : Fin n) : (startedWords n hn r t a).card = r ^ t - (r - 1) ^ t := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Fintype.piFinset fun _ : Fin t => block n hn a r) (fun w => a ∈ letterSet w)
  have hneg : ((Fintype.piFinset fun _ : Fin t => block n hn a r).filter
      fun w => ¬ a ∈ letterSet w) = Fintype.piFinset fun _ => (block n hn a r).erase a := by
    ext w
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_erase, mem_letterSet,
      not_exists]
    constructor
    · rintro ⟨hw, hna⟩ i
      exact ⟨hna i, hw i⟩
    · intro h
      exact ⟨fun i => (h i).2, fun i => (h i).1⟩
  rw [hneg, Fintype.card_piFinset, Fintype.card_piFinset,
    Finset.card_erase_of_mem (mem_block_self hn a hr0), card_block_eq hn hr a] at hsplit
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsplit
  unfold startedWords
  omega

/-- Words of length `t` whose letter set lies in `b = ⌈n/2⌉` consecutive vertices. -/
noncomputable def blockWords (n : Nat) (hn : 0 < n) (t : Nat) : Finset (Fin t → Fin n) :=
  Finset.univ.filter fun w => InSomeBlock hn ((n + 1) / 2) (letterSet w)

/-- A nonempty set in a `b`-block lies in the `b`-block starting at one of its own points. -/
theorem exists_started_block {n : Nat} (hn : 0 < n) {S : Finset (Fin n)} (hS : S.Nonempty)
    (hblock : InSomeBlock hn ((n + 1) / 2) S) :
    ∃ a ∈ S, S ⊆ block n hn a ((n + 1) / 2) := by
  obtain ⟨c, hc⟩ := hblock
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S (cwDist c) hS
  refine ⟨a, ha, fun x hx => ?_⟩
  have hxc := cwDist_lt_of_mem_block hn (by omega : (n + 1) / 2 ≤ n) (hc hx)
  apply mem_block_of_cwDist_lt hn
  have hcoord := cwDist_coordinates_public hn c a x
  simp only [hmin x hx, ↓reduceIte] at hcoord
  omega

/-- The start of a containing `b`-block is unique among the points of the set: it is the
vertex immediately after the unique cyclic gap longer than `n/2`. -/
theorem started_block_unique {n : Nat} (hn : 0 < n) {S : Finset (Fin n)} {a a' : Fin n}
    (ha : a ∈ S) (ha' : a' ∈ S) (hS : S ⊆ block n hn a ((n + 1) / 2))
    (hS' : S ⊆ block n hn a' ((n + 1) / 2)) : a = a' :=
  goodStart_unique hn (by omega) (by omega) ha ha' hS hS'

theorem blockWords_eq_biUnion {n t : Nat} (hn : 0 < n) (ht : 1 ≤ t) :
    blockWords n hn t = Finset.univ.biUnion (startedWords n hn ((n + 1) / 2) t) := by
  ext w
  simp only [blockWords, startedWords, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Fintype.mem_piFinset]
  constructor
  · intro hblock
    obtain ⟨a, ha, hsub⟩ := exists_started_block hn (letterSet_nonempty ht w) hblock
    exact ⟨a, fun i => hsub ((mem_letterSet w _).mpr ⟨i, rfl⟩), ha⟩
  · rintro ⟨a, hw, _⟩
    refine ⟨a, fun x hx => ?_⟩
    obtain ⟨i, rfl⟩ := (mem_letterSet w x).mp hx
    exact hw i

theorem startedWords_pairwiseDisjoint {n t : Nat} (hn : 0 < n) :
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (startedWords n hn ((n + 1) / 2) t) := by
  intro a _ a' _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro w hw hw'
  simp only [startedWords, Finset.mem_filter, Fintype.mem_piFinset] at hw hw'
  have hsub (c : Fin n) (hc : ∀ i, w i ∈ block n hn c ((n + 1) / 2)) :
      letterSet w ⊆ block n hn c ((n + 1) / 2) := by
    intro x hx
    obtain ⟨i, rfl⟩ := (mem_letterSet w x).mp hx
    exact hc i
  exact hne (started_block_unique hn hw.2 hw'.2 (hsub a hw.1) (hsub a' hw'.1))

/-- Step (a): `n (bᵗ - (b-1)ᵗ)` words of length `t ≥ 1` have their letters in a `b`-block. -/
theorem blockWords_card {n t : Nat} (hn : 0 < n) (ht : 1 ≤ t) :
    (blockWords n hn t).card =
      n * (((n + 1) / 2) ^ t - ((n + 1) / 2 - 1) ^ t) := by
  rw [blockWords_eq_biUnion hn ht, Finset.card_biUnion (startedWords_pairwiseDisjoint hn)]
  simp_rw [startedWords_card hn (by omega : 0 < (n + 1) / 2) (by omega : (n + 1) / 2 ≤ n)]
  simp

/-- Lying in a `b`-block is the same as having a cyclic gap longer than `n/2`. -/
theorem inSomeBlock_iff_exists_large_gap {n : Nat} (hn : 0 < n) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    InSomeBlock hn ((n + 1) / 2) S ↔ ∃ a g, IsCyclicGap hn S a g ∧ n / 2 < g :=
  ⟨block_implies_large_cyclicGap hn hS,
    fun ⟨_, _, hg, hlarge⟩ => large_cyclicGap_implies_block hn hg hlarge⟩

/-- Step (a), gap form: `n (bᵗ - (b-1)ᵗ)` words of length `t ≥ 1` have a letter set
with a cyclic gap longer than `n/2`. -/
theorem largeGapWords_card {n t : Nat} (hn : 0 < n) (ht : 1 ≤ t) :
    (Finset.univ.filter fun w : Fin t → Fin n =>
        ∃ a g, IsCyclicGap hn (letterSet w) a g ∧ n / 2 < g).card =
      n * (((n + 1) / 2) ^ t - ((n + 1) / 2 - 1) ^ t) := by
  rw [← blockWords_card hn ht, blockWords]
  congr 1
  apply Finset.filter_congr
  intro w _
  exact (inSomeBlock_iff_exists_large_gap hn (letterSet_nonempty ht w)).symm

/-! ## (b) Antipodal pairs -/

/-- The antipodal pairs `{i, i + n/2}`, indexed by `i < n/2`. -/
def oppositePairs (n : Nat) : Finset (Finset (Fin n)) :=
  Finset.univ.image fun i : Fin (n / 2) =>
    ({⟨i.val, by omega⟩, ⟨i.val + n / 2, by omega⟩} : Finset (Fin n))

theorem oppositePairs_card (n : Nat) : (oppositePairs n).card = n / 2 := by
  unfold oppositePairs
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  have hi := congrArg (fun P : Finset (Fin n) => (⟨i.val, by omega⟩ : Fin n) ∈ P) hij
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_or, eq_iff_iff,
    true_iff] at hi
  ext
  omega

theorem card_of_mem_oppositePairs {n : Nat} {P : Finset (Fin n)} (hP : P ∈ oppositePairs n) :
    P.card = 2 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
  apply Finset.card_pair
  simp only [ne_eq, Fin.ext_iff]
  omega

/-- Lemma 4.6 (small sets): a nonempty set of at most two vertices fails to lie in a
`b`-block exactly when `n` is even and the set is an antipodal pair. -/
theorem small_not_block_iff_antipodal {n : Nat} (hn : 0 < n) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    (S.card ≤ 2 ∧ ¬ InSomeBlock hn ((n + 1) / 2) S) ↔ (Even n ∧ S ∈ oppositePairs n) := by
  constructor
  · rintro ⟨hcard, hblock⟩
    have hpos := hS.card_pos
    rcases (by omega : S.card = 1 ∨ S.card = 2) with h1 | h2
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      exact absurd ⟨x, Finset.singleton_subset_iff.mpr (mem_block_self hn x (by omega))⟩ hblock
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
      have hsum := cwDist_add_rev_eq_of_ne hn hxy
      have hd : ¬ cwDist x y < (n + 1) / 2 := fun hd => hblock ⟨x,
        Finset.insert_subset (mem_block_self hn x (by omega))
          (Finset.singleton_subset_iff.mpr (mem_block_of_cwDist_lt hn hd))⟩
      have hd' : ¬ cwDist y x < (n + 1) / 2 := fun hd' => hblock ⟨y, by
        rw [Finset.pair_comm]
        exact Finset.insert_subset (mem_block_self hn y (by omega))
          (Finset.singleton_subset_iff.mpr (mem_block_of_cwDist_lt hn hd'))⟩
      have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      have hx := x.isLt
      have hy := y.isLt
      simp only [cwDist_val] at hd hd' hsum
      refine ⟨⟨n / 2, by split_ifs at hd hd' hsum <;> omega⟩, Finset.mem_image.mpr ?_⟩
      by_cases hlt : x.val < y.val
      · have hyv : y.val = x.val + n / 2 := by split_ifs at hd hd' hsum <;> omega
        refine ⟨⟨x.val, by split_ifs at hd hd' hsum <;> omega⟩, Finset.mem_univ _, ?_⟩
        ext v
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      · have hxv : x.val = y.val + n / 2 := by split_ifs at hd hd' hsum <;> omega
        refine ⟨⟨y.val, by split_ifs at hd hd' hsum <;> omega⟩, Finset.mem_univ _, ?_⟩
        ext v
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
  · rintro ⟨⟨r, hr⟩, hP⟩
    refine ⟨(card_of_mem_oppositePairs hP).le, ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
    rintro ⟨a, ha⟩
    have h1 := cwDist_lt_of_mem_block hn (by omega) (ha (Finset.mem_insert_self _ _))
    have h2 := cwDist_lt_of_mem_block hn (by omega)
      (ha (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    simp only [cwDist_val] at h1 h2
    have := a.isLt
    have := i.isLt
    split_ifs at h1 h2 <;> omega

/-- Words of length `t ≥ 1` with letter set exactly a given pair: `2ᵗ - 2`. -/
theorem card_words_letterSet_eq_pair {V : Type*} [Fintype V] [DecidableEq V] {x y : V}
    (hxy : x ≠ y) {t : Nat} (ht : 1 ≤ t) :
    (Finset.univ.filter fun w : Fin t → V => letterSet w = {x, y}).card = 2 ^ t - 2 := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Fintype.piFinset fun _ : Fin t => ({x, y} : Finset V))
    (fun w => letterSet w = {x, y})
  have hpos : ((Fintype.piFinset fun _ : Fin t => ({x, y} : Finset V)).filter
      fun w => letterSet w = {x, y}) = Finset.univ.filter fun w => letterSet w = {x, y} := by
    ext w
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    intro hw i
    rw [← hw]
    exact (mem_letterSet w _).mpr ⟨i, rfl⟩
  have hneg : ((Fintype.piFinset fun _ : Fin t => ({x, y} : Finset V)).filter
      fun w => ¬ letterSet w = {x, y}) = {fun _ => x, fun _ => y} := by
    ext w
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hne⟩
      by_cases hX : ∃ i, w i = x
      · by_cases hY : ∃ i, w i = y
        · exfalso
          apply hne
          ext v
          simp only [mem_letterSet, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨i, rfl⟩
            exact hw i
          · rintro (rfl | rfl)
            · exact hX
            · exact hY
        · left
          funext i
          rcases hw i with h | h
          · exact h
          · exact absurd ⟨i, h⟩ hY
      · right
        funext i
        rcases hw i with h | h
        · exact absurd ⟨i, h⟩ hX
        · exact h
    · have hmiss (c d : V) (hcd : c ≠ d) :
          ¬ letterSet (fun _ : Fin t => c) = {c, d} ∧ ¬ letterSet (fun _ : Fin t => d) = {c, d} := by
        constructor
        · intro h
          have hd : d ∈ letterSet (fun _ : Fin t => c) := by rw [h]; simp
          obtain ⟨_, h⟩ := (mem_letterSet _ _).mp hd
          exact hcd h
        · intro h
          have hc : c ∈ letterSet (fun _ : Fin t => d) := by rw [h]; simp
          obtain ⟨_, h⟩ := (mem_letterSet _ _).mp hc
          exact hcd h.symm
      rintro (rfl | rfl)
      · exact ⟨fun _ => Or.inl rfl, (hmiss _ _ hxy).1⟩
      · exact ⟨fun _ => Or.inr rfl, (hmiss _ _ hxy).2⟩
  have hconst : (fun _ : Fin t => x) ≠ (fun _ => y) := fun h => hxy (congrFun h ⟨0, ht⟩)
  rw [hpos, hneg, Finset.card_pair hconst, Fintype.card_piFinset, Finset.card_pair hxy] at hsplit
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsplit
  omega

/-- Words whose letter set is an antipodal pair. -/
noncomputable def antipodalWords (n t : Nat) : Finset (Fin t → Fin n) :=
  Finset.univ.filter fun w => letterSet w ∈ oppositePairs n

/-- Step (b): `(n/2)(2ᵗ - 2)` words of length `t ≥ 1` have an antipodal pair as letter set. -/
theorem antipodalWords_card {n t : Nat} (ht : 1 ≤ t) :
    (antipodalWords n t).card = n / 2 * (2 ^ t - 2) := by
  unfold antipodalWords
  rw [Finset.card_eq_sum_card_fiberwise (f := letterSet) (t := oppositePairs n)
    (s := Finset.univ.filter fun w : Fin t → Fin n => letterSet w ∈ oppositePairs n)
    (fun w hw => (Finset.mem_filter.mp hw).2)]
  have hfiber (P : Finset (Fin n)) (hP : P ∈ oppositePairs n) :
      ((Finset.univ.filter fun w : Fin t → Fin n => letterSet w ∈ oppositePairs n).filter
        fun w => letterSet w = P).card = 2 ^ t - 2 := by
    rw [Finset.filter_filter]
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (card_of_mem_oppositePairs hP)
    rw [← card_words_letterSet_eq_pair hxy ht]
    congr 1
    apply Finset.filter_congr
    intro w _
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hP, h⟩
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, oppositePairs_card, smul_eq_mul]

/-! ## Counting all non-resolving words -/

/-- `F(t)`: words of length `t` whose letter set is not mixed resolving in `C_n`. -/
noncomputable def cycleWordCount (n t : Nat) : Nat :=
  nonAbsorbedWordCount (Fin n) (Graph.MixedResolving (cycleGraph n)) t

theorem cycleWordCount_zero {n : Nat} (hn : 3 ≤ n) : cycleWordCount n 0 = 1 := by
  apply nonAbsorbedWordCount_zero
  rw [mixed_nonResolving_iff_span hn]
  simp

/-- Steps (a) and (b) combined via Lemma 4.6. -/
theorem cycleWordCount_eq_add {n t : Nat} (hn : 3 ≤ n) (ht : 1 ≤ t) :
    cycleWordCount n t = (blockWords n (by omega) t).card +
      if Even n then (antipodalWords n t).card else 0 := by
  have hn0 : 0 < n := by omega
  let E := Finset.univ.filter fun w : Fin t → Fin n => Even n ∧ letterSet w ∈ oppositePairs n
  have hunion : (Finset.univ.filter fun w : Fin t → Fin n =>
      ¬ Graph.MixedResolving (cycleGraph n) (letterSet w)) = blockWords n hn0 t ∪ E := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, blockWords, E]
    rw [mixed_nonResolving_iff_span hn, span_le_iff_block,
      ← small_not_block_iff_antipodal hn0 (letterSet_nonempty ht w)]
    tauto
  have hdisj : Disjoint (blockWords n hn0 t) E := by
    rw [Finset.disjoint_left]
    intro w hw hwE
    simp only [blockWords, E, Finset.mem_filter, Finset.mem_univ, true_and] at hw hwE
    exact ((small_not_block_iff_antipodal hn0 (letterSet_nonempty ht w)).mpr hwE).2 hw
  unfold cycleWordCount nonAbsorbedWordCount
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  split_ifs with heven
  · unfold antipodalWords
    congr 1
    apply Finset.filter_congr
    intro w _
    simp [heven]
  · simp [E, heven]

/-- The word count: `F(t) = n (bᵗ - (b-1)ᵗ) + [n even] (n/2)(2ᵗ - 2)` for `t ≥ 1`. -/
theorem cycleWordCount_of_pos {n t : Nat} (hn : 3 ≤ n) (ht : 1 ≤ t) :
    cycleWordCount n t = n * (((n + 1) / 2) ^ t - ((n + 1) / 2 - 1) ^ t) +
      if Even n then n / 2 * (2 ^ t - 2) else 0 := by
  rw [cycleWordCount_eq_add hn ht, blockWords_card (by omega) ht, antipodalWords_card ht]

/-! ## (c) Summing the geometric series -/

/-- The unified closed form `1 + n² / ((n-b)(n-b+1)) + [n even] n / ((n-2)(n-1))`,
with `b = ⌈n/2⌉`. -/
noncomputable def cycleWordClosedForm (n : Nat) : Rat :=
  1 + (n : Rat) ^ 2 / (((n - (n + 1) / 2 : Nat) : Rat) * ((n - (n + 1) / 2 + 1 : Nat) : Rat)) +
    if Even n then (n : Rat) / (((n - 2 : Nat) : Rat) * ((n - 1 : Nat) : Rat)) else 0

/-- One shifted term of the series, rewritten as a combination of geometric terms. -/
theorem cycleWordCount_succ_div {n : Nat} (hn : 3 ≤ n) (t : Nat) :
    ((cycleWordCount n (t + 1) : Rat) : Real) / (n : Real) ^ (t + 1) =
      ((n + 1) / 2 : Nat) * (((n + 1) / 2 : Nat) / (n : Real)) ^ t -
        (((n + 1) / 2 : Nat) - 1) * ((((n + 1) / 2 : Nat) - 1) / (n : Real)) ^ t +
      (if Even n then (2 / (n : Real)) ^ t - (1 / (n : Real)) ^ t else 0) := by
  have hb1 : 1 ≤ (n + 1) / 2 := by omega
  have hpow : ((n + 1) / 2 - 1) ^ (t + 1) ≤ ((n + 1) / 2) ^ (t + 1) :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have htwo : 2 ≤ 2 ^ (t + 1) := Nat.le_self_pow (by omega) 2
  have hN : (n : Real) ≠ 0 := by positivity
  rw [cycleWordCount_of_pos hn (by omega)]
  generalize hb : (n + 1) / 2 = b at hb1 hpow ⊢
  split_ifs with heven
  · have hdvd : ((n / 2 : Nat) : Real) = (n : Real) / 2 := by
      rw [Nat.cast_div heven.two_dvd (by norm_num)]
      norm_num
    push_cast [Nat.cast_sub hpow, Nat.cast_sub htwo, Nat.cast_sub hb1, hdvd]
    rw [div_pow, div_pow, div_pow, div_pow]
    field_simp
    ring
  · push_cast [Nat.cast_sub hpow, Nat.cast_sub hb1]
    rw [div_pow, div_pow]
    field_simp
    ring

theorem geometric_value_block (N B : Real) (hN : N ≠ 0) (h1 : N - B ≠ 0)
    (h2 : N - B + 1 ≠ 0) :
    B * (1 - B / N)⁻¹ - (B - 1) * (1 - (B - 1) / N)⁻¹ = N ^ 2 / ((N - B) * (N - B + 1)) := by
  rw [one_sub_div hN, one_sub_div hN, inv_div, inv_div,
    show N - (B - 1) = N - B + 1 by ring]
  field_simp
  ring

theorem geometric_value_opposite (N : Real) (hN : N ≠ 0) (h2 : N - 2 ≠ 0) (h1 : N - 1 ≠ 0) :
    (1 - 2 / N)⁻¹ - (1 - 1 / N)⁻¹ = N / ((N - 2) * (N - 1)) := by
  rw [one_sub_div hN, one_sub_div hN, inv_div, inv_div]
  field_simp
  ring

/-- The unified closed form minus the empty-word term, as geometric-series values. -/
theorem cycleWordClosedForm_sub_one {n : Nat} (hn : 3 ≤ n) :
    (cycleWordClosedForm n : Real) - 1 =
      ((n + 1) / 2 : Nat) * (1 - ((n + 1) / 2 : Nat) / (n : Real))⁻¹ -
        (((n + 1) / 2 : Nat) - 1) * (1 - (((n + 1) / 2 : Nat) - 1) / (n : Real))⁻¹ +
      (if Even n then (1 - 2 / (n : Real))⁻¹ - (1 - 1 / (n : Real))⁻¹ else 0) := by
  have hbn : (n + 1) / 2 < n := by omega
  have hN : (0 : Real) < n := by positivity
  have hBN : (((n + 1) / 2 : Nat) : Real) < n := by exact_mod_cast hbn
  have hn3 : (3 : Real) ≤ n := by exact_mod_cast hn
  have hsub : (((n - (n + 1) / 2 : Nat) : Real)) = n - (((n + 1) / 2 : Nat) : Real) := by
    rw [Nat.cast_sub hbn.le]
  have hsub1 : (((n - (n + 1) / 2 + 1 : Nat) : Real)) =
      n - (((n + 1) / 2 : Nat) : Real) + 1 := by
    rw [Nat.cast_add, hsub, Nat.cast_one]
  rw [geometric_value_block _ _ hN.ne' (by linarith) (by linarith)]
  unfold cycleWordClosedForm
  split_ifs with heven
  · have h2 : (((n - 2 : Nat) : Real)) = n - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have h1 : (((n - 1 : Nat) : Real)) = n - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [geometric_value_opposite _ hN.ne' (by linarith) (by linarith)]
    push_cast [hsub, hsub1, h1, h2]
    ring
  · push_cast [hsub, hsub1]
    ring

/-- Step (c): the series `∑ₜ F(t) / nᵗ` sums to the unified closed form. -/
theorem hasSum_cycleWordCount_closedForm {n : Nat} (hn : 3 ≤ n) :
    HasSum (fun t => ((cycleWordCount n t : Rat) : Real) / (n : Real) ^ t)
      (cycleWordClosedForm n : Real) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, cycleWordCount_zero hn, pow_zero,
    Nat.cast_one, Rat.cast_one, div_one]
  simp_rw [cycleWordCount_succ_div hn]
  rw [cycleWordClosedForm_sub_one hn]
  have hb1 : 1 ≤ (n + 1) / 2 := by omega
  have hbn : (n + 1) / 2 < n := by omega
  have hN : (0 : Real) < n := by positivity
  have hBN : (((n + 1) / 2 : Nat) : Real) < n := by exact_mod_cast hbn
  have hB1 : (1 : Real) ≤ ((n + 1) / 2 : Nat) := by exact_mod_cast hb1
  have hn3 : (3 : Real) ≤ n := by exact_mod_cast hn
  have g1 := (hasSum_geometric_of_lt_one (r := (((n + 1) / 2 : Nat) : Real) / n)
    (by positivity) ((div_lt_one hN).mpr hBN)).mul_left (((n + 1) / 2 : Nat) : Real)
  have g2 := (hasSum_geometric_of_lt_one (r := ((((n + 1) / 2 : Nat) : Real) - 1) / n)
    (div_nonneg (by linarith) hN.le) ((div_lt_one hN).mpr (by linarith))).mul_left
      ((((n + 1) / 2 : Nat) : Real) - 1)
  split_ifs with heven
  · have g3 := hasSum_geometric_of_lt_one (r := 2 / (n : Real)) (by positivity)
      ((div_lt_one hN).mpr (by linarith))
    have g4 := hasSum_geometric_of_lt_one (r := 1 / (n : Real)) (by positivity)
      ((div_lt_one hN).mpr (by linarith))
    exact (g1.sub g2).add (g3.sub g4)
  · simpa only [add_zero] using g1.sub g2

/-! ## The mixed probabilistic metric dimension of `C_n` -/

theorem mixed_resolving_univ_cycleGraph {n : Nat} (hn : 3 ≤ n) :
    Graph.MixedResolving (cycleGraph n) Finset.univ := by
  have : NeZero n := ⟨by omega⟩
  exact Graph.full_mixed_resolving _ ⟨SimpleGraph.preconnected_cycleGraph⟩

/-- Tail-sum formula for `C_n`: `pdim_m(C_n) = ∑ₜ F(t) / nᵗ`. -/
theorem hasSum_cycleWordCount_pdim {n : Nat} (hn : 3 ≤ n) :
    HasSum (fun t => ((cycleWordCount n t : Rat) : Real) / (n : Real) ^ t)
      (Graph.mixedPDimClosedForm (cycleGraph n) : Real) := by
  have h := hasSum_nonAbsorbedWordCount (Graph.MixedResolving (cycleGraph n))
    (ResolverSystem.resolving_upwardClosed (Graph.mixedSystem _))
    (mixed_resolving_univ_cycleGraph hn)
  rw [Fintype.card_fin] at h
  exact h

/-- Theorem 4.7, unified form, by counting words: for `n ≥ 3` and `b = ⌈n/2⌉`,
`pdim_m(C_n) = 1 + n² / ((n-b)(n-b+1)) + [n even] n / ((n-2)(n-1))`. -/
theorem mixedPDimClosedForm_cycleGraph_wordCount {n : Nat} (hn : 3 ≤ n) :
    Graph.mixedPDimClosedForm (cycleGraph n) =
      1 + (n : Rat) ^ 2 /
          (((n - (n + 1) / 2 : Nat) : Rat) * ((n - (n + 1) / 2 + 1 : Nat) : Rat)) +
        if Even n then (n : Rat) / (((n - 2 : Nat) : Rat) * ((n - 1 : Nat) : Rat)) else 0 := by
  have h := (hasSum_cycleWordCount_pdim hn).unique (hasSum_cycleWordCount_closedForm hn)
  rw [Rat.cast_injective h]
  rfl

theorem mixedPDimClosedForm_cycleGraph_eq_wordClosedForm {n : Nat} (hn : 3 ≤ n) :
    Graph.mixedPDimClosedForm (cycleGraph n) = cycleWordClosedForm n :=
  mixedPDimClosedForm_cycleGraph_wordCount hn

/-! ## The paper's odd and even formulas -/

theorem cycleWordClosedForm_odd {k : Nat} (hk : 1 ≤ k) :
    cycleWordClosedForm (2 * k + 1) = 5 + (1 : Rat) / ((k : Rat) * ((k + 1 : Nat) : Rat)) := by
  have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
  have hb : 2 * k + 1 - (2 * k + 1 + 1) / 2 = k := by omega
  unfold cycleWordClosedForm
  simp only [hodd, ↓reduceIte, add_zero]
  rw [hb]
  have hk0 : (k : Rat) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk1 : (k : Rat) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem cycleWordClosedForm_even {k : Nat} (hk : 2 ≤ k) :
    cycleWordClosedForm (2 * k) =
      5 + (1 : Rat) / ((k - 1 : Nat) : Rat) -
        (1 : Rat) / ((2 * k - 1 : Nat) : Rat) - (4 : Rat) / ((k + 1 : Nat) : Rat) := by
  have heven : Even (2 * k) := even_two_mul k
  have hb : 2 * k - (2 * k + 1) / 2 = k := by omega
  unfold cycleWordClosedForm
  simp only [heven, ↓reduceIte]
  rw [hb]
  have hk1 : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have h2k1 : ((2 * k - 1 : Nat) : Rat) = 2 * (k : Rat) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have h2k2 : ((2 * k - 2 : Nat) : Rat) = 2 * (k : Rat) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hkR : (2 : Rat) ≤ k := by exact_mod_cast hk
  have hk0 : (k : Rat) ≠ 0 := by positivity
  have hka : (k : Rat) - 1 ≠ 0 := by linarith
  have hkb : 2 * (k : Rat) - 1 ≠ 0 := by linarith
  have hkc : 2 * (k : Rat) - 2 ≠ 0 := by linarith
  have hkd : (k : Rat) + 1 ≠ 0 := by positivity
  rw [hk1, h2k1, h2k2]
  push_cast
  field_simp
  ring

/-- Theorem 4.7 for odd cycles, by counting words. -/
theorem mixedPDimClosedForm_odd_cycle_wordCount {k : Nat} (hk : 1 ≤ k) :
    Graph.mixedPDimClosedForm (cycleGraph (2 * k + 1)) =
      5 + (1 : Rat) / ((k : Rat) * ((k + 1 : Nat) : Rat)) := by
  rw [mixedPDimClosedForm_cycleGraph_eq_wordClosedForm (by omega), cycleWordClosedForm_odd hk]

/-- Theorem 4.7 for even cycles, by counting words. -/
theorem mixedPDimClosedForm_even_cycle_wordCount {k : Nat} (hk : 2 ≤ k) :
    Graph.mixedPDimClosedForm (cycleGraph (2 * k)) =
      5 + (1 : Rat) / ((k - 1 : Nat) : Rat) -
        (1 : Rat) / ((2 * k - 1 : Nat) : Rat) - (4 : Rat) / ((k + 1 : Nat) : Rat) := by
  rw [mixedPDimClosedForm_cycleGraph_eq_wordClosedForm (by omega), cycleWordClosedForm_even hk]

/-- The word-count proof, stated for the expected first mixed-resolution time of
i.i.d. uniform vertex sampling on `C_n`. -/
theorem expected_cycleGraph_mixed_wordCount {n : Nat}
    [Nonempty (Fin n)] [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (hn : 3 ≤ n) :
    (∫ ω, (unboundedHittingTime (Graph.MixedResolving (cycleGraph n)) ∅ ω).toReal
        ∂iidDrawMeasure (Fin n)) = (cycleWordClosedForm n : Real) := by
  rw [integral_hittingTime_eq_pdimClosedForm (Graph.MixedResolving (cycleGraph n))
    (ResolverSystem.resolving_upwardClosed (Graph.mixedSystem _))
    (mixed_resolving_univ_cycleGraph hn)]
  change (Graph.mixedPDimClosedForm (cycleGraph n) : Real) = _
  rw [mixedPDimClosedForm_cycleGraph_eq_wordClosedForm hn]

/-- The tail-probability form: summing, over `t`, the probability that the marked set
after `t` i.i.d. uniform draws is not mixed resolving gives the unified closed form. -/
theorem hasSum_prob_cycleGraph_not_mixedResolving {n : Nat}
    [Nonempty (Fin n)] [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (hn : 3 ≤ n) :
    HasSum (fun t => (iidDrawMeasure (Fin n)
        {ω | ¬ Graph.MixedResolving (cycleGraph n) (markingState t ∅ ω)}).toReal)
      (cycleWordClosedForm n : Real) := by
  have h := hasSum_prob_not_absorbed (Graph.MixedResolving (cycleGraph n))
    (ResolverSystem.resolving_upwardClosed (Graph.mixedSystem _))
    (mixed_resolving_univ_cycleGraph hn)
  change HasSum _ (Graph.mixedPDimClosedForm (cycleGraph n) : Real) at h
  rwa [mixedPDimClosedForm_cycleGraph_eq_wordClosedForm hn] at h

/-! ## Consistency with the earlier proofs -/

/-- The word-count value agrees with the span-state Markov proof for odd cycles. -/
theorem cycleWordClosedForm_odd_eq_markov {k : Nat} (hk : 1 ≤ k) :
    cycleWordClosedForm (2 * k + 1) = oddMarkovValue k ∅ := by
  rw [← mixedPDimClosedForm_cycleGraph_eq_wordClosedForm (by omega),
    mixedPDimClosedForm_cycleGraph_eq_coord (by omega),
    ← recurrenceValue_empty_eq_pdimClosedForm _ (ResolverSystem.resolving_upwardClosed _)
      ((mixed_resolving_cycleGraph_iff (by omega) _).mp (mixed_resolving_univ_cycleGraph
        (by omega))),
    odd_recurrenceValue_eq_markovPotential hk]

/-- The word-count value agrees with the span-state Markov proof for even cycles. -/
theorem cycleWordClosedForm_even_eq_markov {k : Nat} (hk : 2 ≤ k) :
    cycleWordClosedForm (2 * k) = evenMarkovValue k hk ∅ := by
  rw [← mixedPDimClosedForm_cycleGraph_eq_wordClosedForm (by omega),
    mixedPDimClosedForm_cycleGraph_eq_coord (by omega),
    ← recurrenceValue_empty_eq_pdimClosedForm _ (ResolverSystem.resolving_upwardClosed _)
      ((mixed_resolving_cycleGraph_iff (by omega) _).mp (mixed_resolving_univ_cycleGraph
        (by omega))),
    even_recurrenceValue_eq_markovPotential hk]

/-- Sanity check, odd cycles: the right-hand sides proved by the Markov proof and by the
profile-counting proof both equal the unified word-count closed form. -/
theorem earlier_odd_formulas_eq_cycleWordClosedForm {k : Nat} (hk : 1 ≤ k) :
    (5 + (1 : Rat) / ((k : Rat) * ((k + 1 : Nat) : Rat)) = cycleWordClosedForm (2 * k + 1)) ∧
      (5 + (1 : Rat) / (((k : Nat) : Rat) * (((k + 1 : Nat) : Rat))) =
        cycleWordClosedForm (2 * k + 1)) :=
  ⟨(mixedPDimClosedForm_odd_cycle_markov hk).symm.trans
      (mixedPDimClosedForm_cycleGraph_eq_wordClosedForm (by omega)),
    (mixedPDimClosedForm_odd_cycle hk).symm.trans
      (mixedPDimClosedForm_cycleGraph_eq_wordClosedForm (by omega))⟩

/-- Sanity check, even cycles: the right-hand sides proved by the Markov proof and by the
profile-counting proof both equal the unified word-count closed form. -/
theorem earlier_even_formulas_eq_cycleWordClosedForm {k : Nat} (hk : 2 ≤ k) :
    (5 + (1 : Rat) / ((k - 1 : Nat) : Rat) - (1 : Rat) / ((2 * k - 1 : Nat) : Rat) -
        (4 : Rat) / ((k + 1 : Nat) : Rat) = cycleWordClosedForm (2 * k)) ∧
      (5 + (1 : Rat) / (((k - 1 : Nat) : Rat)) - (1 : Rat) / (((2 * k - 1 : Nat) : Rat)) -
        (4 : Rat) / (((k + 1 : Nat) : Rat)) = cycleWordClosedForm (2 * k)) :=
  ⟨(mixedPDimClosedForm_even_cycle_markov hk).symm.trans
      (mixedPDimClosedForm_cycleGraph_eq_wordClosedForm (by omega)),
    (mixedPDimClosedForm_even_cycle hk).symm.trans
      (mixedPDimClosedForm_cycleGraph_eq_wordClosedForm (by omega))⟩

/-! ## Small cycles -/

theorem cycleWordClosedForm_small :
    cycleWordClosedForm 3 = 11 / 2 ∧ cycleWordClosedForm 4 = 13 / 3 ∧
      cycleWordClosedForm 5 = 31 / 6 ∧ cycleWordClosedForm 6 = 43 / 10 ∧
      cycleWordClosedForm 7 = 61 / 12 ∧ cycleWordClosedForm 8 = 461 / 105 ∧
      cycleWordClosedForm 9 = 101 / 20 ∧ cycleWordClosedForm 10 = 161 / 36 ∧
      cycleWordClosedForm 11 = 151 / 30 := by
  simp only [cycleWordClosedForm, Nat.even_iff]
  norm_num

end ProbMetricDimProof.Cycle
