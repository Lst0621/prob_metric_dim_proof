import ProbMetricDimProof.PDim.GeneralClosedFormula
import ProbMetricDimProof.Cycle.ShapeCounts
import ProbMetricDimProof.Cycle.ShapeChain

/-!
# Mixed probabilistic metric dimension of cycles

This file evaluates the recurrence closed-form value `pdimClosedForm` for the
mixed resolving family of a cycle by profile counting and telescoping. The
local cycle geometry and cyclic-block counting lemmas are proved in the
imported cycle files. An independent formalization of the paper's span-state
Markov proof is provided in `Cycle.MarkovProof` and `Cycle.MarkovLumping`.

Despite the historical name, `mixedPDim` below is the closed-form recurrence
value attached to the mixed resolving family.  It is not itself a formal
probability-space expectation; the probability-layer theorems identify it
with the expected hitting time of a concrete random sampling process.
-/

namespace ProbMetricDimProof
namespace Cycle

open scoped BigOperators

def MixedResolvingFamily (n : Nat) (hn : 0 < n) (S : Finset (Fin n)) : Prop :=
  (mixedSystem n hn).Resolving S

/-- Closed-form recurrence value for the mixed resolving family on `C_n`.

This is the `pdimClosedForm` value supplied by the Boolean-lattice recurrence
theorem, not a direct definition of an expectation in a probability space. -/
noncomputable def mixedPDim (n : Nat) (hn : 0 < n) : Rat :=
  by
    classical
    exact pdimClosedForm (Fin n) (MixedResolvingFamily n hn)

/-- The odd reduced shape family: a set is absorbing exactly when it is not
contained in any block of `k + 1` consecutive vertices. -/
def OddShapeResolvingFamily (k : Nat) (S : Finset (Fin (2 * k + 1))) : Prop :=
  ¬ InSomeBlock (odd_len_pos k) (k + 1) S

/-- The even reduced shape family: the small-cardinality exception and the
`k`-block obstruction are the only non-absorbing shapes. -/
def EvenShapeResolvingFamily
    (k : Nat) (hk : 2 ≤ k) (S : Finset (Fin (2 * k))) : Prop :=
  ¬ (S.card ≤ 2 ∨ InSomeBlock (even_len_pos hk) k S)

noncomputable def oddShapePDimClosedForm (k : Nat) : Rat := by
  classical
  exact pdimClosedForm (Fin (2 * k + 1)) (OddShapeResolvingFamily k)

noncomputable def evenShapePDimClosedForm (k : Nat) (hk : 2 ≤ k) : Rat := by
  classical
  exact pdimClosedForm (Fin (2 * k)) (EvenShapeResolvingFamily k hk)

noncomputable def oddShapeNonResolvingCount (k j : Nat) : Nat := by
  classical
  exact nonResolvingCount (Fin (2 * k + 1)) (OddShapeResolvingFamily k) j

noncomputable def evenShapeNonResolvingCount (k : Nat) (hk : 2 ≤ k) (j : Nat) : Nat := by
  classical
  exact nonResolvingCount (Fin (2 * k)) (EvenShapeResolvingFamily k hk) j

theorem pdimClosedForm_congr
    {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Finset V -> Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ S, A S ↔ B S) :
    pdimClosedForm V A = pdimClosedForm V B := by
  unfold pdimClosedForm nonResolvingCount nonResolvingSubsets
  apply Finset.sum_congr rfl
  intro j _hj
  have hsets :
      ((Finset.univ : Finset V).powersetCard j).filter (fun S => ¬ A S) =
        ((Finset.univ : Finset V).powersetCard j).filter (fun S => ¬ B S) := by
    ext S
    simp [h S]
  rw [hsets]

theorem coupon_choose_reduce {n j : Nat} (hn : 0 < n) (hj : j < n) :
    couponWeight n j / (((Nat.choose n j : Nat) : Rat)) =
      (1 : Rat) / (((Nat.choose (n - 1) j : Nat) : Rat)) := by
  unfold couponWeight
  have hdenNat : n - j ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hj)
  have hden : (((n - j : Nat) : Rat)) ≠ 0 := by exact_mod_cast hdenNat
  have hcnNat : Nat.choose n j ≠ 0 := Nat.choose_ne_zero (Nat.le_of_lt hj)
  have hcn : (((Nat.choose n j : Nat) : Rat)) ≠ 0 := by exact_mod_cast hcnNat
  have hcn1Nat : Nat.choose (n - 1) j ≠ 0 :=
    Nat.choose_ne_zero (by omega : j ≤ n - 1)
  have hcn1 : (((Nat.choose (n - 1) j : Nat) : Rat)) ≠ 0 := by exact_mod_cast hcn1Nat
  have hidentNat : Nat.choose (n - 1) j * n = Nat.choose n j * (n - j) := by
    simpa [Nat.succ_eq_add_one, Nat.sub_add_cancel hn] using
      Nat.choose_mul_succ_eq (n - 1) j
  have hident : ((Nat.choose (n - 1) j : Nat) : Rat) * (n : Rat) =
      ((Nat.choose n j : Nat) : Rat) * ((n - j : Nat) : Rat) := by
    exact_mod_cast hidentNat
  field_simp [hden, hcn, hcn1]
  calc
    (n : Rat) * ((Nat.choose (n - 1) j : Nat) : Rat)
        = ((Nat.choose (n - 1) j : Nat) : Rat) * (n : Rat) := by ring
    _ = ((Nat.choose n j : Nat) : Rat) * ((n - j : Nat) : Rat) := by rw [hident]
    _ = ((n - j : Nat) : Rat) * ((Nat.choose n j : Nat) : Rat) := by ring

theorem nonResolvingCount_eq_choose_of_forall_not
    {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset V -> Prop} [DecidablePred A] {j : Nat}
    (h : ∀ S : Finset V, S.card = j -> ¬ A S) :
    nonResolvingCount V A j = Nat.choose (Fintype.card V) j := by
  classical
  unfold nonResolvingCount nonResolvingSubsets
  have hfilter :
      ((Finset.univ : Finset V).powersetCard j).filter (fun S => ¬ A S) =
        (Finset.univ : Finset V).powersetCard j := by
    apply Finset.filter_true_of_mem
    intro S hS
    exact h S (Finset.mem_powersetCard.mp hS).2
  rw [hfilter]
  simp

theorem nonResolvingCount_eq_zero_of_forall
    {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset V -> Prop} [DecidablePred A] {j : Nat}
    (h : ∀ S : Finset V, S.card = j -> A S) :
    nonResolvingCount V A j = 0 := by
  classical
  unfold nonResolvingCount nonResolvingSubsets
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  rcases Finset.mem_filter.mp hS with ⟨hSpow, hnotA⟩
  exact hnotA (h S (Finset.mem_powersetCard.mp hSpow).2)

theorem card_block_le (n : Nat) (hn : 0 < n) (a : Fin n) (r : Nat) :
    (block n hn a r).card ≤ r := by
  unfold block
  change
    ((Finset.range r).image
      (fun t => (⟨(a.val + t) % n, Nat.mod_lt (a.val + t) hn⟩ : Fin n))).card ≤ r
  calc
    ((Finset.range r).image
        (fun t => (⟨(a.val + t) % n, Nat.mod_lt (a.val + t) hn⟩ : Fin n))).card
        ≤ (Finset.range r).card := by exact Finset.card_image_le
    _ = r := by simp

def goodStartSets (n : Nat) (hn : 0 < n) (r j : Nat) (a : Fin n) :
    Finset (Finset (Fin n)) :=
  ((block n hn a r).powersetCard j).filter fun S => a ∈ S

noncomputable def blockContainedSubsets (n : Nat) (hn : 0 < n) (r j : Nat) :
    Finset (Finset (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Fin n)).powersetCard j).filter fun S =>
    InSomeBlock hn r S

theorem goodStartSets_card {n r j : Nat} (hn : 0 < n) (hr : r ≤ n)
    (hrpos : 0 < r) (hj : 1 ≤ j) (a : Fin n) :
    (goodStartSets n hn r j a).card = Nat.choose (r - 1) (j - 1) := by
  unfold goodStartSets
  have hst : ({a} : Finset (Fin n)) ⊆ block n hn a r := by
    intro x hx
    have hx' : x = a := by simpa using hx
    subst x
    exact mem_block_self hn a hrpos
  have hsn : ({a} : Finset (Fin n)).card ≤ j := by simp [hj]
  have hcard := Finset.card_filter_powersetCard_subset ({a} : Finset (Fin n))
    (block n hn a r) j hst hsn
  have hfilter :
      ({x ∈ Finset.powersetCard j (block n hn a r) | ({a} : Finset (Fin n)) ⊆ x}) =
        (Finset.powersetCard j (block n hn a r)).filter (fun S => a ∈ S) := by
    ext S
    simp
  rw [hfilter] at hcard
  rw [hcard]
  rw [card_block_eq hn hr a]
  simp

theorem cwDist_add_rev_eq_of_ne {n : Nat} (_hn : 0 < n) {x y : Fin n}
    (hxy : x ≠ y) :
    cwDist x y + cwDist y x = n := by
  rcases x with ⟨xv, hxv⟩
  rcases y with ⟨yv, hyv⟩
  by_cases hle : xv ≤ yv
  · have hlt : xv < yv := by
      by_contra hnot
      have heq : xv = yv := by omega
      apply hxy
      ext
      exact heq
    rw [cwDist_mk_of_le (n := n) (i := xv) (j := yv) hle hyv]
    rw [cwDist_mk_rev_of_lt (n := n) (i := xv) (j := yv) hlt hyv]
    omega
  · have hlt : yv < xv := by omega
    have hle' : yv ≤ xv := le_of_lt hlt
    rw [cwDist_mk_rev_of_lt (n := n) (i := yv) (j := xv) hlt hxv]
    rw [cwDist_mk_of_le (n := n) (i := yv) (j := xv) hle' hxv]
    omega

theorem goodStart_unique {n r : Nat} (hn : 0 < n) (hr : r ≤ n)
    (hgap : 2 * r ≤ n + 1) {S : Finset (Fin n)} {a b : Fin n}
    (haS : a ∈ S) (hbS : b ∈ S)
    (ha : S ⊆ block n hn a r) (hb : S ⊆ block n hn b r) :
    a = b := by
  by_contra hne
  have hab : cwDist a b < r := cwDist_lt_of_mem_block hn hr (ha hbS)
  have hba : cwDist b a < r := cwDist_lt_of_mem_block hn hr (hb haS)
  have hsum := cwDist_add_rev_eq_of_ne hn hne
  omega

theorem mod_shift_sub_eq {n b u t : Nat} (hn : 0 < n) (hu : u ≤ t) :
    (((b + u) % n + (t - u)) % n) = (b + t) % n := by
  apply Nat.mod_eq_of_modEq
  · have hbase : (b + u) % n ≡ b + u [MOD n] := Nat.mod_modEq (b + u) n
    have h := Nat.ModEq.add_right (t - u) hbase
    have hrew : b + u + (t - u) = b + t := by omega
    have h' : (b + u) % n + (t - u) ≡ b + t [MOD n] := by
      simpa [hrew, Nat.add_assoc] using h
    have htarget : b + t ≡ (b + t) % n [MOD n] := (Nat.mod_modEq (b + t) n).symm
    exact h'.trans htarget
  · exact Nat.mod_lt _ hn

theorem exists_goodStart_of_inSomeBlock {n r j : Nat} (hn : 0 < n) (_hr : r ≤ n)
    {S : Finset (Fin n)} (hcard : S.card = j) (hj : 1 ≤ j)
    (hblock : InSomeBlock hn r S) :
    ∃ a : Fin n, S ∈ goodStartSets n hn r j a := by
  rcases hblock with ⟨b, hsub⟩
  have hSnon : S.Nonempty := by
    exact Finset.card_pos.mp (by omega)
  let point : Nat -> Fin n := fun t => ⟨(b.val + t) % n, Nat.mod_lt _ hn⟩
  let pre : Finset Nat := (Finset.range r).filter fun t => point t ∈ S
  have hpreNon : pre.Nonempty := by
    rcases hSnon with ⟨s, hs⟩
    have hsblock := hsub hs
    simp [block] at hsblock
    rcases hsblock with ⟨t, ht, hts⟩
    refine ⟨t, ?_⟩
    simp [pre, point, ht]
    simpa [hts]
  let u := pre.min' hpreNon
  have huPre : u ∈ pre := Finset.min'_mem pre hpreNon
  have huS : point u ∈ S := by
    exact (Finset.mem_filter.mp huPre).2
  let a : Fin n := point u
  refine ⟨a, ?_⟩
  unfold goodStartSets
  rw [Finset.mem_filter]
  constructor
  · rw [Finset.mem_powersetCard]
    constructor
    · intro x hx
      have hxblock := hsub hx
      simp [block] at hxblock
      rcases hxblock with ⟨t, ht, htx⟩
      have htpre : t ∈ pre := by
        simp [pre, point, ht]
        simpa [htx] using hx
      have hut : u ≤ t := Finset.min'_le pre t htpre
      simp [block]
      refine ⟨t - u, by omega, ?_⟩
      ext
      change ((b.val + u) % n + (t - u)) % n = x.val
      have htarget := mod_shift_sub_eq (n := n) (b := b.val) (u := u) (t := t) hn hut
      have hxval : (b.val + t) % n = x.val := by
        simpa [point] using congrArg Fin.val htx
      rw [htarget, hxval]
    · exact hcard
  · exact huS

theorem blockContainedSubsets_card {n r j : Nat} (hn : 0 < n) (hr : r ≤ n)
    (hrpos : 0 < r) (hgap : 2 * r ≤ n + 1) (hj : 1 ≤ j) :
    (blockContainedSubsets n hn r j).card = n * Nat.choose (r - 1) (j - 1) := by
  classical
  let P : Finset (Sigma fun _a : Fin n => Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).sigma fun a => goodStartSets n hn r j a
  let f : (Sigma fun _a : Fin n => Finset (Fin n)) -> Finset (Fin n) := fun x => x.2
  have hAeq : blockContainedSubsets n hn r j = P.image f := by
    ext S
    constructor
    · intro hS
      unfold blockContainedSubsets at hS
      rw [Finset.mem_filter] at hS
      have hcard : S.card = j := (Finset.mem_powersetCard.mp hS.1).2
      rcases exists_goodStart_of_inSomeBlock hn hr hcard hj hS.2 with ⟨a, ha⟩
      rw [Finset.mem_image]
      refine ⟨⟨a, S⟩, ?_, rfl⟩
      simp [P, ha]
    · intro hS
      rw [Finset.mem_image] at hS
      rcases hS with ⟨x, hxP, rfl⟩
      rcases x with ⟨a, S⟩
      have hxgood : S ∈ goodStartSets n hn r j a := by
        simpa [P] using hxP
      unfold goodStartSets at hxgood
      rw [Finset.mem_filter] at hxgood
      have hp := Finset.mem_powersetCard.mp hxgood.1
      unfold blockContainedSubsets
      rw [Finset.mem_filter]
      constructor
      · rw [Finset.mem_powersetCard]
        exact ⟨by intro x hx; simp, hp.2⟩
      · exact ⟨a, hp.1⟩
  have hinj : Set.InjOn f ↑P := by
    intro x hx y hy hxy
    rcases x with ⟨a, S⟩
    rcases y with ⟨b, T⟩
    dsimp [f] at hxy
    subst T
    have haGood : S ∈ goodStartSets n hn r j a := by simpa [P] using hx
    have hbGood : S ∈ goodStartSets n hn r j b := by simpa [P] using hy
    unfold goodStartSets at haGood hbGood
    rw [Finset.mem_filter] at haGood hbGood
    have haMem : a ∈ S := haGood.2
    have hbMem : b ∈ S := hbGood.2
    have haSub : S ⊆ block n hn a r := (Finset.mem_powersetCard.mp haGood.1).1
    have hbSub : S ⊆ block n hn b r := (Finset.mem_powersetCard.mp hbGood.1).1
    have hab : a = b := goodStart_unique hn hr hgap haMem hbMem haSub hbSub
    subst b
    rfl
  rw [hAeq]
  rw [Finset.card_image_of_injOn hinj]
  dsimp [P]
  rw [Finset.card_sigma]
  simp [goodStartSets_card hn hr hrpos hj]

theorem not_inSomeBlock_of_card_gt
    {n r : Nat} (hn : 0 < n) {S : Finset (Fin n)} (hcard : r < S.card) :
    ¬ InSomeBlock hn r S := by
  intro hblock
  rcases hblock with ⟨a, hsub⟩
  have hle : S.card ≤ r :=
    (Finset.card_le_card hsub).trans (card_block_le n hn a r)
  exact (Nat.not_lt_of_ge hle) hcard

theorem oddShape_nonResolvingCount_zero (k : Nat) :
    oddShapeNonResolvingCount k 0 = 1 := by
  unfold oddShapeNonResolvingCount
  classical
  rw [nonResolvingCount_eq_choose_of_forall_not]
  · simp
  · intro S hcard hshape
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst S
    exact hshape ⟨⟨0, odd_len_pos k⟩, by simp⟩

theorem oddShape_nonResolvingCount_eq_zero_of_gt
    {k j : Nat} (hj : k + 1 < j) :
    oddShapeNonResolvingCount k j = 0 := by
  unfold oddShapeNonResolvingCount
  classical
  apply nonResolvingCount_eq_zero_of_forall
  intro S hcard hblock
  exact not_inSomeBlock_of_card_gt (odd_len_pos k) (by omega) hblock

theorem oddShape_nonResolvingCount_eq_mul_choose
    {k j : Nat} (hj : 1 ≤ j) :
    oddShapeNonResolvingCount k j = (2 * k + 1) * Nat.choose k (j - 1) := by
  unfold oddShapeNonResolvingCount nonResolvingCount nonResolvingSubsets OddShapeResolvingFamily
  classical
  let A : Finset (Finset (Fin (2 * k + 1))) :=
    ((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard j).filter
      (fun S => ¬ ¬ InSomeBlock (odd_len_pos k) (k + 1) S)
  have hsets : A = blockContainedSubsets (2 * k + 1) (odd_len_pos k) (k + 1) j := by
    unfold A blockContainedSubsets
    ext S
    simp
  have hcardA : A.card = (2 * k + 1) * Nat.choose k (j - 1) := by
    rw [hsets]
    simpa using blockContainedSubsets_card (n := 2 * k + 1) (r := k + 1) (j := j)
      (odd_len_pos k) (by omega) (by omega) (by omega) hj
  simpa [A] using hcardA

theorem evenShape_nonResolvingCount_eq_choose_of_le_two
    {k j : Nat} (hk : 2 ≤ k) (hj : j ≤ 2) :
    evenShapeNonResolvingCount k hk j = Nat.choose (2 * k) j := by
  unfold evenShapeNonResolvingCount
  classical
  rw [nonResolvingCount_eq_choose_of_forall_not]
  · simp
  · intro S hcard hshape
    exact hshape (Or.inl (by omega))

theorem evenShape_nonResolvingCount_zero
    {k : Nat} (hk : 2 ≤ k) :
    evenShapeNonResolvingCount k hk 0 = 1 := by
  simpa using evenShape_nonResolvingCount_eq_choose_of_le_two (k := k) (j := 0) hk (by decide)

theorem evenShape_nonResolvingCount_one
    {k : Nat} (hk : 2 ≤ k) :
    evenShapeNonResolvingCount k hk 1 = 2 * k := by
  simpa using evenShape_nonResolvingCount_eq_choose_of_le_two (k := k) (j := 1) hk (by decide)

theorem evenShape_nonResolvingCount_two
    {k : Nat} (hk : 2 ≤ k) :
    evenShapeNonResolvingCount k hk 2 = Nat.choose (2 * k) 2 := by
  simpa using evenShape_nonResolvingCount_eq_choose_of_le_two (k := k) (j := 2) hk (by decide)

theorem evenShape_nonResolvingCount_eq_zero_of_gt
    {k j : Nat} (hk : 2 ≤ k) (hj : k < j) :
    evenShapeNonResolvingCount k hk j = 0 := by
  unfold evenShapeNonResolvingCount
  classical
  apply nonResolvingCount_eq_zero_of_forall
  intro S hcard hbad
  rcases hbad with hsmall | hblock
  · omega
  · exact not_inSomeBlock_of_card_gt (even_len_pos hk) (by omega) hblock

theorem evenShape_nonResolvingCount_eq_mul_choose_of_three_le
    {k j : Nat} (hk : 2 ≤ k) (hj : 3 ≤ j) :
    evenShapeNonResolvingCount k hk j = (2 * k) * Nat.choose (k - 1) (j - 1) := by
  unfold evenShapeNonResolvingCount nonResolvingCount nonResolvingSubsets EvenShapeResolvingFamily
  classical
  let A : Finset (Finset (Fin (2 * k))) :=
    ((Finset.univ : Finset (Fin (2 * k))).powersetCard j).filter
      (fun S => ¬ ¬ (S.card ≤ 2 ∨ InSomeBlock (even_len_pos hk) k S))
  let B : Finset (Finset (Fin (2 * k))) :=
    blockContainedSubsets (2 * k) (even_len_pos hk) k j
  have hsets : A = B := by
    unfold A B blockContainedSubsets
    ext S
    constructor
    · intro hS
      rw [Finset.mem_filter] at hS
      rw [Finset.mem_filter]
      constructor
      · exact hS.1
      · have hcard : S.card = j := (Finset.mem_powersetCard.mp hS.1).2
        have hbad : S.card ≤ 2 ∨ InSomeBlock (even_len_pos hk) k S := not_not.mp hS.2
        rcases hbad with hs | hb
        · omega
        · exact hb
    · intro hS
      rw [Finset.mem_filter] at hS
      rw [Finset.mem_filter]
      exact ⟨hS.1, not_not.mpr (Or.inr hS.2)⟩
  have hcardA : A.card = (2 * k) * Nat.choose (k - 1) (j - 1) := by
    rw [hsets]
    simpa [B] using blockContainedSubsets_card (n := 2 * k) (r := k) (j := j)
      (even_len_pos hk) (by omega) (by omega) (by omega) (by omega)
  simpa [A] using hcardA

noncomputable def oddBaseTerm (k i : Nat) : Rat :=
  (((Nat.choose k i : Nat) : Rat)) /
    (((Nat.choose (2 * k) (i + 1) : Nat) : Rat))

noncomputable def oddTel (k i : Nat) : Rat :=
  (-1) * (((i * k + 2 * k + 1 : Nat) : Rat) /
      (((k * (k + 1) : Nat) : Rat))) *
    (((Nat.choose k i : Nat) : Rat) /
      (((Nat.choose (2 * k) i : Nat) : Rat)))

theorem oddBaseTerm_tel {k i : Nat} (hk : 1 ≤ k) (hi : i < k) :
    oddBaseTerm k i = oddTel k (i + 1) - oddTel k i := by
  unfold oddBaseTerm oddTel
  have hki : i ≤ k := Nat.le_of_lt hi
  have hki1 : i + 1 ≤ k := Nat.succ_le_of_lt hi
  have hi1_2k : i + 1 ≤ 2 * k := by omega
  have hc_k_i : ((Nat.choose k i : Nat) : Rat) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hki
  have hc_k_i1 : ((Nat.choose k (i + 1) : Nat) : Rat) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hki1
  have hc_2k_i : ((Nat.choose (2 * k) i : Nat) : Rat) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (by omega : i ≤ 2 * k)
  have hc_2k_i1 : ((Nat.choose (2 * k) (i + 1) : Nat) : Rat) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hi1_2k
  have hkRat : (((k * (k + 1) : Nat) : Rat)) ≠ 0 := by
    have hnat : k * (k + 1) ≠ 0 :=
      Nat.mul_ne_zero (Nat.ne_of_gt (by omega : 0 < k))
        (Nat.ne_of_gt (by omega : 0 < k + 1))
    exact_mod_cast hnat
  have hi1Rat : (((i + 1 : Nat) : Rat)) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero i
  have hchooseK_nat :
      Nat.choose k (i + 1) * (i + 1) = Nat.choose k i * (k - i) := by
    exact Nat.choose_succ_right_eq k i
  have hchooseK : ((Nat.choose k (i + 1) : Nat) : Rat) * ((i + 1 : Nat) : Rat) =
      ((Nat.choose k i : Nat) : Rat) * ((k - i : Nat) : Rat) := by
    exact_mod_cast hchooseK_nat
  have hchoose2_nat :
      Nat.choose (2 * k) (i + 1) * (i + 1) =
        Nat.choose (2 * k) i * (2 * k - i) := by
    exact Nat.choose_succ_right_eq (2 * k) i
  have hchoose2 :
      ((Nat.choose (2 * k) (i + 1) : Nat) : Rat) * ((i + 1 : Nat) : Rat) =
        ((Nat.choose (2 * k) i : Nat) : Rat) * ((2 * k - i : Nat) : Rat) := by
    exact_mod_cast hchoose2_nat
  field_simp [hc_k_i, hc_k_i1, hc_2k_i, hc_2k_i1, hkRat] at hchooseK hchoose2 ⊢
  apply (mul_right_inj' hi1Rat).mp
  ring_nf at hchooseK hchoose2 ⊢
  rw [hchooseK]
  have hmul2 :
      ((1 + i : Nat) : Rat) * ((Nat.choose k i : Nat) : Rat) *
          ((Nat.choose (k * 2) (1 + i) : Nat) : Rat) =
        ((Nat.choose k i : Nat) : Rat) *
          (((Nat.choose (k * 2) i : Nat) : Rat) * ((k * 2 - i : Nat) : Rat)) := by
    calc
      ((1 + i : Nat) : Rat) * ((Nat.choose k i : Nat) : Rat) *
          ((Nat.choose (k * 2) (1 + i) : Nat) : Rat)
          = ((Nat.choose k i : Nat) : Rat) *
              (((1 + i : Nat) : Rat) *
                ((Nat.choose (k * 2) (1 + i) : Nat) : Rat)) := by ring
      _ = ((Nat.choose k i : Nat) : Rat) *
          (((Nat.choose (k * 2) i : Nat) : Rat) * ((k * 2 - i : Nat) : Rat)) := by
            rw [hchoose2]
  rw [hmul2]
  rw [Nat.cast_sub hki, Nat.cast_sub (by omega : i ≤ k * 2)]
  norm_num [Nat.cast_add, Nat.cast_mul]
  ring

theorem oddBaseTerm_last {k : Nat} (hk : 1 ≤ k) :
    oddBaseTerm k k = 0 - oddTel k k := by
  unfold oddBaseTerm oddTel
  have hc_k_k : ((Nat.choose k k : Nat) : Rat) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (le_rfl : k ≤ k)
  have hc_2k_k : ((Nat.choose (2 * k) k : Nat) : Rat) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (by omega : k ≤ 2 * k)
  have hc_2k_k1 : ((Nat.choose (2 * k) (k + 1) : Nat) : Rat) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (by omega : k + 1 ≤ 2 * k)
  have hkRat : (((k * (k + 1) : Nat) : Rat)) ≠ 0 := by
    have hnat : k * (k + 1) ≠ 0 :=
      Nat.mul_ne_zero (Nat.ne_of_gt (by omega : 0 < k))
        (Nat.ne_of_gt (by omega : 0 < k + 1))
    exact_mod_cast hnat
  have hchoose2_nat :
      Nat.choose (2 * k) (k + 1) * (k + 1) =
        Nat.choose (2 * k) k * (2 * k - k) := by
    exact Nat.choose_succ_right_eq (2 * k) k
  have hchoose2 :
      ((Nat.choose (2 * k) (k + 1) : Nat) : Rat) * ((k + 1 : Nat) : Rat) =
        ((Nat.choose (2 * k) k : Nat) : Rat) * ((2 * k - k : Nat) : Rat) := by
    exact_mod_cast hchoose2_nat
  have hk1Rat : (((k + 1 : Nat) : Rat)) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero k
  field_simp [hc_k_k, hc_2k_k, hc_2k_k1, hkRat] at hchoose2 ⊢
  apply (mul_right_inj' hk1Rat).mp
  ring_nf at hchoose2 ⊢
  rw [hchoose2]
  rw [Nat.cast_sub (by omega : k ≤ k * 2)]
  norm_num [Nat.cast_add, Nat.cast_mul]
  ring

theorem sum_range_diff (m : Nat) (F : Nat -> Rat) :
    (Finset.sum (Finset.range m) fun i => F (i + 1) - F i) = F m - F 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring

theorem oddBaseTerm_sum {k : Nat} (hk : 1 ≤ k) :
    (Finset.sum (Finset.range (k + 1)) fun i => oddBaseTerm k i) =
      ((2 * k + 1 : Nat) : Rat) / (((k * (k + 1) : Nat) : Rat)) := by
  rw [Finset.sum_range_succ]
  have hsum : (Finset.sum (Finset.range k) fun i => oddBaseTerm k i) =
      Finset.sum (Finset.range k) fun i => oddTel k (i + 1) - oddTel k i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact oddBaseTerm_tel hk (by simpa using hi)
  rw [hsum, sum_range_diff]
  rw [oddBaseTerm_last hk]
  unfold oddTel
  have hkRat : (((k * (k + 1) : Nat) : Rat)) ≠ 0 := by
    have hnat : k * (k + 1) ≠ 0 :=
      Nat.mul_ne_zero (Nat.ne_of_gt (by omega : 0 < k))
        (Nat.ne_of_gt (by omega : 0 < k + 1))
    exact_mod_cast hnat
  have hc20 : ((Nat.choose (2 * k) 0 : Nat) : Rat) ≠ 0 := by norm_num
  field_simp [hkRat, hc20]
  norm_num [Nat.cast_add, Nat.cast_mul]
  ring

theorem oddBaseTerm_sum_two_mul {k : Nat} (hk : 1 ≤ k) :
    (Finset.sum (Finset.range (2 * k)) fun i => oddBaseTerm k i) =
      (Finset.sum (Finset.range (k + 1)) fun i => oddBaseTerm k i) := by
  rw [show 2 * k = (k + 1) + (k - 1) by omega]
  rw [Finset.sum_range_add]
  have htail : (Finset.sum (Finset.range (k - 1)) fun x => oddBaseTerm k (k + 1 + x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _hx
    unfold oddBaseTerm
    have hlt : k < k + 1 + x := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  rw [htail, add_zero]

noncomputable def evenBaseTerm (k i : Nat) : Rat :=
  (((Nat.choose (k - 1) i : Nat) : Rat)) /
    (((Nat.choose (2 * k - 1) (i + 1) : Nat) : Rat))

noncomputable def evenTel (k i : Nat) : Rat :=
  (-1) * (((i + 2 : Nat) : Rat) / (((k + 1 : Nat) : Rat))) *
    (((Nat.choose (k - 1) i : Nat) : Rat) /
      (((Nat.choose (2 * k - 1) i : Nat) : Rat)))

theorem evenBaseTerm_tel_lt {k i : Nat} (hk : 2 ≤ k) (hi : i < k - 1) :
    evenBaseTerm k i = evenTel k (i + 1) - evenTel k i := by
  unfold evenBaseTerm evenTel
  have hki : i ≤ k - 1 := Nat.le_of_lt hi
  have hki1 : i + 1 ≤ k - 1 := Nat.succ_le_of_lt hi
  have hi2k : i ≤ 2 * k - 1 := by omega
  have hi1_2k : i + 1 ≤ 2 * k - 1 := by omega
  have hc_k_i : ((Nat.choose (k - 1) i : Nat) : Rat) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hki
  have hc_k_i1 : ((Nat.choose (k - 1) (i + 1) : Nat) : Rat) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hki1
  have hc_2k_i : ((Nat.choose (2 * k - 1) i : Nat) : Rat) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hi2k
  have hc_2k_i1 : ((Nat.choose (2 * k - 1) (i + 1) : Nat) : Rat) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hi1_2k
  have hkRat : (((k + 1 : Nat) : Rat)) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero k
  have hi1Rat : (((i + 1 : Nat) : Rat)) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero i
  have hchooseK_nat :
      Nat.choose (k - 1) (i + 1) * (i + 1) =
        Nat.choose (k - 1) i * ((k - 1) - i) := by
    exact Nat.choose_succ_right_eq (k - 1) i
  have hchooseK :
      ((Nat.choose (k - 1) (i + 1) : Nat) : Rat) * ((i + 1 : Nat) : Rat) =
        ((Nat.choose (k - 1) i : Nat) : Rat) * (((k - 1) - i : Nat) : Rat) := by
    exact_mod_cast hchooseK_nat
  have hchoose2_nat :
      Nat.choose (2 * k - 1) (i + 1) * (i + 1) =
        Nat.choose (2 * k - 1) i * ((2 * k - 1) - i) := by
    exact Nat.choose_succ_right_eq (2 * k - 1) i
  have hchoose2 :
      ((Nat.choose (2 * k - 1) (i + 1) : Nat) : Rat) * ((i + 1 : Nat) : Rat) =
        ((Nat.choose (2 * k - 1) i : Nat) : Rat) * (((2 * k - 1) - i : Nat) : Rat) := by
    exact_mod_cast hchoose2_nat
  field_simp [hc_k_i, hc_k_i1, hc_2k_i, hc_2k_i1, hkRat] at hchooseK hchoose2 ⊢
  apply (mul_right_inj' hi1Rat).mp
  ring_nf at hchooseK hchoose2 ⊢
  rw [hchooseK]
  have hmul2 :
      ((1 + i : Nat) : Rat) * ((Nat.choose (k - 1) i : Nat) : Rat) *
          ((Nat.choose (k * 2 - 1) (1 + i) : Nat) : Rat) =
        ((Nat.choose (k - 1) i : Nat) : Rat) *
          (((Nat.choose (k * 2 - 1) i : Nat) : Rat) *
            (((k * 2 - 1) - i : Nat) : Rat)) := by
    calc
      ((1 + i : Nat) : Rat) * ((Nat.choose (k - 1) i : Nat) : Rat) *
          ((Nat.choose (k * 2 - 1) (1 + i) : Nat) : Rat)
          = ((Nat.choose (k - 1) i : Nat) : Rat) *
              (((1 + i : Nat) : Rat) *
                ((Nat.choose (k * 2 - 1) (1 + i) : Nat) : Rat)) := by ring
      _ = ((Nat.choose (k - 1) i : Nat) : Rat) *
          (((Nat.choose (k * 2 - 1) i : Nat) : Rat) *
            (((k * 2 - 1) - i : Nat) : Rat)) := by
            rw [hchoose2]
  rw [hmul2]
  rw [Nat.cast_sub hki, Nat.cast_sub (by omega : i ≤ k * 2 - 1),
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ k * 2)]
  norm_num [Nat.cast_add, Nat.cast_mul]
  ring

theorem evenTel_zero_at_k {k : Nat} (hk : 2 ≤ k) :
    evenTel k k = 0 := by
  unfold evenTel
  rw [Nat.choose_eq_zero_of_lt (by omega : k - 1 < k)]
  simp

theorem evenBaseTerm_last {k : Nat} (hk : 2 ≤ k) :
    evenBaseTerm k (k - 1) = 0 - evenTel k (k - 1) := by
  unfold evenBaseTerm evenTel
  have hkm1 : k - 1 + 1 = k := by omega
  have hkm2 : k - 1 + 2 = k + 1 := by omega
  have hchooseTop :
      Nat.choose (2 * k - 1) (k - 1) = Nat.choose (2 * k - 1) k := by
    have hle : k ≤ 2 * k - 1 := by omega
    have hsub : 2 * k - 1 - k = k - 1 := by omega
    simpa [hsub] using (Nat.choose_symm (n := 2 * k - 1) (k := k) hle)
  rw [hkm1, hkm2, Nat.choose_self, hchooseTop]
  have hc_top : ((Nat.choose (2 * k - 1) k : Nat) : Rat) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (by omega : k ≤ 2 * k - 1)
  have hkRat : (((k + 1 : Nat) : Rat)) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero k
  field_simp [hc_top, hkRat]
  ring

theorem evenBaseTerm_tel {k i : Nat} (hk : 2 ≤ k) (hi : i < k) :
    evenBaseTerm k i = evenTel k (i + 1) - evenTel k i := by
  by_cases hi' : i < k - 1
  · exact evenBaseTerm_tel_lt hk hi'
  · have hi_eq : i = k - 1 := by omega
    subst i
    rw [show k - 1 + 1 = k by omega, evenTel_zero_at_k hk]
    exact evenBaseTerm_last hk

theorem evenTel_two_neg {k : Nat} (hk : 2 ≤ k) :
    0 - evenTel k 2 =
      (2 * (((k - 2 : Nat) : Rat))) /
        ((((k + 1 : Nat) : Rat) * (((2 * k - 1 : Nat) : Rat)))) := by
  unfold evenTel
  have hchooseSmall_nat :
      Nat.choose (k - 1) 2 * 2 = (k - 1) * (k - 2) := by
    have h := Nat.choose_succ_right_eq (k - 1) 1
    simpa [Nat.choose_one_right, show (1 + 1 : Nat) = 2 by omega,
      show k - 1 - 1 = k - 2 by omega] using h
  have hchooseBig_nat :
      Nat.choose (2 * k - 1) 2 * 2 = (2 * k - 1) * (2 * k - 2) := by
    have h := Nat.choose_succ_right_eq (2 * k - 1) 1
    simpa [Nat.choose_one_right, show (1 + 1 : Nat) = 2 by omega,
      show 2 * k - 1 - 1 = 2 * k - 2 by omega] using h
  have hchooseSmall :
      ((Nat.choose (k - 1) 2 : Nat) : Rat) * (2 : Rat) =
        (((k - 1 : Nat) : Rat)) * (((k - 2 : Nat) : Rat)) := by
    exact_mod_cast hchooseSmall_nat
  have hchooseBig :
      ((Nat.choose (2 * k - 1) 2 : Nat) : Rat) * (2 : Rat) =
        (((2 * k - 1 : Nat) : Rat)) * (((2 * k - 2 : Nat) : Rat)) := by
    exact_mod_cast hchooseBig_nat
  have hc_big : ((Nat.choose (2 * k - 1) 2 : Nat) : Rat) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (by omega : 2 ≤ 2 * k - 1)
  have hk1 : (((k + 1 : Nat) : Rat)) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero k
  have h2k1 : (((2 * k - 1 : Nat) : Rat)) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by omega : 0 < 2 * k - 1))
  have htwo : (2 : Rat) ≠ 0 := by norm_num
  field_simp [hc_big, hk1, h2k1]
  apply (mul_right_inj' htwo).mp
  ring_nf at hchooseSmall hchooseBig ⊢
  calc
    ((Nat.choose (k - 1) 2 : Nat) : Rat) * (((k * 2 - 1 : Nat) : Rat)) * 8 =
        (((Nat.choose (k - 1) 2 : Nat) : Rat) * 2) *
          (((k * 2 - 1 : Nat) : Rat)) * 4 := by ring
    _ = ((((k - 1 : Nat) : Rat)) * (((k - 2 : Nat) : Rat))) *
          (((k * 2 - 1 : Nat) : Rat)) * 4 := by rw [hchooseSmall]
    _ = (((k - 2 : Nat) : Rat)) *
          ((((k * 2 - 1 : Nat) : Rat)) * (((k * 2 - 2 : Nat) : Rat))) * 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ k),
            Nat.cast_sub (by omega : 1 ≤ k * 2), Nat.cast_sub (by omega : 2 ≤ k * 2)]
          norm_num [Nat.cast_add, Nat.cast_mul]
          ring
    _ = (((k - 2 : Nat) : Rat)) * (((Nat.choose (k * 2 - 1) 2 : Nat) : Rat) * 2) * 2 := by
          rw [← hchooseBig]
    _ = (((k - 2 : Nat) : Rat)) * (((Nat.choose (k * 2 - 1) 2 : Nat) : Rat)) * 4 := by ring

theorem evenBaseTerm_tail_sum {k : Nat} (hk : 2 ≤ k) :
    (Finset.sum (Finset.range (k - 2)) fun x => evenBaseTerm k (x + 2)) =
      (2 * (((k - 2 : Nat) : Rat))) /
        ((((k + 1 : Nat) : Rat) * (((2 * k - 1 : Nat) : Rat)))) := by
  have hsum :
      (Finset.sum (Finset.range (k - 2)) fun x => evenBaseTerm k (x + 2)) =
        Finset.sum (Finset.range (k - 2)) fun x => evenTel k (x + 3) - evenTel k (x + 2) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxlt : x + 2 < k := by
      exact Nat.add_lt_of_lt_sub (by simpa using hx)
    simpa [Nat.add_assoc] using evenBaseTerm_tel (k := k) (i := x + 2) hk hxlt
  rw [hsum]
  have hdiff := sum_range_diff (k - 2) (fun x => evenTel k (x + 2))
  rw [hdiff]
  rw [show k - 2 + 2 = k by omega, evenTel_zero_at_k hk]
  exact evenTel_two_neg hk

theorem evenBaseTerm_tail_sum_long {k : Nat} (hk : 2 ≤ k) :
    (Finset.sum (Finset.range (2 * k - 3)) fun x => evenBaseTerm k (x + 2)) =
      (Finset.sum (Finset.range (k - 2)) fun x => evenBaseTerm k (x + 2)) := by
  rw [show 2 * k - 3 = (k - 2) + (k - 1) by omega]
  rw [Finset.sum_range_add]
  have htail :
      (Finset.sum (Finset.range (k - 1)) fun x => evenBaseTerm k ((k - 2) + x + 2)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _hx
    unfold evenBaseTerm
    have hlt : k - 1 < (k - 2) + x + 2 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  rw [htail, add_zero]

/-- Odd cycle formula after rewriting the closed-form recurrence value
`mixedPDim` as the reduced shape-chain value `1 + E_1`. -/
theorem mixedPDim_odd_cycle_from_shape_bridge
    {k : Nat} (hk : 1 ≤ k)
    (hshape :
      mixedPDim (2 * k + 1) (odd_len_pos k) =
        1 + oddSpanExpectation (k : Rat) 1) :
    mixedPDim (2 * k + 1) (odd_len_pos k) =
      5 + (1 : Rat) / (((k : Nat) : Rat) * (((k + 1 : Nat) : Rat))) := by
  rw [hshape]
  exact oddSpanExpectation_start_closed_nat hk

/-- Even cycle formula after rewriting the closed-form recurrence value
`mixedPDim` as the reduced singleton-state value `1 + E_1`. -/
theorem mixedPDim_even_cycle_from_shape_bridge
    {k : Nat} (hk : 2 ≤ k)
    (hshape :
      mixedPDim (2 * k) (even_len_pos hk) =
        1 + evenSingletonExpectation (k : Rat)) :
    mixedPDim (2 * k) (even_len_pos hk) =
      5 + (1 : Rat) / (((k - 1 : Nat) : Rat)) -
        (1 : Rat) / (((2 * k - 1 : Nat) : Rat)) -
        (4 : Rat) / (((k + 1 : Nat) : Rat)) := by
  rw [hshape]
  exact evenSingletonExpectation_closed_nat hk

theorem odd_shape_pdimClosedForm_eq_spanExpectation
    {k : Nat} (hk : 1 ≤ k) :
    oddShapePDimClosedForm k =
      1 + oddSpanExpectation (k : Rat) 1 := by
  classical
  unfold oddShapePDimClosedForm pdimClosedForm
  simp [Fintype.card_fin]
  let f : Nat -> Rat := fun j =>
    couponWeight (2 * k + 1) j *
      ((oddShapeNonResolvingCount k j : Nat) : Rat) /
        (((Nat.choose (2 * k + 1) j : Nat) : Rat))
  change (Finset.sum (Finset.range (2 * k + 1)) f) = 1 + oddSpanExpectation (k : Rat) 1
  rw [Finset.sum_range_succ' (f := f) (n := 2 * k)]
  have hf0 : f 0 = 1 := by
    unfold f couponWeight
    rw [oddShape_nonResolvingCount_zero]
    have hnz : (((2 * k + 1 : Nat) : Rat)) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (by omega : 0 < 2 * k + 1))
    simp [Nat.choose_zero_right]
    field_simp [hnz]
    norm_num [Nat.cast_add, Nat.cast_mul] at hnz ⊢
    exact hnz
  have hshift : (Finset.sum (Finset.range (2 * k)) fun i => f (i + 1)) =
      (2 * k + 1 : Rat) * (Finset.sum (Finset.range (2 * k)) fun i => oddBaseTerm k i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hcount := oddShape_nonResolvingCount_eq_mul_choose (k := k) (j := i + 1) (by omega)
    unfold f oddBaseTerm
    rw [hcount]
    have hred := coupon_choose_reduce (n := 2 * k + 1) (j := i + 1) (odd_len_pos k)
      (by simpa using hi)
    calc
      couponWeight (2 * k + 1) (i + 1) * ↑((2 * k + 1) * k.choose (i + 1 - 1)) /
          ↑((2 * k + 1).choose (i + 1))
          = ((2 * k + 1 : Nat) : Rat) *
              (↑(k.choose i) * (couponWeight (2 * k + 1) (i + 1) /
                ↑((2 * k + 1).choose (i + 1)))) := by
              rw [show i + 1 - 1 = i by omega]
              norm_num [Nat.cast_mul]
              ring
      _ = ((2 * k + 1 : Nat) : Rat) *
              (↑(k.choose i) * (1 / ↑((2 * k + 1 - 1).choose (i + 1)))) := by
              rw [hred]
      _ = ↑(2 * k + 1) * (↑(k.choose i) / ↑((2 * k).choose (i + 1))) := by
              have hsub : 2 * k + 1 - 1 = 2 * k := by omega
              rw [hsub]
              ring
      _ = (2 * ↑k + 1) * (↑(k.choose i) / ↑((2 * k).choose (i + 1))) := by
              norm_num [Nat.cast_add, Nat.cast_mul]
  rw [hshift, hf0]
  rw [oddBaseTerm_sum_two_mul hk, oddBaseTerm_sum hk]
  unfold oddSpanExpectation
  have hK : (k : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by omega : 0 < k))
  have hK1 : ((k * (k + 1) : Nat) : Rat) ≠ 0 := by
    exact_mod_cast (Nat.mul_ne_zero (Nat.ne_of_gt (by omega : 0 < k))
      (Nat.ne_of_gt (by omega : 0 < k + 1)))
  field_simp [hK, hK1]
  norm_num [Nat.cast_add, Nat.cast_mul]
  ring

theorem even_shape_pdimClosedForm_eq_singletonExpectation
    {k : Nat} (hk : 2 ≤ k) :
    evenShapePDimClosedForm k hk =
      1 + evenSingletonExpectation (k : Rat) := by
  classical
  unfold evenShapePDimClosedForm pdimClosedForm
  simp [Fintype.card_fin]
  let f : Nat -> Rat := fun j =>
    couponWeight (2 * k) j *
      ((evenShapeNonResolvingCount k hk j : Nat) : Rat) /
        (((Nat.choose (2 * k) j : Nat) : Rat))
  change (Finset.sum (Finset.range (2 * k)) f) = 1 + evenSingletonExpectation (k : Rat)
  rw [show 2 * k = 3 + (2 * k - 3) by omega]
  rw [Finset.sum_range_add]
  have hf0 : f 0 = 1 := by
    unfold f couponWeight
    rw [evenShape_nonResolvingCount_zero hk]
    have hknz : k ≠ 0 := Nat.ne_of_gt (by omega : 0 < k)
    simp [Nat.choose_zero_right, hknz]
  have hf1 :
      f 1 = (((2 * k : Nat) : Rat)) / (((2 * k - 1 : Nat) : Rat)) := by
    unfold f couponWeight
    rw [evenShape_nonResolvingCount_one hk]
    have hnz : (((2 * k : Nat) : Rat)) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (by omega : 0 < 2 * k))
    have hden : (((2 * k - 1 : Nat) : Rat)) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (by omega : 0 < 2 * k - 1))
    simp [Nat.choose_one_right]
    field_simp [hnz, hden]
  have hf2 :
      f 2 = (((2 * k : Nat) : Rat)) / (((2 * k - 2 : Nat) : Rat)) := by
    unfold f couponWeight
    rw [evenShape_nonResolvingCount_two hk]
    have hchoose : ((Nat.choose (2 * k) 2 : Nat) : Rat) ≠ 0 := by
      exact_mod_cast Nat.choose_ne_zero (by omega : 2 ≤ 2 * k)
    have hden : (((2 * k - 2 : Nat) : Rat)) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (by omega : 0 < 2 * k - 2))
    field_simp [hchoose, hden]
  have hfirst :
      (Finset.sum (Finset.range 3) f) =
        1 + (((2 * k : Nat) : Rat)) / (((2 * k - 1 : Nat) : Rat)) +
          (((2 * k : Nat) : Rat)) / (((2 * k - 2 : Nat) : Rat)) := by
    norm_num [Finset.sum_range_succ, hf0, hf1, hf2]
  have htail :
      (Finset.sum (Finset.range (2 * k - 3)) fun x => f (3 + x)) =
        (((2 * k : Nat) : Rat)) *
          (Finset.sum (Finset.range (2 * k - 3)) fun x => evenBaseTerm k (x + 2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hxlt : 3 + x < 2 * k := by
      have hx' : x < 2 * k - 3 := by simpa using hx
      have h := Nat.add_lt_add_right hx' 3
      rw [show 2 * k - 3 + 3 = 2 * k by omega] at h
      omega
    have hcount := evenShape_nonResolvingCount_eq_mul_choose_of_three_le
      (k := k) (j := 3 + x) hk (by omega)
    unfold f evenBaseTerm
    rw [hcount]
    have hred := coupon_choose_reduce (n := 2 * k) (j := 3 + x) (even_len_pos hk) hxlt
    calc
      couponWeight (2 * k) (3 + x) *
            ↑((2 * k) * (k - 1).choose (3 + x - 1)) /
          ↑((2 * k).choose (3 + x))
          = (((2 * k : Nat) : Rat)) *
              (↑((k - 1).choose (x + 2)) *
                (couponWeight (2 * k) (3 + x) / ↑((2 * k).choose (3 + x)))) := by
              rw [show 3 + x - 1 = x + 2 by omega]
              norm_num [Nat.cast_mul]
              ring
      _ = (((2 * k : Nat) : Rat)) *
              (↑((k - 1).choose (x + 2)) *
                (1 / ↑((2 * k - 1).choose (3 + x)))) := by
              rw [hred]
      _ = (((2 * k : Nat) : Rat)) *
              (↑((k - 1).choose (x + 2)) / ↑((2 * k - 1).choose (x + 3))) := by
              rw [show 3 + x = x + 3 by omega]
              ring
  rw [hfirst, htail, evenBaseTerm_tail_sum_long hk, evenBaseTerm_tail_sum hk]
  unfold evenSingletonExpectation
  norm_num [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ k),
    Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_sub (by omega : 2 ≤ 2 * k)]
  have hKp1 : (k : Rat) + 1 ≠ 0 := by
    simpa [Nat.cast_add] using (show (((k + 1 : Nat) : Rat) ≠ 0) by
      exact_mod_cast Nat.succ_ne_zero k)
  have hKm1 : (k : Rat) - 1 ≠ 0 := by
    have hnat : k - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (by omega : 1 < k))
    simpa [Nat.cast_sub (by omega : 1 ≤ k)] using
      (show (((k - 1 : Nat) : Rat) ≠ 0) by exact_mod_cast hnat)
  have h2Km1 : 2 * (k : Rat) - 1 ≠ 0 := by
    have hnat : 2 * k - 1 ≠ 0 := Nat.ne_of_gt (by omega : 0 < 2 * k - 1)
    simpa [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul] using
      (show (((2 * k - 1 : Nat) : Rat) ≠ 0) by exact_mod_cast hnat)
  have h2Km2 : 2 * (k : Rat) - 2 ≠ 0 := by
    have htwice : (2 : Rat) * ((k : Rat) - 1) ≠ 0 := by
      exact mul_ne_zero (by norm_num) hKm1
    convert htwice using 1
    ring
  field_simp [hKp1, hKm1, h2Km1, h2Km2]
  ring

theorem mixedPDim_odd_shape_bridge
    {k : Nat} (hk : 1 ≤ k) :
    mixedPDim (2 * k + 1) (odd_len_pos k) =
      1 + oddSpanExpectation (k : Rat) 1 := by
  classical
  change
    pdimClosedForm (Fin (2 * k + 1))
        (MixedResolvingFamily (2 * k + 1) (odd_len_pos k)) =
      1 + oddSpanExpectation (k : Rat) 1
  rw [pdimClosedForm_congr
    (A := MixedResolvingFamily (2 * k + 1) (odd_len_pos k))
    (B := OddShapeResolvingFamily k)]
  · simpa [oddShapePDimClosedForm] using odd_shape_pdimClosedForm_eq_spanExpectation hk
  · intro S
    constructor
    · intro hres hblock
      exact ((odd_nonResolving_iff_block hk S).mpr hblock) hres
    · intro hnotBlock
      by_contra hnres
      exact hnotBlock ((odd_nonResolving_iff_block hk S).mp hnres)

theorem mixedPDim_even_shape_bridge
    {k : Nat} (hk : 2 ≤ k) :
    mixedPDim (2 * k) (even_len_pos hk) =
      1 + evenSingletonExpectation (k : Rat) := by
  classical
  change
    pdimClosedForm (Fin (2 * k))
        (MixedResolvingFamily (2 * k) (even_len_pos hk)) =
      1 + evenSingletonExpectation (k : Rat)
  rw [pdimClosedForm_congr
    (A := MixedResolvingFamily (2 * k) (even_len_pos hk))
    (B := EvenShapeResolvingFamily k hk)]
  · simpa [evenShapePDimClosedForm] using even_shape_pdimClosedForm_eq_singletonExpectation hk
  · intro S
    constructor
    · intro hres hshape
      exact ((even_nonResolving_iff_block_or_small hk S).mpr hshape) hres
    · intro hnotShape
      by_contra hnres
      exact hnotShape ((even_nonResolving_iff_block_or_small hk S).mp hnres)

/-- Odd-cycle profile-counting result, using the block criterion and finite
telescoping. The historical theorem name is retained. -/
theorem odd_shape_chain_closed_form
    {k : Nat} (hk : 1 ≤ k) :
    mixedPDim (2 * k + 1) (odd_len_pos k) =
      5 + (1 : Rat) / (((k : Nat) : Rat) * (((k + 1 : Nat) : Rat))) := by
  exact mixedPDim_odd_cycle_from_shape_bridge hk
    (mixedPDim_odd_shape_bridge hk)

/-- Even-cycle profile-counting result. The historical theorem name is retained. -/
theorem even_shape_chain_closed_form
    {k : Nat} (hk : 2 ≤ k) :
    mixedPDim (2 * k) (even_len_pos hk) =
      5 + (1 : Rat) / (((k - 1 : Nat) : Rat)) -
        (1 : Rat) / (((2 * k - 1 : Nat) : Rat)) -
        (4 : Rat) / (((k + 1 : Nat) : Rat)) := by
  exact mixedPDim_even_cycle_from_shape_bridge hk
    (mixedPDim_even_shape_bridge hk)

theorem mixedPDim_odd_cycle
    {k : Nat} (hk : 1 ≤ k) :
    mixedPDim (2 * k + 1) (odd_len_pos k) =
      5 + (1 : Rat) / (((k : Nat) : Rat) * (((k + 1 : Nat) : Rat))) :=
  odd_shape_chain_closed_form hk

theorem mixedPDim_even_cycle
    {k : Nat} (hk : 2 ≤ k) :
    mixedPDim (2 * k) (even_len_pos hk) =
      5 + (1 : Rat) / (((k - 1 : Nat) : Rat)) -
        (1 : Rat) / (((2 * k - 1 : Nat) : Rat)) -
        (4 : Rat) / (((k + 1 : Nat) : Rat)) :=
  even_shape_chain_closed_form hk

end Cycle
end ProbMetricDimProof
