import ProbMetricDimProof.Cycle.ShapeChain
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Exact draw counts for cycle span transitions

The draw position is the clockwise offset from the first endpoint of the
short containing arc. Counts are proved directly by finite intervals and
two-element fibers, independently of resolving-profile enumeration.
-/

namespace ProbMetricDimProof.Cycle

private theorem card_fin_filter_Ico {n a b : Nat} (hb : b ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun t => a ≤ t.val ∧ t.val < b).card = b - a := by
  have heq :
      (((Finset.univ : Finset (Fin n)).filter fun t => a ≤ t.val ∧ t.val < b).image
        Fin.val) = Finset.Ico a b := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hx
      exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ico]

private theorem card_fin_filter_pair {n a b : Nat} (ha : a < n) (hb : b < n)
    (hab : a ≠ b) :
    ((Finset.univ : Finset (Fin n)).filter fun t => t.val = a ∨ t.val = b).card = 2 := by
  have heq : ((Finset.univ : Finset (Fin n)).filter fun t => t.val = a ∨ t.val = b) =
      {⟨a, ha⟩, ⟨b, hb⟩} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  rw [heq, Finset.card_pair]
  exact fun h => hab (congrArg Fin.val h)

/-- The ordinary span transition; zero denotes absorption. -/
def arcNextSpan (n c r x : Nat) : Nat :=
  if x < r then r else
    if min (x + 1) (n - x + r) ≤ c then min (x + 1) (n - x + r) else 0

theorem arcNextSpan_self_iff {n c r x : Nat} (hx : x < n) (hr : 1 ≤ r) (_hrc : r ≤ c) :
    arcNextSpan n c r x = r ↔ x < r := by
  unfold arcNextSpan
  split_ifs <;> omega

theorem arcNextSpan_zero_iff {n c r x : Nat} (hx : x < n) (hr : 1 ≤ r) (hrc : r ≤ c) :
    arcNextSpan n c r x = 0 ↔ c ≤ x ∧ x < n + r - c := by
  unfold arcNextSpan
  split_ifs <;> omega

theorem arcNextSpan_future_iff {n c r s x : Nat}
    (hx : x < n) (hr : 1 ≤ r) (hrc : r ≤ c) (hc : c < n)
    (hhalf : 2 * c ≤ n + r) (hrs : r < s) (hsc : s ≤ c) :
    arcNextSpan n c r x = s ↔ x = s - 1 ∨ x = n + r - s := by
  unfold arcNextSpan
  split_ifs <;> omega

theorem arcNextSpan_range {n c r x : Nat} (_hx : x < n) (_hr : 1 ≤ r) (hrc : r ≤ c) :
    arcNextSpan n c r x = 0 ∨
      r ≤ arcNextSpan n c r x ∧ arcNextSpan n c r x ≤ c := by
  unfold arcNextSpan
  split_ifs <;> omega

/-- Ordinary arc-state fibers: the old arc, two exterior offsets for each
larger transient span, and one central interval of absorbing draws. -/
theorem arcNextSpan_fiber_card {n c r : Nat}
    (hr : 1 ≤ r) (hrc : r ≤ c) (hc : c < n) (hhalf : 2 * c ≤ n + r) (s : Nat) :
    ((Finset.univ : Finset (Fin n)).filter fun t => arcNextSpan n c r t.val = s).card =
      if s = r then r else if r < s ∧ s ≤ c then 2 else if s = 0 then n + r - 2 * c else 0 := by
  by_cases hsr : s = r
  · subst s
    simp only [ite_true]
    have heq : ((Finset.univ : Finset (Fin n)).filter fun t => arcNextSpan n c r t.val = r) =
        (Finset.univ : Finset (Fin n)).filter (fun t => 0 ≤ t.val ∧ t.val < r) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, true_and]
      exact arcNextSpan_self_iff t.isLt hr hrc
    rw [heq, card_fin_filter_Ico (by omega : r ≤ n), Nat.sub_zero]
  · rw [if_neg hsr]
    by_cases hf : r < s ∧ s ≤ c
    · rw [if_pos hf]
      have heq : ((Finset.univ : Finset (Fin n)).filter fun t => arcNextSpan n c r t.val = s) =
          (Finset.univ : Finset (Fin n)).filter (fun t => t.val = s - 1 ∨ t.val = n + r - s) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact arcNextSpan_future_iff t.isLt hr hrc hc hhalf hf.1 hf.2
      rw [heq, card_fin_filter_pair (by omega : s - 1 < n) (by omega : n + r - s < n)
        (by omega : s - 1 ≠ n + r - s)]
    · rw [if_neg hf]
      by_cases hs0 : s = 0
      · subst s
        simp only [ite_true]
        have heq : ((Finset.univ : Finset (Fin n)).filter fun t => arcNextSpan n c r t.val = 0) =
            (Finset.univ : Finset (Fin n)).filter (fun t => c ≤ t.val ∧ t.val < n + r - c) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact arcNextSpan_zero_iff t.isLt hr hrc
        rw [heq, card_fin_filter_Ico (by omega : n + r - c ≤ n)]
        omega
      · rw [if_neg hs0]
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro t _ht heq
        have h := arcNextSpan_range t.isLt hr hrc
        rw [heq] at h
        omega

/-- Odd-cycle transition at a clockwise draw offset. -/
def oddNextSpan (k r : Nat) (t : Fin (2 * k + 1)) : Nat :=
  arcNextSpan (2 * k + 1) (k + 1) r t.val

theorem oddNextSpan_le {k r : Nat} (hrk : r ≤ k + 1) (t : Fin (2 * k + 1)) :
    oddNextSpan k r t ≤ k + 1 := by
  unfold oddNextSpan arcNextSpan
  split_ifs <;> omega

theorem oddNextSpan_fiber_card {k r : Nat} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hrk : r ≤ k + 1) (s : Nat) :
    ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun t => oddNextSpan k r t = s).card =
      if s = r then r else if r < s ∧ s ≤ k + 1 then 2 else if s = 0 then r - 1 else 0 := by
  have h := arcNextSpan_fiber_card hr hrk (by omega : k + 1 < 2 * k + 1)
    (by omega : 2 * (k + 1) ≤ 2 * k + 1 + r) s
  have hsub : 2 * k + 1 + r - 2 * (k + 1) = r - 1 := by omega
  simpa only [oddNextSpan, hsub] using h

/-- Even-cycle transition, including the exceptional singleton-to-antipode draw. -/
def evenNextSpan (k r : Nat) (t : Fin (2 * k)) : Nat :=
  if t.val < r then r else
    if min (t.val + 1) (2 * k - t.val + r) ≤ k then min (t.val + 1) (2 * k - t.val + r)
    else if r = 1 then k + 1 else 0

theorem evenNextSpan_le {k r : Nat} (hrk : r ≤ k) (t : Fin (2 * k)) :
    evenNextSpan k r t ≤ k + 1 := by
  unfold evenNextSpan
  split_ifs <;> omega

theorem evenNextSpan_regular {k r : Nat} (hr : 2 ≤ r) (t : Fin (2 * k)) :
    evenNextSpan k r t = arcNextSpan (2 * k) k r t.val := by
  simp only [evenNextSpan, arcNextSpan, if_neg (by omega : r ≠ 1)]

theorem evenNextSpan_fiber_card {k r : Nat} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hrk : r ≤ k) (s : Nat) :
    ((Finset.univ : Finset (Fin (2 * k))).filter fun t => evenNextSpan k r t = s).card =
      if s = r then r else if r < s ∧ s ≤ k then 2 else if s = 0 then r else 0 := by
  have h := arcNextSpan_fiber_card (by omega : 1 ≤ r) hrk (by omega : k < 2 * k)
    (by omega : 2 * k ≤ 2 * k + r) s
  have hsub : 2 * k + r - 2 * k = r := by omega
  simpa only [evenNextSpan_regular hr, hsub] using h

theorem evenNextSpan_singleton_eq {k : Nat} (hk : 2 ≤ k) (t : Fin (2 * k)) :
    evenNextSpan k 1 t = if t.val = k then k + 1 else arcNextSpan (2 * k) k 1 t.val := by
  have ht := t.isLt
  unfold evenNextSpan arcNextSpan
  split_ifs <;> omega

theorem evenNextSpan_singleton_antipode_iff {k : Nat} (hk : 2 ≤ k) (t : Fin (2 * k)) :
    evenNextSpan k 1 t = k + 1 ↔ t.val = k := by
  have ht := t.isLt
  unfold evenNextSpan
  split_ifs <;> omega

theorem evenNextSpan_singleton_fiber_card {k : Nat} (hk : 2 ≤ k) (s : Nat) :
    ((Finset.univ : Finset (Fin (2 * k))).filter fun t => evenNextSpan k 1 t = s).card =
      if s = 1 then 1 else if 2 ≤ s ∧ s ≤ k then 2 else if s = k + 1 then 1 else 0 := by
  by_cases hanti : s = k + 1
  · subst s
    rw [if_neg (by omega : k + 1 ≠ 1), if_neg (by omega : ¬ (2 ≤ k + 1 ∧ k + 1 ≤ k)), if_pos rfl]
    have heq : ((Finset.univ : Finset (Fin (2 * k))).filter fun t => evenNextSpan k 1 t = k + 1) =
        {⟨k, by omega⟩} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]
      exact evenNextSpan_singleton_antipode_iff hk t
    rw [heq, Finset.card_singleton]
  · have hgeneric := arcNextSpan_fiber_card (n := 2 * k) (c := k) (r := 1)
      (by omega) (by omega) (by omega) (by omega) s
    -- The exceptional offset removes the only ordinary absorbing draw.
    by_cases hs0 : s = 0
    · subst s
      rw [if_neg (by omega : 0 ≠ 1), if_neg (by omega : ¬ (2 ≤ 0 ∧ 0 ≤ k)), if_neg hanti]
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro t _ht heq
      have ht := t.isLt
      unfold evenNextSpan at heq
      split_ifs at heq <;> omega
    · have hfilter : ((Finset.univ : Finset (Fin (2 * k))).filter fun t => evenNextSpan k 1 t = s) =
          (Finset.univ : Finset (Fin (2 * k))).filter (fun t => arcNextSpan (2 * k) k 1 t.val = s) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [evenNextSpan_singleton_eq hk]
        split_ifs with ht
        · have hzero : arcNextSpan (2 * k) k 1 t.val = 0 := by
            apply (arcNextSpan_zero_iff t.isLt (by omega) (by omega)).mpr
            omega
          rw [hzero]
          omega
        · rfl
      rw [hfilter, hgeneric]
      have hfuture : (1 < s ∧ s ≤ k) ↔ (2 ≤ s ∧ s ≤ k) := by omega
      simp only [hfuture, hs0, hanti, ite_false]

end ProbMetricDimProof.Cycle
