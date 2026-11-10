import ProbMetricDimProof.PDim.GeneralClosedFormula
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

/-!
# Positive functionals of non-resolving profiles

The coefficientwise comparison lemma of the paper applies to arbitrary finite
profiles.  Both sampling conventions have strictly positive coefficients below
the full-set level, so equality under a coefficientwise comparison forces
equality at every such level.
-/

namespace ProbMetricDimProof

open scoped BigOperators

/-- The with-replacement functional, allowing rational profile coefficients. -/
noncomputable def couponSum (n : Nat) (a : Nat → Rat) : Rat :=
  ∑ k ∈ Finset.range n, couponWeight n k * a k / (Nat.choose n k : Rat)

/-- The without-replacement functional of a profile. -/
noncomputable def withoutReplacementSum (n : Nat) (a : Nat → Rat) : Rat :=
  ∑ k ∈ Finset.range n, a k / (Nat.choose n k : Rat)

theorem couponWeight_pos {n k : Nat} (hk : k < n) : 0 < couponWeight n k := by
  unfold couponWeight
  exact div_pos (by exact_mod_cast (Nat.zero_lt_of_lt hk))
    (by exact_mod_cast (Nat.sub_pos_of_lt hk))

theorem choose_cast_pos {n k : Nat} (hk : k < n) :
    (0 : Rat) < Nat.choose n k := by
  exact_mod_cast (Nat.choose_pos (Nat.le_of_lt hk))

theorem couponSum_mono {n : Nat} {a b : Nat → Rat}
    (h : ∀ k, k < n → a k ≤ b k) : couponSum n a ≤ couponSum n b := by
  apply Finset.sum_le_sum
  intro k hk
  have hkn := Finset.mem_range.mp hk
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h k hkn) (le_of_lt (couponWeight_pos hkn)))
    (le_of_lt (choose_cast_pos hkn))

theorem couponSum_lt {n : Nat} {a b : Nat → Rat}
    (h : ∀ k, k < n → a k ≤ b k)
    (hstrict : ∃ k, k < n ∧ a k < b k) : couponSum n a < couponSum n b := by
  obtain ⟨j, hj, hlt⟩ := hstrict
  apply Finset.sum_lt_sum
  · intro k hk
    have hkn := Finset.mem_range.mp hk
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h k hkn) (le_of_lt (couponWeight_pos hkn)))
      (le_of_lt (choose_cast_pos hkn))
  · exact ⟨j, Finset.mem_range.mpr hj,
      (div_lt_div_iff_of_pos_right (choose_cast_pos hj)).mpr
        (mul_lt_mul_of_pos_left hlt (couponWeight_pos hj))⟩

theorem couponSum_eq_iff {n : Nat} {a b : Nat → Rat}
    (h : ∀ k, k < n → a k ≤ b k) :
    couponSum n a = couponSum n b ↔ ∀ k, k < n → a k = b k := by
  constructor
  · intro heq k hk
    by_contra hne
    have hlt := couponSum_lt h ⟨k, hk, lt_of_le_of_ne (h k hk) hne⟩
    exact (ne_of_lt hlt) heq
  · intro heq
    exact Finset.sum_congr rfl fun k hk => by rw [heq k (Finset.mem_range.mp hk)]

theorem withoutReplacementSum_mono {n : Nat} {a b : Nat → Rat}
    (h : ∀ k, k < n → a k ≤ b k) :
    withoutReplacementSum n a ≤ withoutReplacementSum n b := by
  apply Finset.sum_le_sum
  intro k hk
  exact div_le_div_of_nonneg_right (h k (Finset.mem_range.mp hk))
    (le_of_lt (choose_cast_pos (Finset.mem_range.mp hk)))

theorem withoutReplacementSum_lt {n : Nat} {a b : Nat → Rat}
    (h : ∀ k, k < n → a k ≤ b k)
    (hstrict : ∃ k, k < n ∧ a k < b k) :
    withoutReplacementSum n a < withoutReplacementSum n b := by
  obtain ⟨j, hj, hlt⟩ := hstrict
  apply Finset.sum_lt_sum
  · intro k hk
    exact div_le_div_of_nonneg_right (h k (Finset.mem_range.mp hk))
      (le_of_lt (choose_cast_pos (Finset.mem_range.mp hk)))
  · exact ⟨j, Finset.mem_range.mpr hj,
      (div_lt_div_iff_of_pos_right (choose_cast_pos hj)).mpr hlt⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pdimClosedForm_eq_couponSum (A : Finset V → Prop) [DecidablePred A] :
    pdimClosedForm V A =
      couponSum (Fintype.card V) (fun k => (nonResolvingCount V A k : Rat)) := rfl

/-- A larger absorbing family has fewer non-resolving sets. -/
theorem nonResolvingCount_antitone
    {A B : Finset V → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ S, A S → B S) (k : Nat) :
    nonResolvingCount V B k ≤ nonResolvingCount V A k := by
  apply Finset.card_le_card
  intro S hS
  obtain ⟨hcard, hnB⟩ := Finset.mem_filter.mp hS
  exact Finset.mem_filter.mpr ⟨hcard, fun hA => hnB (h S hA)⟩

theorem pdimClosedForm_le_of_nonResolvingCount_le
    {A B : Finset V → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ k, k < Fintype.card V →
      nonResolvingCount V A k ≤ nonResolvingCount V B k) :
    pdimClosedForm V A ≤ pdimClosedForm V B := by
  apply couponSum_mono
  intro k hk
  exact_mod_cast h k hk

theorem pdimClosedForm_lt_of_nonResolvingCount_lt
    {A B : Finset V → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ k, k < Fintype.card V →
      nonResolvingCount V A k ≤ nonResolvingCount V B k)
    (hstrict : ∃ k, k < Fintype.card V ∧
      nonResolvingCount V A k < nonResolvingCount V B k) :
    pdimClosedForm V A < pdimClosedForm V B := by
  apply couponSum_lt
  · intro k hk
    exact_mod_cast h k hk
  · obtain ⟨k, hk, hlt⟩ := hstrict
    exact ⟨k, hk, by exact_mod_cast hlt⟩

/-- Adding absorbing sets can only decrease the closed-form recurrence value. -/
theorem pdimClosedForm_antitone
    {A B : Finset V → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ S, A S → B S) : pdimClosedForm V B ≤ pdimClosedForm V A := by
  exact pdimClosedForm_le_of_nonResolvingCount_le
    (fun k _ => nonResolvingCount_antitone h k)

theorem pdimClosedForm_congr
    {A B : Finset V → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ S, A S ↔ B S) : pdimClosedForm V A = pdimClosedForm V B := by
  apply le_antisymm
  · exact pdimClosedForm_antitone (fun S => (h S).mpr)
  · exact pdimClosedForm_antitone (fun S => (h S).mp)

namespace ResolverSystem

variable {E : Type*}

omit [Fintype V] [DecidableEq V] in
/-- A mixed resolving set resolves the vertex objects. -/
theorem mixed_resolving_imp_vertex
    (vertexDist : V → V → Nat) (edgeDist : V → E → Nat) {S : Finset V}
    (h : (mixedSystem V E vertexDist edgeDist).Resolving S) :
    (⟨vertexDist⟩ : ResolverSystem V V).Resolving S := by
  intro x y hxy
  exact h (.vertex x) (.vertex y) (fun heq => hxy (MixedObj.vertex.inj heq))

omit [Fintype V] [DecidableEq V] in
/-- A mixed resolving set resolves the edge objects. -/
theorem mixed_resolving_imp_edge
    (vertexDist : V → V → Nat) (edgeDist : V → E → Nat) {S : Finset V}
    (h : (mixedSystem V E vertexDist edgeDist).Resolving S) :
    (⟨edgeDist⟩ : ResolverSystem V E).Resolving S := by
  intro x y hxy
  exact h (.edge x) (.edge y) (fun heq => hxy (MixedObj.edge.inj heq))

attribute [local instance] Classical.propDecidable in
/-- Proposition 3.2, on the closed-form recurrence side. -/
theorem mixed_pdimClosedForm_ge
    (vertexDist : V → V → Nat) (edgeDist : V → E → Nat) :
    let mixed := (mixedSystem V E vertexDist edgeDist).Resolving
    let vertex := (⟨vertexDist⟩ : ResolverSystem V V).Resolving
    let edge := (⟨edgeDist⟩ : ResolverSystem V E).Resolving
    max (pdimClosedForm V vertex) (pdimClosedForm V edge) ≤ pdimClosedForm V mixed := by
  apply max_le
  · exact pdimClosedForm_antitone (fun _ h => mixed_resolving_imp_vertex _ _ h)
  · exact pdimClosedForm_antitone (fun _ h => mixed_resolving_imp_edge _ _ h)

end ResolverSystem

end ProbMetricDimProof
