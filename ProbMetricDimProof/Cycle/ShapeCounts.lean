import ProbMetricDimProof.Cycle.MixedResolving

/-!
# Counting cyclic block shapes

This file is intentionally separate from `MixedPDim`: it develops reusable
finite-counting lemmas for subsets of a cycle that fit inside a consecutive
block.  The main combinatorial object is the family of nonempty subsets whose
distinguished first vertex is the start of a containing block.
-/

namespace ProbMetricDimProof
namespace Cycle

open scoped BigOperators

noncomputable section

/-- The point `t` steps clockwise from `a`. -/
def shiftPoint (n : Nat) (hn : 0 < n) (a : Fin n) (t : Nat) : Fin n :=
  ⟨(a.val + t) % n, Nat.mod_lt (a.val + t) hn⟩

theorem shiftPoint_zero {n : Nat} (hn : 0 < n) (a : Fin n) :
    shiftPoint n hn a 0 = a := by
  ext
  simp [shiftPoint, Nat.mod_eq_of_lt a.isLt]

theorem block_eq_range_shiftPoint {n r : Nat} (hn : 0 < n) (a : Fin n) :
    block n hn a r = (Finset.range r).image (shiftPoint n hn a) := by
  rfl

/-- Clockwise distance from the start of a block to the point `t` steps
clockwise, before wraparound can occur. -/
theorem cwDist_shiftPoint_of_lt
    {n t : Nat} (hn : 0 < n) (a : Fin n) (ht : t < n) :
    cwDist (n := n) a (shiftPoint n hn a t) = t := by
  unfold shiftPoint
  have hbase := cwDist_shift_of_le (n := n) (a := a.val) (t := 0) (j := t)
    hn (by omega) ht
  simpa [Nat.mod_eq_of_lt a.isLt] using hbase

theorem shiftPoint_injective_on_range
    {n r : Nat} (hn : 0 < n) (hr : r ≤ n) (a : Fin n) :
    Set.InjOn (shiftPoint n hn a) {t | t < r} := by
  intro t ht u hu htu
  have htIn : t < n := lt_of_lt_of_le ht hr
  have huIn : u < n := lt_of_lt_of_le hu hr
  have hcwt : cwDist (n := n) a (shiftPoint n hn a t) = t :=
    cwDist_shiftPoint_of_lt hn a htIn
  have hcwu : cwDist (n := n) a (shiftPoint n hn a u) = u :=
    cwDist_shiftPoint_of_lt hn a huIn
  rw [← hcwt, ← hcwu, htu]

theorem card_block_eq
    {n r : Nat} (hn : 0 < n) (hr : r ≤ n) (a : Fin n) :
    (block n hn a r).card = r := by
  rw [block_eq_range_shiftPoint]
  rw [Finset.card_image_of_injOn]
  · simp
  · intro t ht u hu htu
    exact shiftPoint_injective_on_range hn hr a
      (by simpa using Finset.mem_range.mp ht)
      (by simpa using Finset.mem_range.mp hu)
      htu

theorem cwDist_shiftPoint
    {n r t : Nat} (hn : 0 < n) (hr : r ≤ n) (a : Fin n) (ht : t < r) :
    cwDist (n := n) a (shiftPoint n hn a t) = t := by
  exact cwDist_shiftPoint_of_lt hn a (lt_of_lt_of_le ht hr)

theorem cwDist_lt_of_mem_block
    {n r : Nat} (hn : 0 < n) (hr : r ≤ n) {a x : Fin n}
    (hx : x ∈ block n hn a r) :
    cwDist a x < r := by
  rw [block_eq_range_shiftPoint] at hx
  rcases Finset.mem_image.mp hx with ⟨t, htRange, rfl⟩
  have ht : t < r := Finset.mem_range.mp htRange
  rw [cwDist_shiftPoint hn hr a ht]
  exact ht

theorem mem_block_iff_cwDist_lt
    {n r : Nat} (hn : 0 < n) (hr : r ≤ n) {a x : Fin n} :
    x ∈ block n hn a r ↔ cwDist a x < r := by
  constructor
  · exact cwDist_lt_of_mem_block hn hr
  · exact mem_block_of_cwDist_lt hn

/-- The `j`-subsets of the block starting at `a` whose distinguished first
vertex is exactly `a`. -/
def startedBlockSubsets
    (n : Nat) (hn : 0 < n) (r j : Nat) (a : Fin n) : Finset (Finset (Fin n)) :=
  (((block n hn a r).erase a).powersetCard (j - 1)).image fun T => insert a T

theorem startedBlockSubsets_card
    {n r j : Nat} (hn : 0 < n) (hr0 : 0 < r) (hr : r ≤ n) (a : Fin n) :
    (startedBlockSubsets n hn r j a).card = Nat.choose (r - 1) (j - 1) := by
  classical
  unfold startedBlockSubsets
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard]
    have ha : a ∈ block n hn a r := mem_block_self hn a hr0
    rw [Finset.card_erase_of_mem ha, card_block_eq hn hr a]
  · intro T hT U hU hTU
    have haT : a ∉ T := by
      have hsub := (Finset.mem_powersetCard.mp hT).1
      exact fun ha => Finset.notMem_erase a (block n hn a r) (hsub ha)
    have haU : a ∉ U := by
      have hsub := (Finset.mem_powersetCard.mp hU).1
      exact fun ha => Finset.notMem_erase a (block n hn a r) (hsub ha)
    calc
      T = (insert a T).erase a := by simp [haT]
      _ = (insert a U).erase a := by
        simpa using congrArg (fun S : Finset (Fin n) => S.erase a) hTU
      _ = U := by simp [haU]

theorem mem_startedBlockSubsets_iff
    {n r j : Nat} (hn : 0 < n) (hr0 : 0 < r) (_hr : r ≤ n)
    (hj : 1 ≤ j)
    {a : Fin n} {S : Finset (Fin n)} :
    S ∈ startedBlockSubsets n hn r j a ↔
      S.card = j ∧ a ∈ S ∧ S ⊆ block n hn a r := by
  classical
  constructor
  · intro hS
    unfold startedBlockSubsets at hS
    rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
    have hTprops := Finset.mem_powersetCard.mp hT
    have hsubT : T ⊆ (block n hn a r).erase a := hTprops.1
    have hcardT : T.card = j - 1 := hTprops.2
    have haT : a ∉ T := by
      intro ha
      exact Finset.notMem_erase a (block n hn a r) (hsubT ha)
    have haBlock : a ∈ block n hn a r := mem_block_self hn a hr0
    constructor
    · rw [Finset.card_insert_of_notMem haT, hcardT]
      omega
    constructor
    · simp
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact haBlock
      · exact Finset.mem_of_mem_erase (hsubT hxT)
  · rintro ⟨hcard, haS, hsub⟩
    unfold startedBlockSubsets
    refine Finset.mem_image.mpr ⟨S.erase a, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      constructor
      · intro x hx
        rw [Finset.mem_erase] at hx
        rw [Finset.mem_erase]
        exact ⟨hx.1, hsub hx.2⟩
      · rw [Finset.card_erase_of_mem haS, hcard]
    · exact Finset.insert_erase haS

end

end Cycle
end ProbMetricDimProof
