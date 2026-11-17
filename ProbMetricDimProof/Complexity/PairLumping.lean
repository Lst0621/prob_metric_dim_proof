import ProbMetricDimProof.PDim.Lumping

/-!
# Lumping vertices into equal blocks

Let `π : V → Option P` send each vertex to a block, or to `none` for vertices
that never matter, with every block of the same size `s`.  If a family only
depends on which blocks a set meets, then each uniform draw hits a uniformly
random block with probability `s |P| / n`.  Hence the expected hitting time is
the block-level value scaled by `n / (s |P|)`.
-/

namespace ProbMetricDimProof

open scoped BigOperators

variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]

/-- The blocks met by a vertex set. -/
def blocksHit (π : V → Option P) (S : Finset V) : Finset P :=
  (Finset.univ : Finset P).filter fun p => ∃ v ∈ S, π v = some p

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem mem_blocksHit (π : V → Option P) (S : Finset V) (p : P) :
    p ∈ blocksHit π S ↔ ∃ v ∈ S, π v = some p := by
  simp [blocksHit]

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem blocksHit_empty (π : V → Option P) : blocksHit π ∅ = ∅ := by
  ext p
  simp

omit [Fintype V] [DecidableEq V] in
theorem blocksHit_mono (π : V → Option P) {S T : Finset V} (h : S ⊆ T) :
    blocksHit π S ⊆ blocksHit π T := by
  intro p hp
  obtain ⟨v, hv, hvp⟩ := (mem_blocksHit π S p).mp hp
  exact (mem_blocksHit π T p).mpr ⟨v, h hv, hvp⟩

/-- The block set after adding a vertex mapped to `o`. -/
def extendBlocks (T : Finset P) : Option P → Finset P
  | none => T
  | some p => insert p T

omit [Fintype V] in
theorem blocksHit_insert (π : V → Option P) (S : Finset V) (v : V) :
    blocksHit π (insert v S) = extendBlocks (blocksHit π S) (π v) := by
  ext p
  cases hv : π v with
  | none =>
    simp only [extendBlocks, mem_blocksHit, Finset.mem_insert]
    constructor
    · rintro ⟨w, rfl | hw, hwp⟩
      · rw [hv] at hwp; cases hwp
      · exact ⟨w, hw, hwp⟩
    · rintro ⟨w, hw, hwp⟩
      exact ⟨w, Or.inr hw, hwp⟩
  | some q =>
    simp only [extendBlocks, mem_blocksHit, Finset.mem_insert]
    constructor
    · rintro ⟨w, rfl | hw, hwp⟩
      · rw [hv] at hwp; exact Or.inl (Option.some_injective _ hwp).symm
      · exact Or.inr ⟨w, hw, hwp⟩
    · rintro (rfl | ⟨w, hw, hwp⟩)
      · exact ⟨v, Or.inl rfl, hv⟩
      · exact ⟨w, Or.inr hw, hwp⟩

omit [DecidableEq V] in
theorem blocksHit_univ (π : V → Option P) (hsurj : ∀ p, ∃ v, π v = some p) :
    blocksHit π Finset.univ = Finset.univ := by
  ext p
  obtain ⟨v, hv⟩ := hsurj p
  simp only [mem_blocksHit, Finset.mem_univ, true_and, iff_true]
  exact ⟨v, hv⟩

omit [DecidableEq V] in
/-- Summing a function of the block label over all vertices. -/
theorem sum_comp_blocks {R : Type*} [CommSemiring R] (π : V → Option P) (s : Nat)
    (hfiber : ∀ p, ((Finset.univ : Finset V).filter fun v => π v = some p).card = s)
    (F : Option P → R) :
    (∑ v : V, F (π v)) =
      (((Finset.univ : Finset V).filter fun v => π v = none).card : R) * F none +
        (s : R) * ∑ p : P, F (some p) := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset V) π (fun v => F (π v)),
    Fintype.sum_option, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2])]
    simp
  · apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2])]
    simp [hfiber p]

omit [DecidableEq V] in
theorem card_unblocked_add (π : V → Option P) (s : Nat)
    (hfiber : ∀ p, ((Finset.univ : Finset V).filter fun v => π v = some p).card = s) :
    ((Finset.univ : Finset V).filter fun v => π v = none).card + s * Fintype.card P =
      Fintype.card V := by
  have h := sum_comp_blocks (R := Nat) π s hfiber (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Nat.cast_id] at h
  omega

/-- The block-level recurrence value lifts to the vertex level after scaling
by `n / (s |P|)`. -/
theorem recurrenceValue_blocksHit (π : V → Option P) (s : Nat) (hs : 0 < s)
    (hfiber : ∀ p, ((Finset.univ : Finset V).filter fun v => π v = some p).card = s)
    (B : Finset P → Prop) [DecidablePred B] (hBfull : B Finset.univ) (S : Finset V) :
    recurrenceValue (fun S => B (blocksHit π S)) S =
      (Fintype.card V : Rat) / ((s * Fintype.card P : Nat) : Rat) *
        recurrenceValue B (blocksHit π S) := by
  have hsurj : ∀ p, ∃ v, π v = some p := by
    intro p
    have hpos : 0 < ((Finset.univ : Finset V).filter fun v => π v = some p).card := by
      rw [hfiber p]; exact hs
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  have hAfull : B (blocksHit π Finset.univ) := by rw [blocksHit_univ π hsurj]; exact hBfull
  apply recurrenceValue_eq_of_uniform_step (fun S => B (blocksHit π S)) hAfull
  · intro T hT
    simp [recurrenceValue_of_absorbing B _ hT]
  · intro T hT
    set U := blocksHit π T
    have hBU : ¬ B U := hT
    have hK : 0 < Fintype.card P := by
      by_contra hK
      have hU : U = Finset.univ := by
        ext p
        exact absurd (Fintype.card_pos_iff.mpr ⟨p⟩) hK
      exact hBU (hU ▸ hBfull)
    have hstepB := (canonicalHittingRecurrence B).expectedFrom_uniform_step B hBfull U hBU
    change recurrenceValue B U = 1 + (∑ p : P, recurrenceValue B (insert p U)) /
      (Fintype.card P : Rat) at hstepB
    have hsum : (∑ v : V, (Fintype.card V : Rat) / ((s * Fintype.card P : Nat) : Rat) *
        recurrenceValue B (blocksHit π (insert v T))) =
        (((Finset.univ : Finset V).filter fun v => π v = none).card : Rat) *
            ((Fintype.card V : Rat) / ((s * Fintype.card P : Nat) : Rat) * recurrenceValue B U) +
          (s : Rat) * ∑ p : P, (Fintype.card V : Rat) / ((s * Fintype.card P : Nat) : Rat) *
            recurrenceValue B (insert p U) := by
      simp_rw [blocksHit_insert]
      exact sum_comp_blocks π s hfiber
        (fun o => (Fintype.card V : Rat) / ((s * Fintype.card P : Nat) : Rat) *
          recurrenceValue B (extendBlocks U o))
    rw [hsum, ← Finset.mul_sum]
    have hcount := card_unblocked_add π s hfiber
    have hcountQ : (((Finset.univ : Finset V).filter fun v => π v = none).card : Rat) =
        (Fintype.card V : Rat) - (s : Rat) * (Fintype.card P : Rat) := by
      rw [← hcount]; push_cast; ring
    rw [hcountQ]
    have hKQ : (Fintype.card P : Rat) ≠ 0 := by exact_mod_cast hK.ne'
    have hsQ : (s : Rat) ≠ 0 := by exact_mod_cast hs.ne'
    have hn : 0 < Fintype.card V := by
      have := Nat.mul_pos hs hK
      omega
    have hnQ : (Fintype.card V : Rat) ≠ 0 := by exact_mod_cast hn.ne'
    have hsumB : (∑ p : P, recurrenceValue B (insert p U)) =
        (Fintype.card P : Rat) * (recurrenceValue B U - 1) := by
      rw [hstepB]; field_simp; ring
    rw [hsumB]
    push_cast
    field_simp
    ring

/-- Block lumping for the closed form. -/
theorem pdimClosedForm_blocksHit (π : V → Option P) (s : Nat) (hs : 0 < s)
    (hfiber : ∀ p, ((Finset.univ : Finset V).filter fun v => π v = some p).card = s)
    (B : Finset P → Prop) [DecidablePred B] (hB : UpwardClosed B) (hBfull : B Finset.univ) :
    pdimClosedForm V (fun S => B (blocksHit π S)) =
      (Fintype.card V : Rat) / ((s * Fintype.card P : Nat) : Rat) * pdimClosedForm P B := by
  have hsurj : ∀ p, ∃ v, π v = some p := by
    intro p
    have hpos : 0 < ((Finset.univ : Finset V).filter fun v => π v = some p).card := by
      rw [hfiber p]; exact hs
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  have hA : UpwardClosed (fun S : Finset V => B (blocksHit π S)) :=
    fun hST hS => hB (blocksHit_mono π hST) hS
  have hAfull : B (blocksHit π Finset.univ) := by rw [blocksHit_univ π hsurj]; exact hBfull
  rw [← recurrenceValue_empty_eq_pdimClosedForm _ hA hAfull,
    ← recurrenceValue_empty_eq_pdimClosedForm B hB hBfull,
    recurrenceValue_blocksHit π s hs hfiber B hBfull, blocksHit_empty]

end ProbMetricDimProof
