import ProbMetricDimProof.Complexity.PairLumping
import ProbMetricDimProof.PDim.Extremal

set_option backward.isDefEq.respectTransparency false

/-! At the first feasible size, a set that hits the required blocks chooses
exactly one vertex from each hit block. -/

namespace ProbMetricDimProof.Hardness

open scoped BigOperators
attribute [local instance] Classical.propDecidable

section Blocks

variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]

omit [Fintype V] [DecidableEq V] in
theorem card_blocksHit_le (π : V → Option P) (S : Finset V) :
    (blocksHit π S).card ≤ S.card := by
  let e : P ↪ Option P := ⟨some, Option.some_injective _⟩
  have h : (blocksHit π S).map e ⊆ S.image π := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, hvp⟩ := (mem_blocksHit π S p).mp hp
    exact Finset.mem_image.mpr ⟨v, hv, hvp⟩
  simpa using (Finset.card_le_card h).trans Finset.card_image_le

omit [Fintype V] in
private noncomputable def selectBlocks (π : V → Option P) (T : Finset P)
    (f : ∀ p : T, {v // π v = some p.val}) : Finset V :=
  T.attach.image fun p => (f p).val

omit [Fintype V] [Fintype P] [DecidableEq P] in
private theorem card_selectBlocks (π : V → Option P) (T : Finset P)
    (f : ∀ p : T, {v // π v = some p.val}) :
    (selectBlocks π T f).card = T.card := by
  rw [selectBlocks, Finset.card_image_of_injective, Finset.card_attach]
  intro p q h
  apply Subtype.ext
  exact Option.some_injective _ ((f p).property.symm.trans
    ((congrArg π h).trans (f q).property))

omit [Fintype V] in
private theorem blocksHit_selectBlocks (π : V → Option P) (T : Finset P)
    (f : ∀ p : T, {v // π v = some p.val}) : blocksHit π (selectBlocks π T f) = T := by
  ext p
  rw [mem_blocksHit]
  constructor
  · rintro ⟨v, hv, hp⟩
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
    have he : q.val = p := Option.some_injective _ ((f q).property.symm.trans hp)
    exact he ▸ q.property
  · intro hp
    exact ⟨(f ⟨p, hp⟩).val,
      Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩,
      (f ⟨p, hp⟩).property⟩

omit [Fintype V] in
private noncomputable def selectBlocksEquiv (π : V → Option P) (T : Finset P) :
    (∀ p : T, {v // π v = some p.val}) ≃
      {S : Finset V // blocksHit π S = T ∧ S.card = T.card} := by
  let pick (f : ∀ p : T, {v // π v = some p.val}) :
      {S : Finset V // blocksHit π S = T ∧ S.card = T.card} :=
    ⟨selectBlocks π T f, blocksHit_selectBlocks π T f, card_selectBlocks π T f⟩
  refine Equiv.ofBijective pick ⟨?_, ?_⟩
  · intro f g h
    funext p
    apply Subtype.ext
    have hp : (f p).val ∈ selectBlocks π T f :=
      Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, rfl⟩
    rw [show selectBlocks π T f = selectBlocks π T g from congrArg Subtype.val h] at hp
    obtain ⟨q, _, heq⟩ := Finset.mem_image.mp hp
    have hqp : q = p := Subtype.ext (Option.some_injective _
      ((g q).property.symm.trans ((congrArg π heq).trans (f p).property)))
    subst q
    exact heq.symm
  · intro S
    have hS (p : T) := (mem_blocksHit π S.val p.val).mp
      (S.property.1.symm ▸ p.property)
    let f (p : T) : {v // π v = some p.val} :=
      ⟨Classical.choose (hS p), (Classical.choose_spec (hS p)).2⟩
    refine ⟨f, Subtype.ext (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
    · intro v hv
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
      exact (Classical.choose_spec (hS p)).1
    · change S.val.card ≤ (selectBlocks π T f).card
      rw [card_selectBlocks, S.property.2]

theorem resolvingCount_eq_card_sizedFamily (C : Finset V → Prop) [DecidablePred C]
    (k : Nat) : resolvingCount V C k = Fintype.card {S : Finset V // C S ∧ S.card = k} := by
  classical
  rw [Fintype.card_subtype]
  unfold resolvingCount
  congr 1
  ext S
  simp [Finset.mem_powersetCard, and_comm]

/-- At the minimum number of hit blocks, each active block contributes one of its vertices. -/
theorem resolvingCount_min_blocks (π : V → Option P) (C : Finset P → Prop) [DecidablePred C]
    (s k : Nat) (hf : ∀ p, Fintype.card {v // π v = some p} = s)
    (hk : ∀ T, C T → k ≤ T.card) :
    resolvingCount V (fun S => C (blocksHit π S)) k = s ^ k * resolvingCount P C k := by
  classical
  let F := {T : Finset P // C T ∧ T.card = k}
  let E : {S : Finset V // C (blocksHit π S) ∧ S.card = k} ≃
      Σ T : F, {S : Finset V // blocksHit π S = T.val ∧ S.card = T.val.card} :=
    { toFun := fun S => by
        have hlo := hk _ S.property.1
        have hhi := card_blocksHit_le π S.val
        have hc : (blocksHit π S.val).card = k := by rw [S.property.2] at hhi; omega
        exact ⟨⟨blocksHit π S.val, S.property.1, hc⟩, ⟨S.val, rfl, S.property.2.trans hc.symm⟩⟩
      invFun := fun x => ⟨x.2.val, x.2.property.1.symm ▸ x.1.property.1,
        x.2.property.2.trans x.1.property.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨T, hT, hkT⟩, ⟨S, hST, hc⟩⟩
        change blocksHit π S = T at hST
        subst T
        rfl }
  rw [resolvingCount_eq_card_sizedFamily, resolvingCount_eq_card_sizedFamily,
    Fintype.card_congr E, Fintype.card_sigma]
  have hT (T : F) :
      Fintype.card {S : Finset V // blocksHit π S = T.val ∧ S.card = T.val.card} = s ^ k := by
    rw [← Fintype.card_congr (selectBlocksEquiv π T.val), Fintype.card_pi]
    simp only [hf, Finset.prod_const, Finset.card_univ, Fintype.card_coe, T.property.2]
  change ∑ T : F, _ = s ^ k * Fintype.card F
  simp [hT, Nat.mul_comm]

theorem resolvingCount_eq_zero_of_lt_min (C : Finset V → Prop) [DecidablePred C] {j k : Nat}
    (hj : j < k) (hk : ∀ S, C S → k ≤ S.card) : resolvingCount V C j = 0 := by
  unfold resolvingCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  have hmin := hk S (Finset.mem_filter.mp hS).2
  rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2] at hmin
  omega

end Blocks

end ProbMetricDimProof.Hardness
