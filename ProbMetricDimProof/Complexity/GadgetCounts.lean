import ProbMetricDimProof.Complexity.ForkMixedProfile

set_option backward.isDefEq.respectTransparency false

/-!
# Counting the resolving sets of the gadgets

When a family depends only on which blocks of a common size `s` a set meets, the sets are counted by
choosing the idle vertices freely and a nonempty part of every block met:
`2^idle · Σ_T [B T] (2^s - 1)^{|T|}`. For the three gadgets this gives a constant times the
*cover weight* `Σ_U [U admissible] 3^{|U|}` of the edge list, because a pair is met in `3` ways.
-/

namespace ProbMetricDimProof.Hardness

open ProbMetricDimProof.Graph
open scoped BigOperators

/-! ### Abstract counts -/

section Abstract

theorem card_filter_toRight {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Q : Finset Y → Prop) [DecidablePred Q] :
    ((Finset.univ : Finset (Finset (X ⊕ Y))).filter fun S => Q S.toRight).card =
      2 ^ Fintype.card X * ((Finset.univ : Finset (Finset Y)).filter Q).card := by
  have h : ((Finset.univ : Finset (Finset (X ⊕ Y))).filter fun S => Q S.toRight).map
      Finset.sumEquiv.toEquiv.toEmbedding =
        (Finset.univ : Finset (Finset X)) ×ˢ ((Finset.univ : Finset (Finset Y)).filter Q) := by
    ext ⟨A, B⟩
    simp [Finset.mem_map_equiv]
  rw [← Finset.card_map, h, Finset.card_product, Finset.card_univ, Fintype.card_finset]

theorem card_nonempty_finset (T : Type*) [Fintype T] [DecidableEq T] :
    Fintype.card {U : Finset T // U.Nonempty} = 2 ^ Fintype.card T - 1 := by
  have h : Fintype.card {U : Finset T // U.Nonempty} = Fintype.card {U : Finset T // ¬ U = ∅} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun U => Finset.nonempty_iff_ne_empty)
  rw [h, Fintype.card_subtype_compl, Fintype.card_finset, Fintype.card_subtype_eq]

theorem card_filter_cloneSupport {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [DecidableEq T] (C : Finset V → Prop) [DecidablePred C] :
    ((Finset.univ : Finset (Finset (V × T))).filter fun S => C (cloneSupport S)).card =
      ∑ I : Finset V, if C I then (2 ^ Fintype.card T - 1) ^ I.card else 0 := by
  classical
  have h := weighted_cloneFilter (V := V) (T := T) C 1
  simp only [one_pow, Finset.sum_const, Finset.card_univ, card_nonempty_finset, nsmul_eq_mul,
    mul_one] at h
  have hcount : (((Finset.univ : Finset (Finset (V × T))).filter fun S => C (cloneSupport S)).card :
      Int) = ∑ S : Finset (V × T), if C (cloneSupport S) then (1 : Int) else 0 := by
    rw [Finset.sum_boole]
  have key : (((Finset.univ : Finset (Finset (V × T))).filter fun S => C (cloneSupport S)).card :
      Int) = ((∑ I : Finset V, if C I then (2 ^ Fintype.card T - 1) ^ I.card else 0 : Nat) : Int) := by
    rw [hcount, h]
    push_cast
    apply Finset.sum_congr rfl
    intro I _
    split_ifs
    · rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    · rfl
  exact_mod_cast key

theorem sum_requireLeft (m : Nat) {Q : Type*} [Fintype Q] [DecidableEq Q]
    (C : Finset Q → Prop) [DecidablePred C] (w : Nat) :
    (∑ T : Finset (Fin m ⊕ Q), if requireLeft m C T then w ^ T.card else 0) =
      w ^ m * ∑ U : Finset Q, if C U then w ^ U.card else 0 := by
  classical
  rw [← (Finset.sumEquiv (α := Fin m) (β := Q)).toEquiv.symm.sum_comp, Fintype.sum_prod_type]
  have hinner (A : Finset (Fin m)) :
      (∑ U : Finset Q, if requireLeft m C
          ((Finset.sumEquiv (α := Fin m) (β := Q)).toEquiv.symm (A, U)) then
          w ^ ((Finset.sumEquiv (α := Fin m) (β := Q)).toEquiv.symm (A, U)).card else 0) =
        if A = Finset.univ then w ^ m * ∑ U : Finset Q, if C U then w ^ U.card else 0 else 0 := by
    have hreq (U : Finset Q) : requireLeft m C (Finset.disjSum A U) ↔ A = Finset.univ ∧ C U := by
      simp only [requireLeft, Finset.inl_mem_disjSum, Finset.toRight_disjSum]
      rw [Finset.eq_univ_iff_forall]
    split_ifs with hA
    · subst hA
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro U _
      change (if requireLeft m C (Finset.disjSum _ U) then
        w ^ (Finset.disjSum _ U).card else 0) = _
      rw [if_congr (hreq U) rfl rfl, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin,
        pow_add]
      simp
    · apply Finset.sum_eq_zero
      intro U _
      change (if requireLeft m C (Finset.disjSum A U) then
        w ^ (Finset.disjSum A U).card else 0) = 0
      simp [hreq, hA]
  simp_rw [hinner]
  simp

/-- Families that depend only on the blocks met, all blocks of size `s`. -/
theorem card_filter_blocksHit {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    [DecidableEq P] (π : V → Option P) (s : Nat)
    (hfiber : ∀ p, ((Finset.univ : Finset V).filter fun v => π v = some p).card = s)
    (B : Finset P → Prop) [DecidablePred B] :
    ((Finset.univ : Finset (Finset V)).filter fun S => B (blocksHit π S)).card =
      2 ^ ((Finset.univ : Finset V).filter fun v => π v = none).card *
        ∑ I : Finset P, if B I then (2 ^ s - 1) ^ I.card else 0 := by
  classical
  have hcard (p : P) : Fintype.card {v // π v = some p} = s := by
    rw [Fintype.card_subtype]
    exact hfiber p
  let f (p : P) : Fin s ≃ {v // π v = some p} := (Fintype.equivFinOfCardEq (hcard p)).symm
  let g : {v // π v = none} ⊕ (P × Fin s) → V
    | .inl v => v.1
    | .inr (p, i) => (f p i).1
  have hg : Function.Injective g := by
    rintro (v | ⟨p, i⟩) (w | ⟨q, j⟩) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have h1 := v.2
      have h2 := (f q j).2
      simp only [g] at h
      rw [h] at h1
      rw [h1] at h2
      exact absurd h2 (by simp)
    · have h1 := (f p i).2
      have h2 := w.2
      simp only [g] at h
      rw [h] at h1
      rw [h1] at h2
      exact absurd h2.symm (by simp)
    · simp only [g] at h
      have hpq : p = q := by
        have h1 := (f p i).2
        have h2 := (f q j).2
        rw [h] at h1
        exact Option.some_injective _ (h1.symm.trans h2)
      subst hpq
      have hij : i = j := (f p).injective (Subtype.ext h)
      rw [hij]
  have hcardV : Fintype.card ({v // π v = none} ⊕ (P × Fin s)) = Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype,
      ← card_unblocked_add π s hfiber, Nat.mul_comm]
  let e : {v // π v = none} ⊕ (P × Fin s) ≃ V :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, hcardV⟩)
  have he (x : {v // π v = none} ⊕ (P × Fin s)) : e x = g x := rfl
  -- The blocks met by `S` are the support of the block part of its preimage.
  have hblocks (S : Finset V) : blocksHit π S = cloneSupport (S.map e.symm.toEmbedding).toRight := by
    ext p
    rw [mem_blocksHit, mem_cloneSupport]
    constructor
    · rintro ⟨v, hv, hvp⟩
      refine ⟨(f p).symm ⟨v, hvp⟩, ?_⟩
      rw [mem_cloneFiber, Finset.mem_toRight, Finset.mem_map_equiv, Equiv.symm_symm, he]
      simpa only [g, Equiv.apply_symm_apply] using hv
    · rintro ⟨i, hi⟩
      rw [mem_cloneFiber, Finset.mem_toRight, Finset.mem_map_equiv, Equiv.symm_symm, he] at hi
      exact ⟨_, hi, (f p i).2⟩
  have hmap : ((Finset.univ : Finset (Finset V)).filter fun S => B (blocksHit π S)).map
      (Equiv.finsetCongr e.symm).toEmbedding =
        (Finset.univ : Finset (Finset ({v // π v = none} ⊕ (P × Fin s)))).filter
          fun S' => B (cloneSupport S'.toRight) := by
    ext S'
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.finsetCongr_symm, Equiv.symm_symm]
    rw [hblocks]
    simp [Equiv.finsetCongr_apply, Finset.map_map]
  rw [← Finset.card_map, hmap, card_filter_toRight
      (fun U : Finset (P × Fin s) => B (cloneSupport U)),
    card_filter_cloneSupport, Fintype.card_fin, Fintype.card_subtype]

end Abstract

/-! ### The cover weight -/

section CoverWeight

variable {α ε : Type*} [Fintype α] [Fintype ε]

open Classical in
/-- `Σ_U [U admissible] 3^{|U|}`: each admissible set weighted by the ways to meet its pairs. -/
noncomputable def coverWeight (D : EdgeList α ε) : Nat :=
  ∑ U : Finset (α ⊕ ε), if coverConstraint D U then 3 ^ U.card else 0

theorem coverWeight_eq [DecidableEq α] [DecidableEq ε] (D : EdgeList α ε) :
    coverWeight D = ∑ U : Finset (α ⊕ ε), if coverConstraint D U then 3 ^ U.card else 0 := by
  unfold coverWeight
  exact Finset.sum_congr rfl fun U _ => by split_ifs <;> rfl

end CoverWeight

variable {α ε : Type*} [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε]

/-! ### The hub gadget -/

omit [DecidableEq α] [DecidableEq ε] in
theorem pairOf_none_card {m : Nat} :
    ((Finset.univ : Finset (GadgetVertex α ε m)).filter fun v => pairOf v = none).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨none, ?_⟩
  ext v
  rcases v with _ | v <;> simp [pairOf]

open Classical in
/-- **Resolving sets of the hub gadget**: `2 · 3^m · coverWeight D`. -/
theorem card_resolving_gadget {m : Nat} (D : EdgeList α ε) (c : LandmarkCode α ε m) :
    ((Finset.univ : Finset (Finset (GadgetVertex α ε m))).filter
      (vertexSystem (gadgetGraph D c)).Resolving).card = 2 * 3 ^ m * coverWeight D := by
  classical
  have hfilter : (Finset.univ : Finset (Finset (GadgetVertex α ε m))).filter
      (vertexSystem (gadgetGraph D c)).Resolving =
        (Finset.univ : Finset (Finset (GadgetVertex α ε m))).filter
          fun S => requireLeft m (coverConstraint D) (blocksHit pairOf S) :=
    Finset.filter_congr (fun S _ => gadget_resolving_iff D c S)
  rw [hfilter, card_filter_blocksHit pairOf 2 card_pairOf_fiber, pairOf_none_card]
  have hreq := sum_requireLeft m (coverConstraint D) 3
  simp only [show (2 ^ 2 - 1 : Nat) = 3 by norm_num]
  rw [coverWeight_eq, pow_one, Nat.mul_assoc]
  congr 1

/-! ### The fork gadget -/

section Fork

omit [DecidableEq α] [DecidableEq ε]

attribute [local instance] Classical.propDecidable

variable {m : Nat}

theorem forkCouponOf_none_card :
    ((Finset.univ : Finset (ForkVertex α ε m)).filter fun v => forkCouponOf v = none).card =
      Fintype.card (ForkCoordinate α ε m) + Fintype.card ε + 1 := by
  have h := card_unblocked_add (forkCouponOf (α := α) (ε := ε) (m := m)) 2 forkCoupon_fiber_card
  have hv := card_forkVertex (α := α) (ε := ε) (m := m)
  have hc := card_forkCoordinate (α := α) (ε := ε) (m := m)
  simp only [ForkCoupon, Fintype.card_sum, Fintype.card_fin] at h
  omega

theorem forkMixedCouponOf_none_card :
    ((Finset.univ : Finset (ForkVertex α ε m)).filter fun v => forkMixedCouponOf v = none).card =
      Fintype.card (ForkCoordinate α ε m) + Fintype.card ε + 1 := by
  have h := card_unblocked_add (forkMixedCouponOf (α := α) (ε := ε) (m := m)) 1
    forkMixedCoupon_fiber_card
  have hv := card_forkVertex (α := α) (ε := ε) (m := m)
  have hc := card_forkCoordinate (α := α) (ε := ε) (m := m)
  simp only [ForkMixedCoupon, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool] at h
  omega

/-- **Edge resolving sets of the fork gadget.** -/
theorem card_edgeResolving_fork (D : EdgeList α ε) :
    ((Finset.univ : Finset (Finset (ForkVertex α ε m))).filter
      (edgeSystem (forkGraph D m)).Resolving).card =
        2 ^ (Fintype.card (ForkCoordinate α ε m) + Fintype.card ε + 1) *
          3 ^ Fintype.card (ForkCoordinate α ε m) * coverWeight D := by
  have hfilter : (Finset.univ : Finset (Finset (ForkVertex α ε m))).filter
      (edgeSystem (forkGraph D m)).Resolving =
        (Finset.univ : Finset (Finset (ForkVertex α ε m))).filter
          fun S => requireLeft (Fintype.card (ForkCoordinate α ε m)) (coverConstraint D)
            (blocksHit forkCouponOf S) :=
    Finset.filter_congr (fun S _ => (fork_edge_resolving_iff D S).trans (fork_required_iff D S).symm)
  rw [hfilter, card_filter_blocksHit forkCouponOf 2 forkCoupon_fiber_card, forkCouponOf_none_card]
  have hreq := sum_requireLeft (Fintype.card (ForkCoordinate α ε m)) (coverConstraint D) 3
  simp only [show (2 ^ 2 - 1 : Nat) = 3 by norm_num]
  rw [coverWeight, Nat.mul_assoc]
  congr 1

/-- **Mixed resolving sets of the fork gadget.** -/
theorem card_mixedResolving_fork (D : EdgeList α ε) :
    ((Finset.univ : Finset (Finset (ForkVertex α ε m))).filter
      (mixedSystem (forkGraph D m)).Resolving).card =
        2 ^ (Fintype.card (ForkCoordinate α ε m) + Fintype.card ε + 1) * coverWeight D := by
  have hfilter : (Finset.univ : Finset (Finset (ForkVertex α ε m))).filter
      (mixedSystem (forkGraph D m)).Resolving =
        (Finset.univ : Finset (Finset (ForkVertex α ε m))).filter
          fun S => requireLeft (Fintype.card (ForkCoordinate α ε m × Bool)) (forkMixedFreeFamily D)
            (blocksHit forkMixedCouponOf S) :=
    Finset.filter_congr
      (fun S _ => (fork_mixed_resolving_iff D S).trans (fork_mixed_required_iff D S).symm)
  rw [hfilter, card_filter_blocksHit forkMixedCouponOf 1 forkMixedCoupon_fiber_card,
    forkMixedCouponOf_none_card]
  congr 1
  have hreq := sum_requireLeft (Fintype.card (ForkCoordinate α ε m × Bool))
    (forkMixedFreeFamily D) 1
  have hfree := card_filter_cloneSupport (V := α ⊕ ε) (T := Bool) (coverConstraint D)
  simp only [one_pow, one_mul, Fintype.card_bool] at hreq hfree
  simp only [show (2 ^ 1 - 1 : Nat) = 1 from rfl, one_pow]
  calc
    _ = ∑ U : Finset ((α ⊕ ε) × Bool), if forkMixedFreeFamily D U then 1 else 0 := hreq
    _ = ((Finset.univ : Finset (Finset ((α ⊕ ε) × Bool))).filter
          fun U => coverConstraint D (cloneSupport U)).card := by
      rw [Finset.sum_boole, Nat.cast_id]
      exact congrArg Finset.card (Finset.filter_congr fun U _ => Iff.rfl)
    _ = ∑ I : Finset (α ⊕ ε), if coverConstraint D I then (2 ^ 2 - 1) ^ I.card else 0 := hfree
    _ = coverWeight D := by
      rw [coverWeight]
      exact Finset.sum_congr rfl fun U _ => by split_ifs <;> rfl

end Fork

end ProbMetricDimProof.Hardness
