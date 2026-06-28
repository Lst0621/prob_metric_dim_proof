import ProbMetricDimProof.PDim.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# General closed formula for probabilistic dimension

The theorem in this file is intentionally stated without measure theory.  The
input is any function `expectedFrom` satisfying the one-step absorbing-chain
recurrence on the Boolean lattice.  The conclusion is the coupon-collector
closed form from the paper.

This is the right first formalization target: later, a probabilistic construction
of random draws only has to prove that its expectation satisfies this recurrence.
-/

namespace ProbMetricDimProof

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite telescoping for level recurrences.

If `Y k = T k + Y (k+1)` for `k < n` and `Y n = 0`, then
`Y 0 = T 0 + ... + T (n-1)`.  This is the algebraic skeleton of the
coupon-collector closed formula after the level recurrence has been normalized
by binomial coefficients. -/
theorem finite_telescope (n : Nat) (Y T : Nat -> Rat)
    (hstep : ∀ k, k < n -> Y k = T k + Y (k + 1))
    (hend : Y n = 0) :
    Y 0 = Finset.sum (Finset.range n) (fun k => T k) := by
  induction n generalizing Y T with
  | zero =>
      simpa using hend
  | succ n ih =>
      have h0 : Y 0 = T 0 + Y 1 := hstep 0 (Nat.succ_pos n)
      have hshift : ∀ k, k < n -> Y (k + 1) = T (k + 1) + Y (k + 1 + 1) := by
        intro k hk
        exact hstep (k + 1) (Nat.succ_lt_succ hk)
      have htail : Y 1 = Finset.sum (Finset.range n) (fun k => T (k + 1)) := by
        simpa [Nat.add_assoc] using
          ih (fun k => Y (k + 1)) (fun k => T (k + 1)) hshift hend
      rw [h0, htail, Finset.sum_range_succ']
      rw [add_comm]

theorem choose_ratio {n k : Nat} (hk : k < n) :
    (((k + 1 : Nat) : Rat) / (((n - k : Nat) : Rat))) /
        (((Nat.choose n k : Nat) : Rat)) =
      (1 : Rat) / (((Nat.choose n (k + 1) : Nat) : Rat)) := by
  have hnk_nat : n - k ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hk)
  have hnk : ((n - k : Nat) : Rat) ≠ 0 := by exact_mod_cast hnk_nat
  have hck_nat : Nat.choose n k ≠ 0 := Nat.choose_ne_zero (Nat.le_of_lt hk)
  have hck : ((Nat.choose n k : Nat) : Rat) ≠ 0 := by exact_mod_cast hck_nat
  have hck1_nat : Nat.choose n (k + 1) ≠ 0 := Nat.choose_ne_zero hk
  have hck1 : ((Nat.choose n (k + 1) : Nat) : Rat) ≠ 0 := by exact_mod_cast hck1_nat
  have hident_nat :
      Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := by
    exact Nat.choose_succ_right_eq n k
  have hident :
      ((Nat.choose n (k + 1) * (k + 1) : Nat) : Rat) =
        ((Nat.choose n k * (n - k) : Nat) : Rat) := by
    exact_mod_cast hident_nat
  norm_num [Nat.cast_mul, Nat.cast_add] at hident
  field_simp [hnk, hck, hck1]
  convert hident using 1
  · norm_num [Nat.cast_add, add_comm]
    ring_nf
  · ring_nf

/-- The transient recurrence for the Boolean-lattice marking chain.

If `A S` holds, the process is already absorbed.  If not, one draw is paid, and
then a uniformly chosen new vertex moves from `S` to `insert v S`; repetitions
combine into the rearranged denominator `n - S.card`.
-/
structure BooleanLatticeHittingRecurrence
    (A : Finset V -> Prop) [DecidablePred A] where
  expectedFrom : Finset V -> Rat
  absorbing_zero : ∀ S, A S -> expectedFrom S = 0
  recurrence :
    ∀ S, ¬ A S ->
      expectedFrom S =
        couponWeight (Fintype.card V) S.card +
          (Finset.sum ((Finset.univ : Finset V).filter fun v : V => v ∉ S)
              fun v => expectedFrom (insert v S)) /
            (((Fintype.card V - S.card : Nat) : Rat))

namespace BooleanLatticeHittingRecurrence

variable (A : Finset V -> Prop) [DecidablePred A]
variable (P : BooleanLatticeHittingRecurrence (V := V) A)

/-- Level sum of expected hitting times over non-absorbing `k`-subsets. -/
noncomputable def levelSum (k : Nat) : Rat :=
  Finset.sum (nonResolvingSubsets V A k) fun S => P.expectedFrom S

theorem levelSum_zero (hempty : ¬ A (∅ : Finset V)) :
    P.levelSum A 0 = P.expectedFrom ∅ := by
  unfold levelSum nonResolvingSubsets
  have hset :
      ((Finset.univ : Finset V).powersetCard 0).filter (fun S => ¬ A S) = {∅} := by
    ext S
    constructor
    · intro h
      have hp := (Finset.mem_filter.mp h).1
      have hcard : S.card = 0 := (Finset.mem_powersetCard.mp hp).2
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      simp [hS]
    · intro hSsing
      have hS : S = ∅ := by simpa using hSsing
      subst S
      simp [hempty]
  rw [hset]
  simp

theorem levelSum_card (hfull : A (Finset.univ : Finset V)) :
    P.levelSum A (Fintype.card V) = 0 := by
  unfold levelSum nonResolvingSubsets
  have hset :
      ((Finset.univ : Finset V).powersetCard (Fintype.card V)).filter
          (fun S => ¬ A S) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    have hp := (Finset.mem_filter.mp hS).1
    have hnA := (Finset.mem_filter.mp hS).2
    have hsub : S ⊆ (Finset.univ : Finset V) := (Finset.mem_powersetCard.mp hp).1
    have hcard : S.card = Fintype.card V := (Finset.mem_powersetCard.mp hp).2
    have hSuniv : S = (Finset.univ : Finset V) := by
      apply Finset.eq_of_subset_of_card_le hsub
      simp [hcard]
    exact hnA (by simpa [hSuniv] using hfull)
  rw [hset]
  simp

private theorem successor_sum_eq
    (hA : UpwardClosed A) {k : Nat} :
    (Finset.sum (nonResolvingSubsets V A k) fun S =>
        Finset.sum ((Finset.univ : Finset V).filter fun v : V => v ∉ S) fun v =>
          P.expectedFrom (insert v S)) =
      (((k + 1 : Nat) : Rat) * P.levelSum A (k + 1)) := by
  classical
  let L : Finset (Sigma fun _ : Finset V => V) :=
    (nonResolvingSubsets V A k).sigma fun S =>
      (Finset.univ : Finset V).filter fun v : V => v ∉ S
  let Lgood : Finset (Sigma fun _ : Finset V => V) :=
    L.filter fun x => ¬ A (insert x.2 x.1)
  let R : Finset (Sigma fun _ : Finset V => V) :=
    (nonResolvingSubsets V A (k + 1)).sigma fun T => T
  have hleft :
      (Finset.sum (nonResolvingSubsets V A k) fun S =>
          Finset.sum ((Finset.univ : Finset V).filter fun v : V => v ∉ S) fun v =>
            P.expectedFrom (insert v S)) =
        Finset.sum L fun x => P.expectedFrom (insert x.2 x.1) := by
    dsimp [L]
    rw [Finset.sum_sigma']
  have hdiscard :
      Finset.sum Lgood (fun x => P.expectedFrom (insert x.2 x.1)) =
        Finset.sum L fun x => P.expectedFrom (insert x.2 x.1) := by
    dsimp [Lgood]
    apply Finset.sum_filter_of_ne
    intro x hxL hxne
    by_contra hxA
    exact hxne (P.absorbing_zero (insert x.2 x.1) hxA)
  have hbij :
      Finset.sum Lgood (fun x => P.expectedFrom (insert x.2 x.1)) =
        Finset.sum R fun y => P.expectedFrom y.1 := by
    refine Finset.sum_bij'
      (fun x _hx => ⟨insert x.2 x.1, x.2⟩)
      (fun y _hy => ⟨y.1.erase y.2, y.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxL, hxgood⟩
      rcases Finset.mem_sigma.mp hxL with ⟨hxS, hxv⟩
      have hxSprops : x.1.card = k ∧ ¬ A x.1 := by
        simpa [nonResolvingSubsets] using hxS
      have hcardS : x.1.card = k := by
        exact hxSprops.1
      have hxvnot : x.2 ∉ x.1 := by
        simpa using (Finset.mem_filter.mp hxv).2
      have hcard : (insert x.2 x.1).card = k + 1 := by
        rw [Finset.card_insert_of_notMem hxvnot, hcardS]
      dsimp [R]
      rw [Finset.mem_sigma]
      constructor
      · simp [nonResolvingSubsets, hcard, hxgood]
      · simp
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨hyT, hyv⟩
      have hyTprops : y.1.card = k + 1 ∧ ¬ A y.1 := by
        simpa [nonResolvingSubsets] using hyT
      have hcardT : y.1.card = k + 1 := by
        exact hyTprops.1
      have hnAT : ¬ A y.1 := by
        exact hyTprops.2
      have hcardErase : (y.1.erase y.2).card = k := by
        rw [Finset.card_erase_of_mem hyv, hcardT]
        simp
      have hnAErase : ¬ A (y.1.erase y.2) := by
        intro h
        exact hnAT (hA (Finset.erase_subset _ _) h)
      dsimp [Lgood, L]
      rw [Finset.mem_filter, Finset.mem_sigma]
      constructor
      · constructor
        · simp [nonResolvingSubsets, hcardErase, hnAErase]
        · simp
      · simpa [Finset.insert_erase hyv] using hnAT
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxL, _hxgood⟩
      rcases Finset.mem_sigma.mp hxL with ⟨_hxS, hxv⟩
      have hxvnot : x.2 ∉ x.1 := by
        simpa using (Finset.mem_filter.mp hxv).2
      cases x with
      | mk S v =>
          simp [Finset.erase_insert hxvnot]
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨_hyT, hyv⟩
      cases y with
      | mk T v =>
          simpa using Finset.insert_erase hyv
    · intro x hx
      rfl
  have hright :
      Finset.sum R (fun y => P.expectedFrom y.1) =
        (((k + 1 : Nat) : Rat) * P.levelSum A (k + 1)) := by
    calc
      Finset.sum R (fun y => P.expectedFrom y.1)
          = Finset.sum (nonResolvingSubsets V A (k + 1)) fun T =>
              Finset.sum T fun _v => P.expectedFrom T := by
              dsimp [R]
              rw [Finset.sum_sigma]
      _ = Finset.sum (nonResolvingSubsets V A (k + 1)) fun T =>
              (((k + 1 : Nat) : Rat) * P.expectedFrom T) := by
              apply Finset.sum_congr rfl
              intro T hT
              have hTprops : T.card = k + 1 ∧ ¬ A T := by
                simpa [nonResolvingSubsets] using hT
              have hcardT : T.card = k + 1 := by
                exact hTprops.1
              simp [hcardT, nsmul_eq_mul]
      _ = (((k + 1 : Nat) : Rat) * P.levelSum A (k + 1)) := by
              rw [← Finset.mul_sum]
              rfl
  rw [hleft, ← hdiscard, hbij, hright]

/-- The level-to-level recurrence obtained by summing the pointwise recurrence
over all non-absorbing `k`-sets.

This is the formal version of the paper's equation

`X_k = n/(n-k) N_k + (k+1)/(n-k) X_{k+1}`.
-/
theorem levelSum_recurrence
    (hA : UpwardClosed A) (_hfull : A (Finset.univ : Finset V))
    {k : Nat} (_hk : k < Fintype.card V) :
    P.levelSum A k =
      couponWeight (Fintype.card V) k *
        ((nonResolvingCount V A k : Nat) : Rat) +
      (((k + 1 : Nat) : Rat) /
          (((Fintype.card V - k : Nat) : Rat))) *
        P.levelSum A (k + 1) := by
  classical
  let denom : Rat := ((Fintype.card V - k : Nat) : Rat)
  let inner : Finset V -> Rat := fun S =>
    Finset.sum ((Finset.univ : Finset V).filter fun v : V => v ∉ S) fun v =>
      P.expectedFrom (insert v S)
  have hpoint :
      ∀ S ∈ nonResolvingSubsets V A k,
        P.expectedFrom S =
          couponWeight (Fintype.card V) k + inner S / denom := by
    intro S hS
    have hSprops : S.card = k ∧ ¬ A S := by
      simpa [nonResolvingSubsets] using hS
    simpa [inner, denom, hSprops.1] using P.recurrence S hSprops.2
  have hsucc :
      Finset.sum (nonResolvingSubsets V A k) inner =
        (((k + 1 : Nat) : Rat) * P.levelSum A (k + 1)) := by
    simpa [inner] using successor_sum_eq (P := P) (A := A) hA (k := k)
  calc
    P.levelSum A k
        = Finset.sum (nonResolvingSubsets V A k) fun S =>
            P.expectedFrom S := rfl
    _ = Finset.sum (nonResolvingSubsets V A k) fun S =>
            couponWeight (Fintype.card V) k + inner S / denom := by
          apply Finset.sum_congr rfl
          exact hpoint
    _ = Finset.sum (nonResolvingSubsets V A k) (fun _S =>
            couponWeight (Fintype.card V) k) +
          Finset.sum (nonResolvingSubsets V A k) fun S =>
            inner S / denom := by
          rw [Finset.sum_add_distrib]
    _ = couponWeight (Fintype.card V) k *
          ((nonResolvingCount V A k : Nat) : Rat) +
        (((k + 1 : Nat) : Rat) / denom) * P.levelSum A (k + 1) := by
          dsimp [nonResolvingCount]
          simp only [div_eq_mul_inv]
          rw [← Finset.sum_mul]
          rw [hsucc]
          simp [denom, Finset.sum_const, nsmul_eq_mul]
          ring
    _ = couponWeight (Fintype.card V) k *
          ((nonResolvingCount V A k : Nat) : Rat) +
        (((k + 1 : Nat) : Rat) /
            (((Fintype.card V - k : Nat) : Rat))) *
          P.levelSum A (k + 1) := by
          rfl

/-- General coupon-collector closed formula.

This is the main abstract theorem corresponding to the paper's general pdim
formula.  Once `expectedFrom` is known to satisfy the Boolean-lattice recurrence,
the expected time from the empty set is exactly the weighted count of
non-resolving sets.
-/
theorem expected_empty_eq_pdimClosedForm
    (hA : UpwardClosed A) (hfull : A (Finset.univ : Finset V))
    (hempty : ¬ A (∅ : Finset V)) :
    P.expectedFrom ∅ = pdimClosedForm V A := by
  let n := Fintype.card V
  let X : Nat -> Rat := fun k => P.levelSum A k
  let C : Nat -> Rat := fun k => ((Nat.choose n k : Nat) : Rat)
  let T : Nat -> Rat := fun k =>
    couponWeight n k * ((nonResolvingCount V A k : Nat) : Rat) / C k
  have hstep : ∀ k, k < n -> X k / C k = T k + X (k + 1) / C (k + 1) := by
    intro k hk
    have hrec := P.levelSum_recurrence A hA hfull hk
    dsimp [X, T, C, n]
    rw [hrec]
    have hratio := choose_ratio (n := Fintype.card V) (k := k) hk
    rw [add_div]
    congr 1
    calc
      (↑(k + 1) / ↑(Fintype.card V - k) * P.levelSum A (k + 1)) /
          ↑(Nat.choose (Fintype.card V) k)
          = P.levelSum A (k + 1) *
              ((↑(k + 1) / ↑(Fintype.card V - k)) /
                ↑(Nat.choose (Fintype.card V) k)) := by ring
      _ = P.levelSum A (k + 1) *
              (1 / ↑(Nat.choose (Fintype.card V) (k + 1))) := by rw [hratio]
      _ = P.levelSum A (k + 1) /
              ↑(Nat.choose (Fintype.card V) (k + 1)) := by ring
  have hend : X n / C n = 0 := by
    dsimp [X, C, n]
    rw [P.levelSum_card A hfull]
    simp
  have htelescope := finite_telescope n (fun k => X k / C k) T hstep hend
  dsimp [X, C, T, n] at htelescope
  rw [P.levelSum_zero A hempty] at htelescope
  simpa [pdimClosedForm] using htelescope

end BooleanLatticeHittingRecurrence

end ProbMetricDimProof
