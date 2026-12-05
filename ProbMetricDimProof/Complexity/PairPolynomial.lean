import ProbMetricDimProof.Complexity.CloneCounting

set_option backward.isDefEq.respectTransparency true

/-! Replacing each coupon by a pair substitutes `2X + X²` in its resolving polynomial. -/

namespace ProbMetricDimProof.Hardness

open Polynomial
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]

omit [Fintype V] [Fintype T] in
theorem card_assembleClones (I : Finset V) (f : I → {U : Finset T // U.Nonempty}) :
    (assembleClones I f).card = ∑ v : I, (f v).val.card := by
  unfold assembleClones
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro v _
    exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)
  · intro u _ v _ huv
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
    have he : u.val = v.val := congrArg Prod.fst (ha.trans hb.symm)
    exact huv (Subtype.ext he)

theorem weighted_cloneSupport_fiber (I : Finset V) (x : Int) :
    (∑ S : {S : Finset (V × T) // cloneSupport S = I}, x ^ S.val.card) =
      (∑ U : {U : Finset T // U.Nonempty}, x ^ U.val.card) ^ I.card := by
  rw [← (cloneSupportEquiv (T := T) I).symm.sum_comp (fun S => x ^ S.val.card)]
  change (∑ f : I → {U : Finset T // U.Nonempty}, x ^ (assembleClones I f).card) = _
  simp_rw [card_assembleClones, ← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun _ : I => fun U : {U : Finset T // U.Nonempty} => x ^ U.val.card)]
  simp

theorem weighted_cloneFilter (C : Finset V → Prop) [DecidablePred C] (x : Int) :
    (∑ S : Finset (V × T), if C (cloneSupport S) then x ^ S.card else 0) =
      ∑ I : Finset V, if C I then
        (∑ U : {U : Finset T // U.Nonempty}, x ^ U.val.card) ^ I.card else 0 := by
  rw [← Fintype.sum_fiberwise (cloneSupport (T := T))
    (fun S => if C (cloneSupport S) then x ^ S.card else 0)]
  apply Finset.sum_congr rfl
  intro I _
  change (∑ S : {S : Finset (V × T) // cloneSupport S = I},
    if C (cloneSupport S.val) then x ^ S.val.card else 0) = _
  have hs (S : {S : Finset (V × T) // cloneSupport S = I}) : cloneSupport S.val = I := S.property
  simp_rw [hs]
  by_cases h : C I <;> simp [h, weighted_cloneSupport_fiber]

theorem nonempty_bool_weight (x : Int) :
    (∑ U : {U : Finset Bool // U.Nonempty}, x ^ U.val.card) = 2 * x + x ^ 2 := by
  rw [← Finset.sum_subtype (Finset.univ.erase (∅ : Finset Bool))
    (by
      intro U
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.ne_empty_iff_nonempty])
    (fun U => x ^ U.card)]
  have hall : (∑ U : Finset Bool, x ^ U.card) = (x + 1) ^ 2 := by
    simpa using Fintype.sum_pow_mul_eq_add_pow Bool x 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ∅)] at hall
  simp only [Finset.card_empty, pow_zero] at hall
  linarith

theorem resolvingPolynomial_pairs (C : Finset V → Prop) [DecidablePred C] :
    resolvingPolynomial (V × Bool) (fun S => C (cloneSupport S)) =
      (resolvingPolynomial V C).comp (2 * X + X ^ 2) := by
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_comp]
  simp only [resolvingPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Finset.powerset_univ, Finset.sum_filter]
  simp only [apply_ite, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
  rw [weighted_cloneFilter]
  simp_rw [nonempty_bool_weight]

theorem resolvingPolynomial_natDegree_le_card (C : Finset V → Prop) [DecidablePred C] :
    (resolvingPolynomial V C).natDegree ≤ Fintype.card V := by
  unfold resolvingPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro S _
  rw [Polynomial.natDegree_X_pow]
  exact Finset.card_le_univ S

end ProbMetricDimProof.Hardness
