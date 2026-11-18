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
  rw [← (Equiv.sigmaFiberEquiv (cloneSupport (V := V) (T := T))).sum_comp
    (fun S => if C (cloneSupport S) then x ^ S.card else 0), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro I _
  have hh : (fun S : {S : Finset (V × T) // cloneSupport S = I} =>
      if C (cloneSupport S.val) then x ^ S.val.card else 0) =
      (fun S : {S : Finset (V × T) // cloneSupport S = I} =>
        if C I then x ^ S.val.card else 0) := by
    funext S
    rw [S.property]
  change (∑ S : {S : Finset (V × T) // cloneSupport S = I},
    if C (cloneSupport S.val) then x ^ S.val.card else 0) = _
  rw [hh]
  by_cases h : C I
  · simp only [h, ite_eq_left]
    exact weighted_cloneSupport_fiber I x
  · simp [h]

theorem nonempty_bool_weight (x : Int) :
    (∑ U : {U : Finset Bool // U.Nonempty}, x ^ U.val.card) = 2 * x + x ^ 2 := by
  let a : {U : Finset Bool // U.Nonempty} := ⟨{false}, by simp⟩
  let b : {U : Finset Bool // U.Nonempty} := ⟨{true}, by simp⟩
  let c : {U : Finset Bool // U.Nonempty} := ⟨{false, true}, by simp⟩
  have h : (Finset.univ : Finset {U : Finset Bool // U.Nonempty}) = {a, b, c} := by
    ext U
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hf : false ∈ U.val
    · by_cases ht : true ∈ U.val
      · right; right; apply Subtype.ext; ext z; cases z <;> simp_all [c]
      · left; apply Subtype.ext; ext z; cases z <;> simp_all [a]
    · right; left; apply Subtype.ext
      have ht : true ∈ U.val := by
        obtain ⟨z, hz⟩ := U.property
        cases z <;> simp_all
      ext z
      cases z <;> simp_all [b]
  change (∑ U ∈ (Finset.univ : Finset {U : Finset Bool // U.Nonempty}), x ^ U.val.card) = _
  rw [h]
  have hab : a ≠ b := by
    intro hh
    have he := Finset.ext_iff.mp (congrArg Subtype.val hh) false
    simp [a, b] at he
  have hac : a ≠ c := by
    intro hh
    have he := Finset.ext_iff.mp (congrArg Subtype.val hh) true
    simp [a, c] at he
  have hbc : b ≠ c := by
    intro hh
    have he := Finset.ext_iff.mp (congrArg Subtype.val hh) false
    simp [b, c] at he
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
  simp [a, b, c]
  ring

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
