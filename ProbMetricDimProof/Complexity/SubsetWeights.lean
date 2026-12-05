import ProbMetricDimProof.Complexity.PairPolynomial
import ProbMetricDimProof.Complexity.ResolvingCounts

set_option backward.isDefEq.respectTransparency false

/-! Subset weights with one factor for each included vertex and each omitted vertex. -/

namespace ProbMetricDimProof.Hardness

open ProbMetricDimProof.Counting
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V W : Type*} [Fintype V] [Fintype W]
variable {R : Type*} [CommSemiring R]

noncomputable def subsetWeight (C : Finset V → Prop) (a b : R) : R :=
  ∑ S : Finset V, if C S then a ^ S.card * b ^ (Fintype.card V - S.card) else 0

theorem subsetWeight_congr {C D : Finset V → Prop} (h : ∀ S, C S ↔ D S) (a b : R) :
    subsetWeight C a b = subsetWeight D a b := by
  unfold subsetWeight
  exact Finset.sum_congr rfl fun S _ => if_congr (h S) rfl rfl

theorem subsetWeight_equiv (e : V ≃ W) (C : Finset V → Prop) (D : Finset W → Prop)
    (h : ∀ S, C S ↔ D (S.map e.toEmbedding)) (a b : R) :
    subsetWeight C a b = subsetWeight D a b := by
  unfold subsetWeight
  rw [← (Equiv.finsetCongr e).sum_comp]
  apply Finset.sum_congr rfl
  intro S _
  rw [Equiv.finsetCongr_apply, Finset.card_map, Fintype.card_congr e]
  exact if_congr (h S) rfl rfl

theorem subsetWeight_sum (C : Finset V → Prop) (D : Finset W → Prop) (a b : R) :
    subsetWeight (fun S => C S.toLeft ∧ D S.toRight) a b =
      subsetWeight C a b * subsetWeight D a b := by
  unfold subsetWeight
  rw [← (Finset.sumEquiv (α := V) (β := W)).toEquiv.symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro Y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Z _
  have he : (Finset.sumEquiv (α := V) (β := W)).toEquiv.symm (Y, Z) = Y.disjSum Z := rfl
  simp only [he, Finset.toLeft_disjSum, Finset.toRight_disjSum,
    Finset.card_disjSum, Fintype.card_sum]
  have hY := Finset.card_le_univ Y
  have hZ := Finset.card_le_univ Z
  rw [show Fintype.card V + Fintype.card W - (Y.card + Z.card) =
    (Fintype.card V - Y.card) + (Fintype.card W - Z.card) by omega]
  by_cases hy : C Y <;> by_cases hz : D Z <;> simp [hy, hz, pow_add]
  ring

@[simp] theorem subsetWeight_all (a b : R) :
    subsetWeight (fun _ : Finset V => True) a b = (a + b) ^ Fintype.card V := by
  simpa only [subsetWeight, ite_true] using Fintype.sum_pow_mul_eq_add_pow V a b

theorem subsetWeight_compl (C : Finset V → Prop) (a b : R) :
    subsetWeight (fun S => ¬ C S) a b + subsetWeight C a b = (a + b) ^ Fintype.card V := by
  rw [← subsetWeight_all (V := V) a b]
  unfold subsetWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : C S <;> simp [h]

theorem subsetWeight_hom {A : Type*} [CommSemiring A] (f : R →+* A) (C : Finset V → Prop) (a b : R) :
    f (subsetWeight C a b) = subsetWeight C (f a) (f b) := by
  unfold subsetWeight
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : C S <;> simp [h]

theorem subsetWeight_one [DecidableEq V] (C : Finset V → Prop) :
    subsetWeight C (1 : ℕ) 1 = resolvingSetTotal V C := by
  unfold subsetWeight resolvingSetTotal
  simp [Finset.sum_boole]

@[simp] theorem subsetWeight_full [DecidableEq V] (a b : R) :
    subsetWeight (fun S : Finset V => S = Finset.univ) a b = a ^ Fintype.card V := by
  unfold subsetWeight
  rw [Finset.sum_eq_single Finset.univ]
  · simp
  · intro S _ hs; simp [hs]
  · simp

theorem subsetWeight_support_full [DecidableEq V] (a b : R) :
    subsetWeight (fun S : Finset (V × Bool) => cloneSupport S = Finset.univ) a b =
      (2 * a * b + a ^ 2) ^ Fintype.card V := by
  simp only [subsetWeight]
  let w (S : Finset (V × Bool)) := a ^ S.card * b ^ (Fintype.card (V × Bool) - S.card)
  have hsum : (∑ S : Finset (V × Bool), if cloneSupport S = Finset.univ then w S else 0) =
      ∑ S : {S : Finset (V × Bool) // cloneSupport S = Finset.univ}, w S.val := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun S : Finset (V × Bool) => cloneSupport S = Finset.univ))
      (by simp) w]
    apply Eq.symm
    convert Finset.sum_filter (s := (Finset.univ : Finset (Finset (V × Bool))))
      (fun S => cloneSupport S = Finset.univ) w using 2
  refine Eq.trans (b := ∑ S : {S : Finset (V × Bool) // cloneSupport S = Finset.univ}, w S.val) ?_ ?_
  · rw [← hsum]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : cloneSupport S = Finset.univ <;> simp [h, w]
  let I : Finset V := Finset.univ
  rw [← (cloneSupportEquiv (T := Bool) I).symm.sum_comp]
  have hf (f : I → {U : Finset Bool // U.Nonempty}) :
      Fintype.card (V × Bool) - (assembleClones I f).card =
        ∑ v : I, (2 - (f v).val.card) := by
    rw [card_assembleClones, Fintype.card_prod, Fintype.card_bool, Finset.sum_tsub_distrib]
    · simp [I]
    · intro v _
      simpa using Finset.card_le_univ (f v).val
  change (∑ f : I → {U : Finset Bool // U.Nonempty},
    a ^ (assembleClones I f).card * b ^ (Fintype.card (V × Bool) - (assembleClones I f).card)) = _
  rw [show (∑ f : I → {U : Finset Bool // U.Nonempty},
    a ^ (assembleClones I f).card * b ^ (Fintype.card (V × Bool) - (assembleClones I f).card)) =
      ∑ f : I → {U : Finset Bool // U.Nonempty}, ∏ v : I,
        a ^ (f v).val.card * b ^ (2 - (f v).val.card) by
    apply Finset.sum_congr rfl
    intro f _
    rw [hf, card_assembleClones, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum]]
  rw [← Fintype.prod_sum (fun _ : I => fun U : {U : Finset Bool // U.Nonempty} =>
    a ^ U.val.card * b ^ (2 - U.val.card))]
  have hsmall : (∑ U : {U : Finset Bool // U.Nonempty}, a ^ U.val.card * b ^ (2 - U.val.card)) =
      2 * a * b + a ^ 2 := by
    rw [← Finset.sum_subtype (Finset.univ.erase (∅ : Finset Bool))
      (by
        intro U
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.ne_empty_iff_nonempty])
      (fun U : Finset Bool => a ^ U.card * b ^ (2 - U.card))]
    have he : Finset.univ.erase (∅ : Finset Bool) = {{false}, {true}, Finset.univ} := by decide
    rw [he, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp
    ring
  simp [hsmall, I]

end ProbMetricDimProof.Hardness
