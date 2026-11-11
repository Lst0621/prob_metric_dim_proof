import ProbMetricDimProof.Tree.StandardResolvingPolynomial
import ProbMetricDimProof.Tree.AlmostAllCoupons

/-! # Coupons indexed by the legs of a spider -/

namespace ProbMetricDimProof.Tree

open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A centre and disjoint finite legs, each leg excluding the centre. -/
abbrev SpiderVertex (k : I → Nat) := Unit ⊕ (Sigma fun i => Fin (k i))

/-- Legs not yet visited by the chosen vertices. -/
noncomputable def missingLegs (k : I → Nat) (S : Finset (SpiderVertex k)) : Finset I :=
  Finset.univ.filter fun i => ∀ j : Fin (k i), (Sum.inr ⟨i, j⟩ : SpiderVertex k) ∉ S

/-- Stop as soon as all but at most one leg has been visited. -/
def SpiderResolving (k : I → Nat) (S : Finset (SpiderVertex k)) : Prop :=
  (missingLegs k S).card ≤ 1

@[simp]
theorem missingLegs_empty (k : I → Nat) : missingLegs k ∅ = Finset.univ := by
  ext i
  simp [missingLegs]

@[simp]
theorem missingLegs_insert_center (k : I → Nat) (S : Finset (SpiderVertex k)) :
    missingLegs k (insert (.inl ()) S) = missingLegs k S := by
  ext i
  simp [missingLegs]

@[simp]
theorem missingLegs_insert_leg (k : I → Nat) (S : Finset (SpiderVertex k))
    (i : I) (j : Fin (k i)) :
    missingLegs k (insert (.inr ⟨i, j⟩) S) = (missingLegs k S).erase i := by
  ext t
  simp only [missingLegs, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, not_or, Finset.mem_erase]
  constructor
  · intro h
    refine ⟨?_, fun z => (h z).2⟩
    intro he
    subst t
    exact (h j).1 rfl
  · rintro ⟨hti, h⟩ z
    refine ⟨?_, h z⟩
    intro he
    exact hti (congrArg (fun v : SpiderVertex k =>
      match v with | .inl _ => i | .inr p => p.1) he)

/-- The single-major version of the general terminal-branch vertex model. -/
def spiderStandardEquiv (k : I → Nat) :
    SpiderVertex k ≃ StandardTreeVertex (fun _ : Unit => I) 1 (fun _ => k) where
  toFun
    | .inl _ => .inl 0
    | .inr ⟨i, j⟩ => .inr ⟨(), i, j⟩
  invFun
    | .inl _ => .inl ()
    | .inr ⟨_, i, j⟩ => .inr ⟨i, j⟩
  left_inv x := by cases x with | inl x => cases x; rfl | inr x => cases x; rfl
  right_inv x := by
    cases x with
    | inl x => exact congrArg Sum.inl (Subsingleton.elim (0 : Fin 1) x)
    | inr x => rcases x with ⟨u, i, j⟩; cases u; rfl

theorem missedBranches_spiderStandardEquiv (k : I → Nat) (S : Finset (SpiderVertex k)) :
    missedBranches (S.map (spiderStandardEquiv k).toEmbedding) () = missingLegs k S := by
  have hhit (i : I) : branchHit (S.map (spiderStandardEquiv k).toEmbedding) () i ↔
      ∃ j : Fin (k i), (Sum.inr ⟨i, j⟩ : SpiderVertex k) ∈ S := by
    change (∃ j, (spiderStandardEquiv k) (.inr ⟨i, j⟩) ∈
      S.map (spiderStandardEquiv k).toEmbedding) ↔ _
    simp
  ext i
  simp [missedBranches, missingLegs, hhit]

theorem spiderResolving_iff_standard (k : I → Nat) (S : Finset (SpiderVertex k)) :
    SpiderResolving k S ↔
      allButOneBranchFamily (S.map (spiderStandardEquiv k).toEmbedding) := by
  constructor
  · intro h m
    cases m
    simpa only [SpiderResolving, missedBranches_spiderStandardEquiv] using h
  · intro h
    simpa only [SpiderResolving, missedBranches_spiderStandardEquiv] using h ()

/-- The spider polynomial with arbitrary leg lengths. -/
theorem resolvingPolynomial_spider (k : I → Nat) :
    resolvingPolynomial (SpiderVertex k) (SpiderResolving k) =
      (1 + Polynomial.X) * localTreeFactor k := by
  rw [resolvingPolynomial_equiv (spiderStandardEquiv k) _ _ (spiderResolving_iff_standard k),
    resolvingPolynomial_allButOneBranchFamily]
  simp [standardResolvingPolynomial]

/-- Inserting vertices cannot create a previously visited leg. -/
theorem spiderResolving_upwardClosed (k : I → Nat) : UpwardClosed (SpiderResolving k) := by
  intro S T hST hS
  apply (Finset.card_le_card (show missingLegs k T ⊆ missingLegs k S from ?_)).trans hS
  intro i hi
  simp only [missingLegs, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro j hmem
  exact hi j (hST hmem)

/-- Every leg is visited by the full vertex set when the leg sizes are positive. -/
theorem spiderResolving_full (k : I → Nat) (hk : ∀ i, 0 < k i) :
    SpiderResolving k (Finset.univ : Finset (SpiderVertex k)) := by
  have hempty : missingLegs k Finset.univ = ∅ := by
    ext i
    simp only [missingLegs, Finset.mem_filter, Finset.mem_univ, not_true_eq_false,
      forall_const, true_and, Finset.notMem_empty, iff_false, not_forall, not_false_eq_true]
    exact ⟨⟨0, hk i⟩, trivial⟩
  simp [SpiderResolving, hempty]

/-- A balanced spider's remaining value depends only on its missed-leg count. -/
noncomputable def balancedSpiderValue (b : I → Nat) (k : Nat)
    (S : Finset (SpiderVertex b)) : Rat :=
  if (missingLegs b S).card = 0 then 0 else
    (Fintype.card (SpiderVertex b) : Rat) / (k : Rat) * (harmonic (missingLegs b S).card - 1)

theorem balancedSpiderValue_absorbing (b : I → Nat) (k : Nat)
    (S : Finset (SpiderVertex b)) (h : SpiderResolving b S) :
    balancedSpiderValue b k S = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
  · simp [balancedSpiderValue, h]
  · simp [balancedSpiderValue, h, harmonic_succ]

theorem balancedSpiderValue_uniform_step (b : I → Nat) (k : Nat) (hk : 0 < k)
    (hb : ∀ i, b i = k) (S : Finset (SpiderVertex b)) (h : ¬ SpiderResolving b S) :
    balancedSpiderValue b k S = 1 +
      (∑ v : SpiderVertex b, balancedSpiderValue b k (insert v S)) /
        (Fintype.card (SpiderVertex b) : Rat) := by
  have hm : 1 < (missingLegs b S).card := Nat.not_le.mp h
  have hle := Finset.card_le_univ (s := missingLegs b S)
  have hncard : Fintype.card (SpiderVertex b) = 1 + Fintype.card I * k := by
    simp [SpiderVertex, Fintype.card_sum, Fintype.card_sigma, hb, Nat.mul_comm]
  have hn : (Fintype.card (SpiderVertex b) : Rat) ≠ 0 := by rw [hncard]; positivity
  have hkRat : (k : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hmRat : ((missingLegs b S).card : Rat) ≠ 0 := by exact_mod_cast (by omega : (missingLegs b S).card ≠ 0)
  have hterm (i : I) (j : Fin (b i)) : balancedSpiderValue b k (insert (.inr ⟨i, j⟩) S) =
      if i ∈ missingLegs b S then
        (Fintype.card (SpiderVertex b) : Rat) / (k : Rat) * (harmonic ((missingLegs b S).card - 1) - 1)
      else balancedSpiderValue b k S := by
    unfold balancedSpiderValue
    rw [missingLegs_insert_leg]
    by_cases hi : i ∈ missingLegs b S
    · simp [hi, Finset.card_erase_of_mem hi, show (missingLegs b S).card - 1 ≠ 0 by omega]
    · simp [hi]
  have hsum : (∑ v : SpiderVertex b, balancedSpiderValue b k (insert v S)) =
      balancedSpiderValue b k S + (k : Rat) *
        (((missingLegs b S).card : Rat) *
          ((Fintype.card (SpiderVertex b) : Rat) / (k : Rat) * (harmonic ((missingLegs b S).card - 1) - 1)) +
          ((Fintype.card I - (missingLegs b S).card : Nat) : Rat) * balancedSpiderValue b k S) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    have hcenter : balancedSpiderValue b k (insert (.inl ()) S) = balancedSpiderValue b k S := by
      simp [balancedSpiderValue]
    simp only [Fintype.sum_unique, hcenter]
    change _ + _ = _
    congr 1
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hb]
    rw [← Finset.mul_sum, Finset.sum_ite]
    have hy : (Finset.univ : Finset I).filter (fun i => i ∈ missingLegs b S) = missingLegs b S := by ext i; simp
    have hn' : (Finset.univ : Finset I).filter (fun i => i ∉ missingLegs b S) =
        (Finset.univ : Finset I) \ missingLegs b S := by ext i; simp
    rw [hy, hn']
    simp [Finset.card_sdiff_of_subset (Finset.subset_univ (missingLegs b S))]
  have hrec : harmonic (missingLegs b S).card = harmonic ((missingLegs b S).card - 1) +
      (((missingLegs b S).card : Rat))⁻¹ := by
    simpa [Nat.sub_add_cancel (show 1 ≤ (missingLegs b S).card by omega)] using
      harmonic_succ ((missingLegs b S).card - 1)
  rw [hsum]
  simp only [balancedSpiderValue, if_neg (show (missingLegs b S).card ≠ 0 by omega)]
  rw [Nat.cast_sub hle, hrec]
  have hnc : (Fintype.card (SpiderVertex b) : Rat) = 1 + (Fintype.card I : Rat) * k := by exact_mod_cast hncard
  field_simp [hn, hkRat, hmRat]
  rw [hnc]
  ring

noncomputable def balancedSpiderRecurrence (b : I → Nat) (k : Nat) (hk : 0 < k)
    (hb : ∀ i, b i = k) : BooleanLatticeHittingRecurrence (SpiderResolving b) where
  expectedFrom := balancedSpiderValue b k
  absorbing_zero := balancedSpiderValue_absorbing b k
  recurrence := by
    intro S h
    have hproper : S.card < Fintype.card (SpiderVertex b) := by
      have hle := Finset.card_le_univ (s := S)
      by_contra hnlt
      have hS : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
      exact h (hS.symm ▸ spiderResolving_full b (fun i => by rw [hb i]; exact hk))
    exact (uniform_step_iff (balancedSpiderValue b k) S hproper).mpr
      (balancedSpiderValue_uniform_step b k hk hb S h)

/-- Corollary 4.16(ii), the balanced spider coupon value. -/
theorem pdimClosedForm_balanced_spider (b : I → Nat) (k : Nat) (hk : 0 < k)
    (hb : ∀ i, b i = k) (hI : 1 ≤ Fintype.card I) :
    pdimClosedForm (SpiderVertex b) (SpiderResolving b) =
      (Fintype.card (SpiderVertex b) : Rat) / k * (harmonic (Fintype.card I) - 1) := by
  have h := (balancedSpiderRecurrence b k hk hb).expected_empty_eq_pdimClosedForm_all
    (SpiderResolving b) (spiderResolving_upwardClosed b)
    (spiderResolving_full b (fun i => by rw [hb i]; exact hk))
  simpa [balancedSpiderRecurrence, balancedSpiderValue, show Fintype.card I ≠ 0 by omega] using h.symm

/-- The product factor for equal leg lengths. -/
theorem localTreeFactor_balanced (b : I → Nat) (k : Nat) (hb : ∀ i, b i = k) :
    localTreeFactor b = (branchPoly k) ^ Fintype.card I +
      (Fintype.card I : Polynomial Int) * (branchPoly k) ^ (Fintype.card I - 1) := by
  simp [localTreeFactor, localTreeFactorOn, branchProdOn, hb, nsmul_eq_mul]

end ProbMetricDimProof.Tree
