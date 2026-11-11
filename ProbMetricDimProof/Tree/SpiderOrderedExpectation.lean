import ProbMetricDimProof.Tree.SpiderCoupons
import ProbMetricDimProof.Tree.StarsSpiders
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

/-! # The ordered-leg expectation formula for unbalanced spiders -/

namespace ProbMetricDimProof.Tree

open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {I : Type*} [DecidableEq I]

/-- All ordered tuples of distinct members of `M`, represented by lists. -/
def orderedLegTuples : Nat → Finset I → Finset (List I)
  | 0, _ => {[]}
  | t + 1, M => M.biUnion fun i => (orderedLegTuples t (M.erase i)).image (List.cons i)

/-- Total number of vertex coupons in the still unvisited legs. -/
def legWeight (k : I → Nat) (M : Finset I) : Rat := ∑ i ∈ M, (k i : Rat)

/-- Probability of the indicated order of new legs. -/
def orderedLegProbability (k : I → Nat) : Finset I → List I → Rat
  | _, [] => 1
  | M, i :: xs => (k i : Rat) / legWeight k M * orderedLegProbability k (M.erase i) xs

/-- Probability of this ordered prefix, times the waiting time for the next new leg. -/
def orderedLegContribution (n : Rat) (k : I → Nat) : Finset I → List I → Rat
  | M, [] => n / legWeight k M
  | M, i :: xs => (k i : Rat) / legWeight k M * orderedLegContribution n k (M.erase i) xs

theorem orderedLegContribution_eq (n : Rat) (k : I → Nat) (M : Finset I) (xs : List I) :
    orderedLegContribution n k M xs =
      orderedLegProbability k M xs * n / legWeight k (M \ xs.toFinset) := by
  induction xs generalizing M with
  | nil => simp [orderedLegContribution, orderedLegProbability]
  | cons i xs ih =>
    rw [orderedLegContribution, orderedLegProbability, ih]
    have heq : M.erase i \ xs.toFinset = M \ (i :: xs).toFinset := by ext j; simp; tauto
    rw [heq]
    ring

theorem orderedLegProbability_eq_product (k : I → Nat) (M : Finset I) (xs : List I) :
    orderedLegProbability k M xs =
      ∏ s : Fin xs.length, (k (xs.get s) : Rat) /
        legWeight k (M \ (xs.take s.val).toFinset) := by
  induction xs generalizing M with
  | nil => simp [orderedLegProbability]
  | cons i xs ih =>
    rw [orderedLegProbability, ih]
    simp only [List.length_cons]
    rw [Fin.prod_univ_succ]
    simp only [List.get_cons_zero, Fin.val_zero, List.take_zero, List.toFinset_nil,
      Finset.sdiff_empty]
    congr 1
    apply Finset.prod_congr rfl
    intro s hs
    simp only [List.get_cons_succ', Fin.val_succ, List.take_succ_cons, List.toFinset_cons]
    have heq : M.erase i \ (xs.take s.val).toFinset = M \ insert i (xs.take s.val).toFinset := by
      ext j
      simp
      tauto
    rw [heq]

theorem legWeight_univ_sdiff [Fintype I] (k : I → Nat) (T : Finset I) :
    legWeight k (Finset.univ \ T) = legWeight k Finset.univ - ∑ i ∈ T, (k i : Rat) := by
  exact Finset.sum_sdiff_eq_sub (Finset.subset_univ T)

theorem mem_orderedLegTuples (t : Nat) (M : Finset I) (xs : List I) :
    xs ∈ orderedLegTuples t M ↔ xs.length = t ∧ xs.Nodup ∧ ∀ i ∈ xs, i ∈ M := by
  induction t generalizing M xs with
  | zero => cases xs <;> simp [orderedLegTuples]
  | succ t ih =>
    cases xs with
    | nil => simp [orderedLegTuples]
    | cons i xs =>
      simp only [orderedLegTuples, Finset.mem_biUnion, Finset.mem_image, List.cons.injEq]
      constructor
      · rintro ⟨j, hj, ys, hys, hji, hy⟩
        subst j
        subst ys
        obtain ⟨hlen, hnodup, hmem⟩ := (ih (M.erase i) xs).mp hys
        refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨?_, hnodup⟩, ?_⟩
        · intro hi
          exact (Finset.mem_erase.mp (hmem i hi)).1 rfl
        · intro j hjxs
          rcases List.mem_cons.mp hjxs with rfl | hjxs
          · exact hj
          · exact (Finset.mem_erase.mp (hmem j hjxs)).2
      · rintro ⟨hlen, hnodup, hmem⟩
        refine ⟨i, hmem i (by simp), xs, ?_, rfl, rfl⟩
        apply (ih (M.erase i) xs).mpr
        refine ⟨by simpa using hlen, hnodup.of_cons, ?_⟩
        intro j hj
        refine Finset.mem_erase.mpr ⟨?_, hmem j (by simp [hj])⟩
        intro heq
        subst j
        exact (List.nodup_cons.mp hnodup).1 hj

private theorem orderedHeads_disjoint (t : Nat) (M : Finset I) :
    (M : Set I).PairwiseDisjoint (fun i => (orderedLegTuples t (M.erase i)).image (List.cons i)) := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro xs hxi hxj
  obtain ⟨ys, _, rfl⟩ := Finset.mem_image.mp hxi
  obtain ⟨zs, _, heq⟩ := Finset.mem_image.mp hxj
  exact hij (List.cons.inj heq).1.symm

theorem sum_orderedLegTuples_succ (n : Rat) (k : I → Nat) (t : Nat) (M : Finset I) :
    (∑ xs ∈ orderedLegTuples (t + 1) M, orderedLegContribution n k M xs) =
      ∑ i ∈ M, (k i : Rat) / legWeight k M *
        ∑ xs ∈ orderedLegTuples t (M.erase i), orderedLegContribution n k (M.erase i) xs := by
  rw [orderedLegTuples, Finset.sum_biUnion (orderedHeads_disjoint t M)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_image]
  · simp only [orderedLegContribution, Finset.mul_sum]
  · intro xs hxs ys hys heq
    exact (List.cons.inj heq).2

noncomputable def orderedSpiderValue (n : Rat) (k : I → Nat) (M : Finset I) : Rat :=
  ∑ t ∈ Finset.range (M.card - 1),
    ∑ xs ∈ orderedLegTuples t M, orderedLegContribution n k M xs

theorem orderedSpiderValue_absorbing (n : Rat) (k : I → Nat) (M : Finset I) (h : M.card ≤ 1) :
    orderedSpiderValue n k M = 0 := by
  simp [orderedSpiderValue, show M.card - 1 = 0 by omega]

theorem orderedSpiderValue_step (n : Rat) (k : I → Nat) (M : Finset I) (h : 1 < M.card) :
    orderedSpiderValue n k M = n / legWeight k M +
      ∑ i ∈ M, (k i : Rat) / legWeight k M * orderedSpiderValue n k (M.erase i) := by
  have hcard : M.card - 1 = (M.card - 2) + 1 := by omega
  calc
    _ = n / legWeight k M + ∑ t ∈ Finset.range (M.card - 2),
        ∑ i ∈ M, (k i : Rat) / legWeight k M *
          ∑ xs ∈ orderedLegTuples t (M.erase i), orderedLegContribution n k (M.erase i) xs := by
      unfold orderedSpiderValue
      rw [hcard, Finset.sum_range_succ']
      simp only [orderedLegTuples, Finset.sum_singleton, orderedLegContribution]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      exact sum_orderedLegTuples_succ n k t M
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      unfold orderedSpiderValue
      rw [Finset.card_erase_of_mem hi, show M.card - 1 - 1 = M.card - 2 by omega,
        Finset.mul_sum]

variable [Fintype I]

theorem orderedSpiderValue_uniform_step (k : I → Nat) (hk : ∀ i, 0 < k i)
    (S : Finset (SpiderVertex k)) (h : ¬ SpiderResolving k S) :
    let F := fun T => orderedSpiderValue (Fintype.card (SpiderVertex k) : Rat) k (missingLegs k T)
    F S = 1 + (∑ v : SpiderVertex k, F (insert v S)) / (Fintype.card (SpiderVertex k) : Rat) := by
  let n : Rat := Fintype.card (SpiderVertex k)
  let M := missingLegs k S
  let F : Finset I → Rat := orderedSpiderValue n k
  have hm : 1 < M.card := Nat.not_le.mp h
  have hM : M.Nonempty := Finset.card_pos.mp (by omega)
  have hW : legWeight k M ≠ 0 := ne_of_gt
    (Finset.sum_pos (fun i hi => by exact_mod_cast hk i) hM)
  have hn : n ≠ 0 := by dsimp [n]; exact_mod_cast Fintype.card_ne_zero
  have hncard : n = 1 + ∑ i : I, (k i : Rat) := by
    simp [n, SpiderVertex, Fintype.card_sum, Fintype.card_sigma]
  have hstep := orderedSpiderValue_step n k M hm
  change F M = _ at hstep
  have hsum : (∑ i : I, (k i : Rat) * F (M.erase i)) =
      (∑ i : I, (k i : Rat)) * F M +
        ∑ i ∈ M, (k i : Rat) * (F (M.erase i) - F M) := by
    have hfilter : (Finset.univ : Finset I).filter (fun i => i ∈ M) = M := by ext i; simp
    have hMF : (∑ i ∈ M, (k i : Rat) * (F (M.erase i) - F M)) =
        ∑ i : I, if i ∈ M then (k i : Rat) * (F (M.erase i) - F M) else 0 := by
      rw [← Finset.sum_filter, hfilter]
    rw [hMF, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hiM : i ∈ M
    · simp only [hiM, if_true]
      ring
    · simp [hiM]
  have hsum' : (∑ v : SpiderVertex k,
      orderedSpiderValue n k (missingLegs k (insert v S))) =
      n * F M - legWeight k M * F M + ∑ i ∈ M, (k i : Rat) * F (M.erase i) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [Fintype.sum_unique, missingLegs_insert_leg,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcenter : missingLegs k (insert (Sum.inl (default : Unit)) S) = M := by
      rw [show (default : Unit) = () from Subsingleton.elim _ _]
      exact missingLegs_insert_center k S
    rw [hcenter]
    change F M + ∑ i : I, (k i : Rat) * F (M.erase i) = _
    rw [hsum, hncard]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    unfold legWeight
    ring
  change F M = 1 + _ / n
  rw [hsum']
  simp_rw [div_mul_eq_mul_div] at hstep
  rw [← Finset.sum_div] at hstep
  field_simp [hW] at hstep
  field_simp [hn]
  nlinarith [hstep]

noncomputable def orderedSpiderRecurrence (k : I → Nat) (hk : ∀ i, 0 < k i) :
    BooleanLatticeHittingRecurrence (SpiderResolving k) where
  expectedFrom S := orderedSpiderValue (Fintype.card (SpiderVertex k) : Rat) k (missingLegs k S)
  absorbing_zero S h := orderedSpiderValue_absorbing _ _ _ h
  recurrence S h := by
    have hproper : S.card < Fintype.card (SpiderVertex k) := by
      by_contra hnot
      have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by
        have := Finset.card_le_univ (s := S); omega)
      exact h (hSu.symm ▸ spiderResolving_full k hk)
    apply (uniform_step_iff _ S hproper).mpr
    exact orderedSpiderValue_uniform_step k hk S h

/-- Corollary 4.16(i): sum over all ordered prefixes of at most `ell-2` legs. -/
theorem pdimClosedForm_spider_ordered (k : I → Nat) (hk : ∀ i, 0 < k i) :
    pdimClosedForm (SpiderVertex k) (SpiderResolving k) =
      ∑ t ∈ Finset.range (Fintype.card I - 1),
        ∑ xs ∈ orderedLegTuples t Finset.univ,
          orderedLegProbability k Finset.univ xs * (Fintype.card (SpiderVertex k) : Rat) /
            legWeight k (Finset.univ \ xs.toFinset) := by
  have h := (orderedSpiderRecurrence k hk).expected_empty_eq_pdimClosedForm_all
    (SpiderResolving k) (spiderResolving_upwardClosed k) (spiderResolving_full k hk)
  rw [← h]
  change orderedSpiderValue _ k (missingLegs k ∅) = _
  rw [missingLegs_empty]
  unfold orderedSpiderValue
  simp only [Finset.card_univ, orderedLegContribution_eq]

/-- The displayed product-and-sum expression in Corollary 4.16(i).
The tuple membership theorem ensures that the prefix sets have no repeated legs. -/
theorem pdimClosedForm_spider_ordered_product (k : I → Nat) (hk : ∀ i, 0 < k i) :
    pdimClosedForm (SpiderVertex k) (SpiderResolving k) =
      ∑ t ∈ Finset.range (Fintype.card I - 1),
        ∑ xs ∈ orderedLegTuples t Finset.univ,
          (∏ s : Fin xs.length, (k (xs.get s) : Rat) /
            (legWeight k Finset.univ - ∑ i ∈ (xs.take s.val).toFinset, (k i : Rat))) *
          (Fintype.card (SpiderVertex k) : Rat) /
            (legWeight k Finset.univ - ∑ i ∈ xs.toFinset, (k i : Rat)) := by
  rw [pdimClosedForm_spider_ordered k hk]
  simp only [orderedLegProbability_eq_product, legWeight_univ_sdiff]

namespace Graph

open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The unbalanced ordered-tuple formula for an actual tree with one major vertex. -/
theorem pdimClosedForm_spider_graph_ordered (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) :
    let k := spiderLegSize G hT c hc
    pdimClosedForm V (Resolving G) =
      ∑ t ∈ Finset.range ((treeLeavesFor G).card - 1),
        ∑ xs ∈ orderedLegTuples t Finset.univ,
          (∏ s : Fin xs.length, (k (xs.get s) : Rat) /
            (legWeight k Finset.univ - ∑ i ∈ (xs.take s.val).toFinset, (k i : Rat))) *
          (Fintype.card V : Rat) /
            (legWeight k Finset.univ - ∑ i ∈ xs.toFinset, (k i : Rat)) := by
  dsimp only
  rw [pdimClosedForm_spider_graph_eq G hT c hc,
    pdimClosedForm_spider_ordered_product _ (spiderLegSize_pos G hT c hc)]
  rw [card_spiderLeg_eq_leaves, ← Fintype.card_congr (spiderVertexEquiv G hT c hc)]

theorem edge_pdimClosedForm_spider_graph_ordered (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) :
    pdimClosedForm V (EdgeResolving G) = pdimClosedForm V (Resolving G) := by
  have hn : 3 ≤ Fintype.card V := le_of_lt (hc.1.trans_lt (G.degree_lt_card_verts c))
  exact edge_pdimClosedForm_eq G hT hn

end Graph

end ProbMetricDimProof.Tree
