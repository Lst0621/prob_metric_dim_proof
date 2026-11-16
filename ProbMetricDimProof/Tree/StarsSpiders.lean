import ProbMetricDimProof.Tree.Extremal
import ProbMetricDimProof.Tree.SpiderCoupons

/-!
# Stars and spiders in actual trees

A spider is intrinsically a tree with a unique major vertex. Its terminal
branches give a constructed vertex equivalence to one centre and its legs;
no resolving-family or counting assumptions are supplied by the caller.
-/

namespace ProbMetricDimProof.Tree.Graph

open SimpleGraph
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The usual intrinsic characterization of a spider's centre. -/
def IsSpiderCenter (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) : Prop :=
  IsMajor G c ∧ ∀ m, IsMajor G m → m = c

omit [DecidableEq V] in
theorem terminalLeafFor_spiderCenter_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {c l : V} (hc : IsSpiderCenter G c) : IsTerminalLeafFor G c l ↔ IsLeaf G l := by
  refine ⟨And.left, fun hl => ⟨hl, hc.1, ?_, ?_⟩⟩
  · intro he
    have hm := hc.1
    change 3 ≤ G.degree c at hm
    change G.degree l = 1 at hl
    subst l
    omega
  · intro m hm hmc
    exact False.elim (hmc (hc.2 m hm))

/-- The unique major of a spider is exterior. -/
noncomputable def spiderCenter (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) : CanonicalMajor G := by
  have hn : 3 < Fintype.card V := hc.1.trans_lt (G.degree_lt_card_verts c)
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨c, hc.1, ?_⟩
  obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
  exact ⟨l, (terminalLeafFor_spiderCenter_iff G hc).mpr hl⟩

omit [DecidableEq V] in
@[simp]
theorem spiderCenter_val (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) : (spiderCenter G hT c hc).val = c := by
  unfold spiderCenter
  rfl

abbrev SpiderLeg (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) :=
  CanonicalBranch G (spiderCenter G hT c hc)

noncomputable def spiderLegSize (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c)
    (l : SpiderLeg G hT c hc) : Nat :=
  canonicalBranchSize G (spiderCenter G hT c hc) l

omit [DecidableEq V] in
/-- Each leg has a terminal leaf and hence a positive number of vertices. -/
theorem spiderLegSize_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) (l : SpiderLeg G hT c hc) :
    0 < spiderLegSize G hT c hc l := by
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨l.val, l.property, by simp [OnGeodesic], l.property.2.2.1.symm⟩⟩

/-- Forgetting the singleton major index gives the actual spider partition. -/
def spiderDecompositionMap (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) :
    Unit ⊕ (Sigma fun l : SpiderLeg G hT c hc =>
      CanonicalBranchVertex G (spiderCenter G hT c hc) l) → V
  | .inl _ => c
  | .inr p => p.2.val

theorem spiderDecompositionMap_bijective (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) :
    Function.Bijective (spiderDecompositionMap G hT c hc) := by
  constructor
  · intro p q he
    cases p with
    | inl u =>
      cases q with
      | inl v => exact congrArg Sum.inl (Subsingleton.elim _ _)
      | inr q =>
        change c = q.2.val at he
        exact False.elim (q.2.property.2.2 (by simpa only [spiderCenter_val] using he.symm))
    | inr p =>
      cases q with
      | inl v =>
        change p.2.val = c at he
        exact False.elim (p.2.property.2.2 (by simpa only [spiderCenter_val] using he))
      | inr q =>
        rcases p with ⟨l, x⟩
        rcases q with ⟨k, y⟩
        change x.val = y.val at he
        have hlk : l = k := Subtype.ext
          (terminalBranchVertex_unique G hT x.property (he.symm ▸ y.property)).2
        subst k
        have hxy : x = y := Subtype.ext he
        subst y
        rfl
  · intro x
    by_cases he : x = c
    · exact ⟨.inl (), he.symm⟩
    · obtain ⟨l, hl, hgeo⟩ := exists_leaf_beyond G hT he
      have hterm : IsTerminalLeafFor G c l := (terminalLeafFor_spiderCenter_iff G hc).mpr hl
      let l' : SpiderLeg G hT c hc := ⟨l, by simpa using hterm⟩
      exact ⟨.inr ⟨l', ⟨x, by exact ⟨l'.property, by simpa using hgeo, by simpa using he⟩⟩⟩, rfl⟩

/-- The vertex partition of a spider, constructed from the graph. -/
noncomputable def spiderVertexEquiv (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) :
    V ≃ SpiderVertex (spiderLegSize G hT c hc) :=
  (Equiv.ofBijective (spiderDecompositionMap G hT c hc)
    (spiderDecompositionMap_bijective G hT c hc)).symm.trans
      (Equiv.sumCongr (Equiv.refl Unit)
        (Equiv.sigmaCongrRight fun l => Fintype.equivFin
          (CanonicalBranchVertex G (spiderCenter G hT c hc) l)))

@[simp]
theorem spiderVertexEquiv_symm_leg (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c)
    (l : SpiderLeg G hT c hc) (j : Fin (spiderLegSize G hT c hc l)) :
    (spiderVertexEquiv G hT c hc).symm (.inr ⟨l, j⟩) =
      ((Fintype.equivFin (CanonicalBranchVertex G (spiderCenter G hT c hc) l)).symm j).val := rfl

/-- Leg visits correspond to terminal-branch hits in the actual tree. -/
theorem spider_legHit_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) (S : Finset V)
    (l : SpiderLeg G hT c hc) :
    (∃ j : Fin (spiderLegSize G hT c hc l), (.inr ⟨l, j⟩ : SpiderVertex (spiderLegSize G hT c hc)) ∈
      S.map (spiderVertexEquiv G hT c hc).toEmbedding) ↔ HitsTerminalBranch G S c l.val := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hj
    have hxe : x = (spiderVertexEquiv G hT c hc).symm (.inr ⟨l, j⟩) := by
      simpa using congrArg (spiderVertexEquiv G hT c hc).symm he
    refine ⟨x, hx, ?_⟩
    rw [hxe, spiderVertexEquiv_symm_leg]
    simpa using ((Fintype.equivFin (CanonicalBranchVertex G (spiderCenter G hT c hc) l)).symm j).property
  · rintro ⟨x, hx, hbranch⟩
    let j := Fintype.equivFin (CanonicalBranchVertex G (spiderCenter G hT c hc) l)
      ⟨x, by simpa using hbranch⟩
    refine ⟨j, Finset.mem_map.mpr ⟨x, hx, ?_⟩⟩
    apply (spiderVertexEquiv G hT c hc).symm.injective
    simp [j]

theorem spider_missingLegs_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) (S : Finset V) :
    (missingLegs (spiderLegSize G hT c hc) (S.map (spiderVertexEquiv G hT c hc).toEmbedding)).card =
      (missedTerminalLeaves G S c).card := by
  apply Finset.card_bij (fun l _ => l.val)
  · intro l hl
    have hmiss : ¬ ∃ j : Fin (spiderLegSize G hT c hc l),
        (.inr ⟨l, j⟩ : SpiderVertex (spiderLegSize G hT c hc)) ∈
          S.map (spiderVertexEquiv G hT c hc).toEmbedding := by
      simpa [missingLegs] using hl
    refine (mem_missedTerminalLeaves G).mpr ⟨by simpa using l.property, ?_⟩
    exact fun h => hmiss ((spider_legHit_iff G hT c hc S l).mpr h)
  · intro l _ k _ he
    exact Subtype.ext he
  · intro l hl
    have ht := (mem_missedTerminalLeaves G).mp hl
    let l' : SpiderLeg G hT c hc := ⟨l, by simpa using ht.1⟩
    refine ⟨l', ?_, rfl⟩
    simp only [missingLegs, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    exact ht.2 ((spider_legHit_iff G hT c hc S l').mp ⟨j, hj⟩)

/-- A spider's standard resolving family is the all-but-one-leg collector. -/
theorem resolving_spider_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) (S : Finset V) :
    Resolving G S ↔ SpiderResolving (spiderLegSize G hT c hc)
      (S.map (spiderVertexEquiv G hT c hc).toEmbedding) := by
  rw [resolving_iff_allButOneTerminalBranches G hT ⟨c, hc.1⟩]
  change AllButOneTerminalBranches G S ↔ _ ≤ 1
  rw [spider_missingLegs_card]
  constructor
  · intro h
    exact h c (by simpa using (spiderCenter G hT c hc).property)
  · intro h m hm
    have he : m = c := hc.2 m hm.1
    simpa [he] using h

/-- The polynomial of an actual spider, with its leg sizes computed from the graph. -/
theorem resolvingPolynomial_spider_graph (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) :
    resolvingPolynomial G = (1 + Polynomial.X) * localTreeFactor (spiderLegSize G hT c hc) := by
  exact (resolvingPolynomial_equiv (spiderVertexEquiv G hT c hc) _ _
    (resolving_spider_iff G hT c hc)).trans (resolvingPolynomial_spider _)

/-- The number of vertices is one plus the sum of the leg lengths. -/
theorem card_eq_one_add_sum_spiderLegSize (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) :
    Fintype.card V = 1 + ∑ l : SpiderLeg G hT c hc, spiderLegSize G hT c hc l := by
  have h := Fintype.card_congr (spiderVertexEquiv G hT c hc)
  simpa [SpiderVertex, Fintype.card_sum, Fintype.card_sigma] using h

/-- A spider's legs are in bijection with its leaves. -/
theorem card_spiderLeg_eq_leaves (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) :
    Fintype.card (SpiderLeg G hT c hc) = (treeLeavesFor G).card := by
  let e : SpiderLeg G hT c hc ≃ {l : V // l ∈ treeLeavesFor G} :=
    Equiv.subtypeEquivRight (fun l => by
      simpa only [spiderCenter_val, mem_treeLeavesFor] using terminalLeafFor_spiderCenter_iff G (l := l) hc)
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

/-- The actual graph value equals the constructed leg-collector value. -/
theorem pdimClosedForm_spider_graph_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) :
    pdimClosedForm V (Resolving G) =
      pdimClosedForm (SpiderVertex (spiderLegSize G hT c hc)) (SpiderResolving (spiderLegSize G hT c hc)) := by
  rw [pdimClosedForm_eq_harmonic_sub_functional, pdimClosedForm_eq_harmonic_sub_functional,
    ← Fintype.card_congr (spiderVertexEquiv G hT c hc)]
  rw [resolvingPolynomial_equiv (spiderVertexEquiv G hT c hc) _ _ (resolving_spider_iff G hT c hc)]

/-- Corollary 4.16(ii): balanced spiders, evaluated on the actual tree. -/
theorem pdimClosedForm_balanced_spider_graph (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) (k : Nat) (hk : 0 < k)
    (hlegs : ∀ l : SpiderLeg G hT c hc, spiderLegSize G hT c hc l = k) :
    pdimClosedForm V (Resolving G) =
      (Fintype.card V : Rat) / k * (harmonic (treeLeavesFor G).card - 1) := by
  have hp := pdimClosedForm_spider_graph_eq G hT c hc
  rw [pdimClosedForm_balanced_spider _ k hk hlegs] at hp
  · simpa only [← Fintype.card_congr (spiderVertexEquiv G hT c hc), card_spiderLeg_eq_leaves] using hp
  · rw [card_spiderLeg_eq_leaves]
    have := three_le_card_leaves_of_major G hT hc.1
    omega

/-- The mixed spider value, Corollary 4.16(i). -/
theorem mixedPDimClosedForm_spider_graph (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) :
    ProbMetricDimProof.Graph.mixedPDimClosedForm G = (Fintype.card V : Rat) * harmonic (treeLeavesFor G).card := by
  have hn : 3 < Fintype.card V := hc.1.trans_lt (G.degree_lt_card_verts c)
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact mixedPDimClosedForm_eq_card_mul_harmonic_leaves G hT

/-- Standard and edge spider polynomials coincide. -/
theorem edge_resolvingPolynomial_spider_graph (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) :
    ProbMetricDimProof.resolvingPolynomial V (EdgeResolving G) =
      (1 + Polynomial.X) * localTreeFactor (spiderLegSize G hT c hc) := by
  rw [edge_resolvingPolynomial_eq G hT (hc.1.trans (Finset.card_le_univ (s := G.neighborFinset c)))]
  exact resolvingPolynomial_spider_graph G hT c hc

theorem edge_pdimClosedForm_balanced_spider_graph (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) (k : Nat) (hk : 0 < k)
    (hlegs : ∀ l : SpiderLeg G hT c hc, spiderLegSize G hT c hc l = k) :
    pdimClosedForm V (EdgeResolving G) =
      (Fintype.card V : Rat) / k * (harmonic (treeLeavesFor G).card - 1) := by
  rw [edge_pdimClosedForm_eq G hT (hc.1.trans (Finset.card_le_univ (s := G.neighborFinset c)))]
  exact pdimClosedForm_balanced_spider_graph G hT c hc k hk hlegs

/-- The familiar balanced order formula `n = ell*k + 1`. -/
theorem card_balanced_spider (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) (k : Nat)
    (hlegs : ∀ l : SpiderLeg G hT c hc, spiderLegSize G hT c hc l = k) :
    Fintype.card V = (treeLeavesFor G).card * k + 1 := by
  rw [card_eq_one_add_sum_spiderLegSize G hT c hc]
  simp only [hlegs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, card_spiderLeg_eq_leaves]
  omega

/-- The explicit balanced spider polynomial. -/
theorem resolvingPolynomial_balanced_spider_graph (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : IsSpiderCenter G c) (k : Nat)
    (hlegs : ∀ l : SpiderLeg G hT c hc, spiderLegSize G hT c hc l = k) :
    resolvingPolynomial G = (1 + Polynomial.X) *
      ((branchPoly k) ^ (treeLeavesFor G).card +
        ((treeLeavesFor G).card : Polynomial Int) * (branchPoly k) ^ ((treeLeavesFor G).card - 1)) := by
  rw [resolvingPolynomial_spider_graph G hT c hc, localTreeFactor_balanced _ k hlegs,
    card_spiderLeg_eq_leaves]

/-- A star with at least three leaves has the unique-major spider centre. -/
theorem isSpiderCenter_of_star_center (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 4 ≤ Fintype.card V) {c : V}
    (hc : ∀ u v, G.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)) : IsSpiderCenter G c := by
  have hdeg : G.degree c = Fintype.card V - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : G.neighborFinset c = (Finset.univ : Finset V).erase c := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, hc, Finset.mem_erase, Finset.mem_univ,
        and_true, true_and, ne_eq, not_true_eq_false, and_false, or_false]
    rw [hset]
    simp
  refine ⟨by unfold IsMajor; omega, ?_⟩
  intro m hm
  by_contra hmc
  have hl := isLeaf_of_isStar_ne_center G hc hmc
  change G.degree m = 1 at hl
  change 3 ≤ G.degree m at hm
  omega

/-- Every leg of a star has one vertex. -/
theorem spiderLegSize_star (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 4 ≤ Fintype.card V) {c : V}
    (hc : ∀ u v, G.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c))
    (l : SpiderLeg G hT c (isSpiderCenter_of_star_center G hn hc)) :
    spiderLegSize G hT c (isSpiderCenter_of_star_center G hn hc) l = 1 := by
  let hm := isSpiderCenter_of_star_center G hn hc
  have hl : IsLeaf G l.val := l.property.1
  have hlc : l.val ≠ c := by simpa only [spiderCenter_val] using l.property.2.2.1.symm
  have hadj := (hc c l.val).mpr (Or.inl ⟨rfl, hlc⟩)
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨l.val, l.property, by simp [OnGeodesic], by simpa only [spiderCenter_val] using hlc⟩, ?_⟩
  intro x
  apply Subtype.ext
  exact (terminalBranchVertex_iff_eq_of_adj_leaf G hT hm.1 hl hadj x.val).mp
    (by simpa only [spiderCenter_val] using x.property)

/-- Corollary 4.16(iii): the star polynomial. -/
theorem resolvingPolynomial_star (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 4 ≤ Fintype.card V) (hstar : IsStar G) :
    resolvingPolynomial G = (1 + Polynomial.X) *
      ((Polynomial.X : Polynomial Int) ^ (Fintype.card V - 1) +
        ((Fintype.card V - 1 : Nat) : Polynomial Int) * Polynomial.X ^ (Fintype.card V - 2)) := by
  obtain ⟨c, hc⟩ := hstar
  rw [resolvingPolynomial_balanced_spider_graph G hT c (isSpiderCenter_of_star_center G hn hc)
    1 (spiderLegSize_star G hT hn hc)]
  rw [(card_leaves_eq_card_sub_one_iff G hT (by omega)).mpr ⟨c, hc⟩]
  simp only [branchPoly, pow_one, add_sub_cancel_left]
  congr 3

/-- Corollary 4.16(iii): standard, edge, and mixed star values. -/
theorem star_pdim_values (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) (hstar : IsStar G) :
    pdimClosedForm V (Resolving G) =
        (Fintype.card V : Rat) * (harmonic (Fintype.card V - 1) - 1) ∧
    pdimClosedForm V (EdgeResolving G) =
        (Fintype.card V : Rat) * (harmonic (Fintype.card V - 1) - 1) ∧
    ProbMetricDimProof.Graph.mixedPDimClosedForm G =
        (Fintype.card V : Rat) * harmonic (Fintype.card V - 1) := by
  exact ⟨pdimClosedForm_star G hT hn hstar,
    (edge_pdimClosedForm_eq_star_iff G hT hn).mpr hstar,
    (mixedPDimClosedForm_eq_star_iff G hT hn).mpr hstar⟩

end ProbMetricDimProof.Tree.Graph
