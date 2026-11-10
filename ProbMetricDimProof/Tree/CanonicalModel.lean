import ProbMetricDimProof.Tree.EdgeResolving
import ProbMetricDimProof.Tree.StandardPDim
import Mathlib.Data.Fintype.EquivFin

/-!
# Constructing the terminal-branch model of an actual tree

Terminal branches are disjoint. Their vertices and the remaining free vertices
give the finite partition used in the polynomial product. This file builds the
vertex equivalence and the branch-marking correspondence, so the final tree
polynomial and recurrence formulas assume no externally supplied model.
-/

namespace ProbMetricDimProof.Tree.Graph

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable

omit [DecidableEq V] in
theorem terminalBranchVertex_closest_major
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l x n : V} (hx : TerminalBranchVertex G m l x)
    (hn : IsMajor G n) (hnm : n ≠ m) : G.dist x m < G.dist x n := by
  have hclosest := hx.1.2.2.2 n hn hnm
  have hgeo : G.dist l x + G.dist x m = G.dist l m := by
    simpa [OnGeodesic, SimpleGraph.dist_comm, Nat.add_comm] using hx.2.1
  have htri : G.dist l n ≤ G.dist l x + G.dist x n := hT.connected.dist_triangle
  omega

/-- A terminal-branch vertex belongs to a unique major and a unique terminal leaf. -/
theorem terminalBranchVertex_unique
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l n k x : V} (hx : TerminalBranchVertex G m l x) (hy : TerminalBranchVertex G n k x) :
    m = n ∧ l = k := by
  have hmn : m = n := by
    by_contra hne
    have hlt := terminalBranchVertex_closest_major G hT hx hy.1.2.1 (fun he => hne he.symm)
    have hgt := terminalBranchVertex_closest_major G hT hy hx.1.2.1 hne
    omega
  subst n
  refine ⟨rfl, ?_⟩
  by_contra hlk
  have hgeo := onGeodesic_major_of_terminalBranchVertex_ne G hT hx.1 hy.1 hlk hx hy
  have hpos := hT.connected.pos_dist_of_ne hx.2.2
  unfold OnGeodesic at hgeo
  rw [SimpleGraph.dist_self] at hgeo
  omega

abbrev CanonicalMajor (G : SimpleGraph V) [DecidableRel G.Adj] :=
  {m : V // IsExteriorMajor G m}

abbrev CanonicalBranch (G : SimpleGraph V) [DecidableRel G.Adj] (m : CanonicalMajor G) :=
  {l : V // IsTerminalLeafFor G m.val l}

abbrev CanonicalBranchVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : CanonicalMajor G) (l : CanonicalBranch G m) :=
  {x : V // TerminalBranchVertex G m.val l.val x}

abbrev CanonicalFreeVertex (G : SimpleGraph V) [DecidableRel G.Adj] :=
  {x : V // ¬ ∃ m l, TerminalBranchVertex G m l x}

abbrev CanonicalBranchPoints (G : SimpleGraph V) [DecidableRel G.Adj] :=
  Sigma fun m : CanonicalMajor G => Sigma fun l : CanonicalBranch G m => CanonicalBranchVertex G m l

noncomputable def canonicalFreeCount (G : SimpleGraph V) [DecidableRel G.Adj] : Nat :=
  Fintype.card (CanonicalFreeVertex G)

noncomputable def canonicalBranchSize (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : CanonicalMajor G) (l : CanonicalBranch G m) : Nat :=
  Fintype.card (CanonicalBranchVertex G m l)

def canonicalDecompositionMap (G : SimpleGraph V) [DecidableRel G.Adj] :
    CanonicalFreeVertex G ⊕ CanonicalBranchPoints G → V
  | .inl x => x.val
  | .inr p => p.2.2.val

theorem canonicalDecompositionMap_bijective
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    Function.Bijective (canonicalDecompositionMap G) := by
  constructor
  · intro p q heq
    cases p with
    | inl x =>
      cases q with
      | inl y => exact congrArg Sum.inl (Subtype.ext heq)
      | inr q =>
        change x.val = q.2.2.val at heq
        exact False.elim (x.property ⟨q.1.val, q.2.1.val, heq.symm ▸ q.2.2.property⟩)
    | inr p =>
      cases q with
      | inl y =>
        change p.2.2.val = y.val at heq
        exact False.elim (y.property ⟨p.1.val, p.2.1.val, heq ▸ p.2.2.property⟩)
      | inr q =>
        rcases p with ⟨m, l, x⟩
        rcases q with ⟨n, k, y⟩
        change x.val = y.val at heq
        have huniq := terminalBranchVertex_unique G hT x.property (heq.symm ▸ y.property)
        have hmn : m = n := Subtype.ext huniq.1
        subst n
        have hlk : l = k := Subtype.ext huniq.2
        subst k
        have hxy : x = y := Subtype.ext heq
        subst y
        rfl
  · intro x
    by_cases hx : ∃ m l, TerminalBranchVertex G m l x
    · obtain ⟨m, l, hbranch⟩ := hx
      exact ⟨.inr ⟨⟨m, isExteriorMajor_of_isTerminalLeafFor G hbranch.1⟩,
        ⟨l, hbranch.1⟩, ⟨x, hbranch⟩⟩, rfl⟩
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩

noncomputable def canonicalDecompositionEquiv
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    CanonicalFreeVertex G ⊕ CanonicalBranchPoints G ≃ V :=
  Equiv.ofBijective (canonicalDecompositionMap G) (canonicalDecompositionMap_bijective G hT)

noncomputable def canonicalIndexEquiv (G : SimpleGraph V) [DecidableRel G.Adj] :
    CanonicalFreeVertex G ⊕ CanonicalBranchPoints G ≃
      StandardTreeVertex (CanonicalBranch G) (canonicalFreeCount G) (canonicalBranchSize G) :=
  Equiv.sumCongr (Fintype.equivFin (CanonicalFreeVertex G))
    (Equiv.sigmaCongrRight fun m => Equiv.sigmaCongrRight fun l =>
      Fintype.equivFin (CanonicalBranchVertex G m l))

/-- The actual graph vertex partition into free vertices and indexed terminal branches. -/
noncomputable def canonicalVertexEquiv
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    V ≃ StandardTreeVertex (CanonicalBranch G) (canonicalFreeCount G) (canonicalBranchSize G) :=
  (canonicalDecompositionEquiv G hT).symm.trans (canonicalIndexEquiv G)

theorem canonicalVertexEquiv_symm_branchVertex
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (m : CanonicalMajor G) (l : CanonicalBranch G m) (i : Fin (canonicalBranchSize G m l)) :
    (canonicalVertexEquiv G hT).symm (branchVertex m l i) =
      ((Fintype.equivFin (CanonicalBranchVertex G m l)).symm i).val := rfl

theorem canonical_branchHit_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (S : Finset V)
    (m : CanonicalMajor G) (l : CanonicalBranch G m) :
    branchHit (S.map (canonicalVertexEquiv G hT).toEmbedding) m l ↔
      HitsTerminalBranch G S m.val l.val := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨x, hx, heq⟩ := Finset.mem_map.mp hi
    refine ⟨x, hx, ?_⟩
    have hxe : x = (canonicalVertexEquiv G hT).symm (branchVertex m l i) := by
      simpa using congrArg (canonicalVertexEquiv G hT).symm heq
    rw [hxe, canonicalVertexEquiv_symm_branchVertex]
    exact ((Fintype.equivFin (CanonicalBranchVertex G m l)).symm i).property
  · rintro ⟨x, hx, hbranch⟩
    let i := Fintype.equivFin (CanonicalBranchVertex G m l) ⟨x, hbranch⟩
    refine ⟨i, Finset.mem_map.mpr ⟨x, hx, ?_⟩⟩
    apply (canonicalVertexEquiv G hT).symm.injective
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, canonicalVertexEquiv_symm_branchVertex,
      i]

theorem canonical_missedBranches_card
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (S : Finset V)
    (m : CanonicalMajor G) :
    (missedBranches (S.map (canonicalVertexEquiv G hT).toEmbedding) m).card =
      (missedTerminalLeaves G S m.val).card := by
  apply Finset.card_bij (fun l _ => l.val)
  · intro l hl
    have hnot : ¬ branchHit (S.map (canonicalVertexEquiv G hT).toEmbedding) m l :=
      (Finset.mem_filter.mp hl).2
    exact (mem_missedTerminalLeaves G).mpr
      ⟨l.property, fun h => hnot ((canonical_branchHit_iff G hT S m l).mpr h)⟩
  · intro l _ k _ heq
    exact Subtype.ext heq
  · intro l hl
    obtain ⟨hterm, hmiss⟩ := (mem_missedTerminalLeaves G).mp hl
    refine ⟨⟨l, hterm⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h =>
      hmiss ((canonical_branchHit_iff G hT S m ⟨l, hterm⟩).mp h)⟩

theorem canonical_allButOne_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (S : Finset V) :
    AllButOneTerminalBranches G S ↔
      allButOneBranchFamily (S.map (canonicalVertexEquiv G hT).toEmbedding) := by
  constructor
  · intro h m
    rw [canonical_missedBranches_card]
    exact h m.val m.property
  · intro h m hm
    have hm' := h ⟨m, hm⟩
    rw [canonical_missedBranches_card] at hm'
    exact hm'

/-- A terminal-branch model constructed from the tree hypotheses, with no assumed fields. -/
noncomputable def canonicalTerminalBranchModel
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (hmajor : ∃ m, IsMajor G m) :
    TerminalBranchModel G where
  ExteriorMajor := CanonicalMajor G
  exteriorMajorFintype := inferInstance
  exteriorMajorDecidableEq := inferInstance
  Branch := CanonicalBranch G
  branchFintype := fun _ => inferInstance
  branchDecidableEq := fun _ => inferInstance
  freeCount := canonicalFreeCount G
  branchSize := canonicalBranchSize G
  vertexEquiv := canonicalVertexEquiv G hT
  allButOne_eq := canonical_allButOne_eq G hT
  resolving_iff_allButOne := resolving_iff_allButOneTerminalBranches G hT hmajor

/-- The terminal-branch product with branch sizes and free count obtained from the graph. -/
noncomputable def canonicalTreePolynomial (G : SimpleGraph V) [DecidableRel G.Adj] : Polynomial Int :=
  standardResolvingPolynomial (CanonicalBranch G) (canonicalFreeCount G) (canonicalBranchSize G)

/-- The unconditional graph-facing polynomial identity in Theorem 4.13. -/
theorem resolvingPolynomial_eq_canonicalTreePolynomial
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (hmajor : ∃ m, IsMajor G m) :
    resolvingPolynomial G = canonicalTreePolynomial G :=
  (canonicalTerminalBranchModel G hT hmajor).resolvingPolynomial_eq G

/-- The standard-tree closed formula in Theorem 4.13, without a model assumption. -/
theorem pdimClosedForm_eq_canonicalTreePolynomial
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (hmajor : ∃ m, IsMajor G m) :
    pdimClosedForm V (Resolving G) =
      (Fintype.card V : Rat) * harmonic (Fintype.card V) -
        couponPolynomialFunctional (Fintype.card V) (canonicalTreePolynomial G) :=
  (canonicalTerminalBranchModel G hT hmajor).pdimClosedForm_eq G

theorem pdimClosedForm_eq_canonicalTreePolynomial_coeff_sum
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (hmajor : ∃ m, IsMajor G m) :
    pdimClosedForm V (Resolving G) =
      (Fintype.card V : Rat) * harmonic (Fintype.card V) -
        ∑ k ∈ Finset.range (Fintype.card V),
          ((canonicalTreePolynomial G).coeff k : Rat) / (Nat.choose (Fintype.card V - 1) k : Rat) := by
  have hn : 0 < Fintype.card V := by
    obtain ⟨m, hm⟩ := hmajor
    have hle := Finset.card_le_univ (s := G.neighborFinset m)
    change 3 ≤ (G.neighborFinset m).card at hm
    omega
  rw [pdimClosedForm_eq_canonicalTreePolynomial G hT hmajor]
  unfold couponPolynomialFunctional
  rw [couponSum_eq_sum_div_choose_pred hn]

theorem edge_pdimClosedForm_eq_canonicalTreePolynomial
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (hmajor : ∃ m, IsMajor G m) :
    pdimClosedForm V (EdgeResolving G) =
      (Fintype.card V : Rat) * harmonic (Fintype.card V) -
        couponPolynomialFunctional (Fintype.card V) (canonicalTreePolynomial G) := by
  have hn : 3 ≤ Fintype.card V := by
    obtain ⟨m, hm⟩ := hmajor
    exact hm.trans (Finset.card_le_univ (s := G.neighborFinset m))
  rw [edge_pdimClosedForm_eq G hT hn]
  exact pdimClosedForm_eq_canonicalTreePolynomial G hT hmajor

end ProbMetricDimProof.Tree.Graph
