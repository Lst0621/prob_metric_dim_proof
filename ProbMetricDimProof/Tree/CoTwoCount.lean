import ProbMetricDimProof.Tree.Extremal

/-! # Counting the failing co-two-subsets of a non-path tree -/

namespace ProbMetricDimProof.Tree.Graph

open SimpleGraph
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The terminal branches of size one at an exterior major, indexed by their leaves. -/
noncomputable def singletonTerminalLeavesFor (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : CanonicalMajor G) : Finset V :=
  (treeLeavesFor G).filter (G.Adj m.val)

noncomputable def failingPairs (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  ((Finset.univ : Finset V).powersetCard 2).filter
    (fun p => ¬ Resolving G ((Finset.univ : Finset V) \ p))

/-- The failing omitted pairs are the union of the pairs of singleton terminal branches. -/
theorem failingPairs_eq_biUnion (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hmajor : ∃ m, IsMajor G m) :
    failingPairs G = (Finset.univ : Finset (CanonicalMajor G)).biUnion
      (fun m => (singletonTerminalLeavesFor G m).powersetCard 2) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hp, hbad⟩ := Finset.mem_filter.mp hp
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    obtain ⟨m, hm, hma, hmb, ha, hb⟩ := (not_resolving_compl_pair_iff G hT hmajor hab).mp hbad
    have hterm := ((terminalBranchVertex_iff_eq_of_adj_leaf G hT hm ha hma a).mpr rfl).1
    let m' : CanonicalMajor G := ⟨m, isExteriorMajor_of_isTerminalLeafFor G hterm⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨m', by simp, Finset.mem_powersetCard.mpr ⟨?_, by simp [hab]⟩⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨(mem_treeLeavesFor G _).mpr ha, hma⟩
    · exact Finset.mem_filter.mpr ⟨(mem_treeLeavesFor G _).mpr hb, hmb⟩
  · intro hp
    obtain ⟨m, _, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha := Finset.mem_filter.mp (hsub (by simp : a ∈ ({a, b} : Finset V)))
    have hb := Finset.mem_filter.mp (hsub (by simp : b ∈ ({a, b} : Finset V)))
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨by simp, by simp [hab]⟩, ?_⟩
    exact (not_resolving_compl_pair_iff G hT hmajor hab).mpr
      ⟨m.val, m.property.1, ha.2, hb.2, (mem_treeLeavesFor G _).mp ha.1, (mem_treeLeavesFor G _).mp hb.1⟩

/-- One omitted pair cannot arise at two different exterior major vertices. -/
theorem singletonTerminalPairs_pairwiseDisjoint (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((Finset.univ : Finset (CanonicalMajor G)) : Set (CanonicalMajor G)).PairwiseDisjoint
      (fun m => (singletonTerminalLeavesFor G m).powersetCard 2) := by
  intro m _ n _ hmn
  change Disjoint ((singletonTerminalLeavesFor G m).powersetCard 2)
    ((singletonTerminalLeavesFor G n).powersetCard 2)
  rw [Finset.disjoint_left]
  intro p hp hq
  have hmp := Finset.mem_powersetCard.mp hp
  have hnp := Finset.mem_powersetCard.mp hq
  obtain ⟨l, hl⟩ := Finset.card_pos.mp (show 0 < p.card by omega)
  have hm := Finset.mem_filter.mp (hmp.1 hl)
  have hn := Finset.mem_filter.mp (hnp.1 hl)
  obtain ⟨x, hx, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
    ((mem_treeLeavesFor G l).mp hm.1)
  apply hmn
  apply Subtype.ext
  exact (huniq m.val hm.2.symm).trans (huniq n.val hn.2.symm).symm

/-- The exact sum in the proof of Theorem 6.7. -/
theorem nonResolvingCount_sub_two_eq_sum_choose_singleton (G : SimpleGraph V)
    [DecidableRel G.Adj] (hT : G.IsTree) (hmajor : ∃ m, IsMajor G m) :
    nonResolvingCount V (Resolving G) (Fintype.card V - 2) =
      ∑ m : CanonicalMajor G, Nat.choose (singletonTerminalLeavesFor G m).card 2 := by
  have hn : 2 ≤ Fintype.card V := by
    obtain ⟨m, hm⟩ := hmajor
    have := hm.trans_lt (G.degree_lt_card_verts m)
    omega
  rw [nonResolvingCount_card_sub_two _ hn]
  change (failingPairs G).card = _
  rw [failingPairs_eq_biUnion G hT hmajor,
    Finset.card_biUnion (singletonTerminalPairs_pairwiseDisjoint G)]
  simp only [Finset.card_powersetCard]

end ProbMetricDimProof.Tree.Graph
