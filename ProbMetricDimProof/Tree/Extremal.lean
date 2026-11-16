import ProbMetricDimProof.Tree.CanonicalModel
import ProbMetricDimProof.Tree.MixedResolving
import ProbMetricDimProof.PDim.Extremal
import ProbMetricDimProof.Graph.CoSingleton
import ProbMetricDimProof.Tree.AlmostAllCoupons
import ProbMetricDimProof.Graph.Extremal

/-!
# Leaf bounds and extremal profiles of trees

The equality cases are expressed intrinsically: a star has one centre and
all its other vertices are leaves. Co-two-set failures are exactly pairs of
leaves adjacent to one common major vertex.
-/

namespace ProbMetricDimProof.Tree.Graph

open SimpleGraph
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A star, without a choice of vertex labels. -/
def IsStar (G : SimpleGraph V) : Prop :=
  ∃ c, ∀ u v, G.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)

/-- Every nontrivial finite tree has at least two leaves. -/
theorem two_le_card_leaves (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nontrivial V] (hT : G.IsTree) : 2 ≤ (treeLeavesFor G).card := by
  obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨x, hxl⟩ := exists_ne l
  obtain ⟨k, hk, hgeo⟩ := exists_leaf_beyond G hT hxl
  have hkl : k ≠ l := by
    intro heq
    have hpos := hT.connected.pos_dist_of_ne hxl.symm
    simp only [OnGeodesic, heq, SimpleGraph.dist_self] at hgeo
    omega
  have hsub : ({l, k} : Finset V) ⊆ treeLeavesFor G := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact (mem_treeLeavesFor G _).mpr hl
    · exact (mem_treeLeavesFor G _).mpr hk
  have := Finset.card_le_card hsub
  simpa [hkl, Ne.symm hkl] using this

/-- In a tree on at least three vertices a leaf's neighbour is not a leaf. -/
theorem not_leaf_neighbor_of_leaf (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) {l c : V}
    (hl : IsLeaf G l) (hlc : G.Adj l c) : ¬ IsLeaf G c := by
  intro hc
  have hlcne : l ≠ c := G.ne_of_adj hlc
  have hex : ∃ x : V, x ≠ l ∧ x ≠ c := by
    by_contra h
    have hsub : (Finset.univ : Finset V) ⊆ {l, c} := by
      intro x _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hx
      exact h ⟨x, by tauto⟩
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_univ, Finset.card_insert_of_notMem,
      Finset.mem_singleton, hlcne, not_false_eq_true, Finset.card_singleton] at hcard
    omega
  obtain ⟨x, hxl, hxc⟩ := hex
  have h₁ := leaf_dist_eq_neighbor_add_one G hT hl hlc hxl
  have h₂ := leaf_dist_eq_neighbor_add_one G hT hc hlc.symm hxc
  omega

/-- A tree of order at least three has at most `n-1` leaves. -/
theorem card_leaves_le_card_sub_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    (treeLeavesFor G).card ≤ Fintype.card V - 1 := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨c, hlc, _⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
  have hc := not_leaf_neighbor_of_leaf G hT hn hl hlc
  have hsub : treeLeavesFor G ⊆ (Finset.univ : Finset V).erase c := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun heq => hc (heq ▸ (mem_treeLeavesFor G x).mp hx),
      Finset.mem_univ _⟩
  simpa using Finset.card_le_card hsub

/-- At the upper leaf bound every vertex other than one centre is a leaf. -/
theorem isStar_of_card_leaves_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (heq : (treeLeavesFor G).card = Fintype.card V - 1) : IsStar G := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨c, hlc, _⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
  have hc := not_leaf_neighbor_of_leaf G hT hn hl hlc
  have hsub : treeLeavesFor G ⊆ (Finset.univ : Finset V).erase c := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun he => hc (he ▸ (mem_treeLeavesFor G x).mp hx), by simp⟩
  have hsets : treeLeavesFor G = (Finset.univ : Finset V).erase c :=
    Finset.eq_of_subset_of_card_le hsub (by simpa [heq])
  have hleaf (x : V) (hx : x ≠ c) : IsLeaf G x := by
    apply (mem_treeLeavesFor G x).mp
    rw [hsets]
    simp [hx]
  have hneighbor (x : V) (hx : x ≠ c) : G.Adj x c := by
    obtain ⟨y, hxy, _⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hleaf x hx)
    have hy := not_leaf_neighbor_of_leaf G hT hn (hleaf x hx) hxy
    have hyc : y = c := by by_contra h; exact hy (hleaf y h)
    simpa [hyc] using hxy
  refine ⟨c, fun u v => ?_⟩
  constructor
  · intro huv
    by_cases huc : u = c
    · exact Or.inl ⟨huc, fun hvc => G.ne_of_adj huv (huc.trans hvc.symm)⟩
    · obtain ⟨y, hy, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hleaf u huc)
      have hvc : v = c := (huniq v huv).trans (huniq c (hneighbor u huc)).symm
      exact Or.inr ⟨hvc, huc⟩
  · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
    · exact (hneighbor v hv).symm
    · exact hneighbor u hu

theorem isLeaf_of_isStar_ne_center (G : SimpleGraph V) [DecidableRel G.Adj]
    {c x : V} (hstar : ∀ u v, G.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c))
    (hx : x ≠ c) : IsLeaf G x := by
  apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨c, (hstar x c).mpr (Or.inr ⟨rfl, hx⟩), ?_⟩
  intro y hy
  rcases (hstar x y).mp hy with h | h
  · exact False.elim (hx h.1)
  · exact h.1

/-- The upper leaf equality case is precisely the star. -/
theorem card_leaves_eq_card_sub_one_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    (treeLeavesFor G).card = Fintype.card V - 1 ↔ IsStar G := by
  refine ⟨isStar_of_card_leaves_eq G hT hn, ?_⟩
  rintro ⟨c, hc⟩
  have hsub : (Finset.univ : Finset V).erase c ⊆ treeLeavesFor G := by
    intro x hx
    exact (mem_treeLeavesFor G x).mpr
      (isLeaf_of_isStar_ne_center G hc (Finset.mem_erase.mp hx).1)
  have := Finset.card_le_card hsub
  have := card_leaves_le_card_sub_one G hT hn
  simpa using Nat.le_antisymm this (by simpa using ‹((Finset.univ : Finset V).erase c).card ≤ (treeLeavesFor G).card›)

/-- A branch from a major directly to a leaf consists of the leaf alone. -/
theorem terminalBranchVertex_iff_eq_of_adj_leaf
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l : V} (hm : IsMajor G m) (hl : IsLeaf G l) (hml : G.Adj m l) (x : V) :
    TerminalBranchVertex G m l x ↔ x = l := by
  have hterm : IsTerminalLeafFor G m l := by
    refine ⟨hl, hm, G.ne_of_adj hml, ?_⟩
    intro q hq hqm
    have hql : q ≠ l := by
      intro heq
      change 3 ≤ G.degree q at hq
      change G.degree l = 1 at hl
      subst q
      omega
    have he := leaf_dist_eq_neighbor_add_one G hT hl hml.symm hql
    have hp := hT.connected.pos_dist_of_ne hqm
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hml.symm]
    simpa [SimpleGraph.dist_comm] using (show 1 < G.dist q l by omega)
  constructor
  · intro hx
    have hpos := hT.connected.pos_dist_of_ne hx.2.2.symm
    have hgeo := hx.2.1
    unfold OnGeodesic at hgeo
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hml] at hgeo
    have hz : G.dist x l = 0 := by omega
    exact (hT.connected.dist_eq_zero_iff).mp hz
  · rintro rfl
    exact ⟨hterm, by simp [OnGeodesic], (G.ne_of_adj hml).symm⟩

/-- A co-two-set fails exactly at two singleton terminal branches of one major. -/
theorem not_resolving_compl_pair_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hmajor : ∃ m, IsMajor G m) {a b : V} (hab : a ≠ b) :
    ¬ Resolving G ((Finset.univ : Finset V) \ {a, b}) ↔
      ∃ m, IsMajor G m ∧ G.Adj m a ∧ G.Adj m b ∧ IsLeaf G a ∧ IsLeaf G b := by
  rw [resolving_iff_allButOneTerminalBranches G hT hmajor]
  constructor
  · intro h
    obtain ⟨m, hm, hbad⟩ : ∃ m, IsExteriorMajor G m ∧
        1 < (missedTerminalLeaves G ((Finset.univ : Finset V) \ {a, b}) m).card := by
      have h' : ∃ m, ¬ (IsExteriorMajor G m →
          (missedTerminalLeaves G ((Finset.univ : Finset V) \ {a, b}) m).card ≤ 1) :=
        not_forall.mp h
      obtain ⟨m, hm⟩ := h'
      exact ⟨m, (Classical.not_imp.mp hm).1, Nat.not_le.mp (Classical.not_imp.mp hm).2⟩
    obtain ⟨l, hl, k, hk, hlk⟩ := Finset.one_lt_card.mp hbad
    have h₁ := (mem_missedTerminalLeaves G).mp hl
    have h₂ := (mem_missedTerminalLeaves G).mp hk
    have hmem (l : V) (ht : IsTerminalLeafFor G m l)
        (hh : ¬ HitsTerminalBranch G ((Finset.univ : Finset V) \ {a, b}) m l)
        {x : V} (hx : TerminalBranchVertex G m l x) : x ∈ ({a, b} : Finset V) := by
      by_contra hn
      exact hh ⟨x, by simpa using hn, hx⟩
    have hlmem := hmem l h₁.1 h₁.2 ⟨h₁.1, by simp [OnGeodesic], h₁.1.2.2.1.symm⟩
    have hkmem := hmem k h₂.1 h₂.2 ⟨h₂.1, by simp [OnGeodesic], h₂.1.2.2.1.symm⟩
    have hsingle (l k : V) (ht : IsTerminalLeafFor G m l)
        (hu : IsTerminalLeafFor G m k) (hlk : l ≠ k)
        (hh : ¬ HitsTerminalBranch G ((Finset.univ : Finset V) \ {a, b}) m l)
        (hlmem : l ∈ ({a, b} : Finset V)) (hkmem : k ∈ ({a, b} : Finset V)) :
        G.Adj m l := by
      obtain ⟨x, hmx, hx⟩ := exists_adjacent_terminalBranchVertex_of_isTerminalLeafFor G hT ht
      have hxmem := hmem l ht hh hx
      have hxk : x ≠ k := by
        intro heq
        have he := terminalLeaf_eq_of_terminalBranchVertex G hT hu (heq ▸ hx)
        exact hlk he
      have hxl : x = l := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hlmem hkmem hxmem
        rcases hlmem with rfl | rfl <;> rcases hkmem with rfl | rfl <;>
          rcases hxmem with rfl | rfl <;> tauto
      simpa [hxl] using hmx
    have hmla := hsingle l k h₁.1 h₂.1 hlk h₁.2 hlmem hkmem
    have hmlb := hsingle k l h₂.1 h₁.1 hlk.symm h₂.2 hkmem hlmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlmem hkmem
    rcases hlmem with rfl | rfl <;> rcases hkmem with rfl | rfl
    · exact False.elim (hlk rfl)
    · exact ⟨m, hm.1, hmla, hmlb, h₁.1.1, h₂.1.1⟩
    · exact ⟨m, hm.1, hmlb, hmla, h₂.1.1, h₁.1.1⟩
    · exact False.elim (hlk rfl)
  · rintro ⟨m, hm, hma, hmb, ha, hb⟩ hres
    have hta := (terminalBranchVertex_iff_eq_of_adj_leaf G hT hm ha hma a).mpr rfl
    have htb := (terminalBranchVertex_iff_eq_of_adj_leaf G hT hm hb hmb b).mpr rfl
    have hmiss (l : V) (hl : IsLeaf G l) (hml : G.Adj m l)
        (hlmem : l ∈ ({a, b} : Finset V)) :
        l ∈ missedTerminalLeaves G ((Finset.univ : Finset V) \ {a, b}) m := by
      refine (mem_missedTerminalLeaves G).mpr ⟨?_, ?_⟩
      · exact ((terminalBranchVertex_iff_eq_of_adj_leaf G hT hm hl hml l).mpr rfl).1
      · rintro ⟨x, hx, hbranch⟩
        have he := (terminalBranchVertex_iff_eq_of_adj_leaf G hT hm hl hml x).mp hbranch
        exact (Finset.mem_sdiff.mp hx).2 (he ▸ hlmem)
    have ha' := hmiss a ha hma (by simp)
    have hb' := hmiss b hb hmb (by simp)
    exact hab ((Finset.card_le_one.mp (hres m (isExteriorMajor_of_isTerminalLeafFor G hta.1)))
      a ha' b hb')

/-- A tree without a major is resolved by every set with two landmarks. -/
theorem resolving_of_no_major_of_two_le_card
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hno : ¬ ∃ m, IsMajor G m) {S : Finset V} (hS : 2 ≤ S.card) : Resolving G S := by
  apply resolving_of_majorSideCondition G hT (fun m hm => False.elim (hno ⟨m, hm⟩)) hS

/-- For order at least four, every failing omitted pair consists of leaves. -/
theorem leaves_of_not_resolving_compl_pair
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 4 ≤ Fintype.card V) {a b : V} (hab : a ≠ b)
    (hbad : ¬ Resolving G ((Finset.univ : Finset V) \ {a, b})) :
    IsLeaf G a ∧ IsLeaf G b := by
  by_cases hm : ∃ m, IsMajor G m
  · obtain ⟨_, _, _, _, ha, hb⟩ := (not_resolving_compl_pair_iff G hT hm hab).mp hbad
    exact ⟨ha, hb⟩
  · exact False.elim (hbad (resolving_of_no_major_of_two_le_card G hT hm (by
      simp only [Finset.card_sdiff_of_subset (Finset.subset_univ ({a, b} : Finset V)),
        Finset.card_univ, Finset.card_insert_of_notMem, Finset.mem_singleton,
        hab, not_false_eq_true, Finset.card_singleton]
      omega)))

/-- The co-two non-resolving level is bounded by the number of leaf pairs. -/
theorem nonResolvingCount_sub_two_le_choose_leaves
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 4 ≤ Fintype.card V) :
    nonResolvingCount V (Resolving G) (Fintype.card V - 2) ≤
      Nat.choose (treeLeavesFor G).card 2 := by
  rw [nonResolvingCount_card_sub_two _ (by omega), ← Finset.card_powersetCard]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpcard, hbad⟩ := Finset.mem_filter.mp hp
  have hpcard := (Finset.mem_powersetCard.mp hpcard).2
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hpcard
  have hleaves := leaves_of_not_resolving_compl_pair G hT hn hab hbad
  apply Finset.mem_powersetCard.mpr
  refine ⟨?_, by simp [hab]⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact (mem_treeLeavesFor G _).mpr hleaves.1
  · exact (mem_treeLeavesFor G _).mpr hleaves.2

/-- A leaf resolves a tree whose degrees are at most two. -/
theorem resolving_singleton_leaf_of_no_major
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hno : ¬ ∃ m, IsMajor G m) {l : V} (hl : IsLeaf G l) : Resolving G {l} := by
  intro x y hxy
  refine ⟨l, by simp, ?_⟩
  intro hcodes
  change G.dist l x = G.dist l y at hcodes
  obtain ⟨m, a, b, ha, hb, hab, hx, hy, heq⟩ :=
    exists_equal_distance_midpoint G hT hxy hcodes
  have hlm : l ≠ m := by
    intro he
    have hd := two_le_degree_of_two_neighbors G ha hb hab
    change G.degree l = 1 at hl
    rw [← he] at hd
    omega
  obtain ⟨c, hc, _⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hlm
  have hmissA := side_missed_of_equal_distance_codes G hT ha hb hab hx hy heq
    (S := {l}) (by simpa using hcodes)
  have hmissB := side_missed_of_equal_distance_codes G hT hb ha hab.symm hy hx heq.symm
    (S := {l}) (by simpa using hcodes.symm)
  have hca : c ≠ a := fun he => hmissA ⟨l, by simp, he ▸ hc.2⟩
  have hcb : c ≠ b := fun he => hmissB ⟨l, by simp, he ▸ hc.2⟩
  exact hno ⟨m, isMajor_of_three_neighbors G ha hb hc.1 hab hca.symm hcb.symm⟩

/-- Every major vertex yields leaves in three distinct directions. -/
theorem three_le_card_leaves_of_major (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) {m : V} (hm : IsMajor G m) : 3 ≤ (treeLeavesFor G).card := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < (G.neighborFinset m).card by exact hm)
  have ha := (SimpleGraph.mem_neighborFinset G m a).mp ha
  have hb := (SimpleGraph.mem_neighborFinset G m b).mp hb
  have hc := (SimpleGraph.mem_neighborFinset G m c).mp hc
  obtain ⟨l, hl, hla⟩ := exists_leaf_beyond G hT (G.ne_of_adj ha).symm
  obtain ⟨k, hk, hkb⟩ := exists_leaf_beyond G hT (G.ne_of_adj hb).symm
  obtain ⟨j, hj, hjc⟩ := exists_leaf_beyond G hT (G.ne_of_adj hc).symm
  have hlk : l ≠ k := by
    intro he
    exact hab (rootedSide_neighbor_unique G hT ha hb
      (rootedSide_of_onGeodesic G ha hla) (he ▸ rootedSide_of_onGeodesic G hb hkb))
  have hlj : l ≠ j := by
    intro he
    exact hac (rootedSide_neighbor_unique G hT ha hc
      (rootedSide_of_onGeodesic G ha hla) (he ▸ rootedSide_of_onGeodesic G hc hjc))
  have hkj : k ≠ j := by
    intro he
    exact hbc (rootedSide_neighbor_unique G hT hb hc
      (rootedSide_of_onGeodesic G hb hkb) (he ▸ rootedSide_of_onGeodesic G hc hjc))
  have hsub : ({l, k, j} : Finset V) ⊆ treeLeavesFor G := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (mem_treeLeavesFor G _).mpr hl
    · exact (mem_treeLeavesFor G _).mpr hk
    · exact (mem_treeLeavesFor G _).mpr hj
  have := Finset.card_le_card hsub
  simpa [hlk, hlj, hkj] using this

/-- The leaves of a star are exactly the vertices other than its centre. -/
theorem leaves_eq_erase_of_star_center (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) {c : V}
    (hc : ∀ u v, G.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)) :
    treeLeavesFor G = (Finset.univ : Finset V).erase c := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    by_contra hnot
    have hxc : x = c := by simpa using hnot
    subst x
    have hcard := card_leaves_le_card_sub_one G hT hn
    have hsub : (Finset.univ : Finset V) ⊆ treeLeavesFor G := by
      intro x _
      by_cases he : x = c
      · exact he.symm ▸ hx
      · exact (mem_treeLeavesFor G x).mpr (isLeaf_of_isStar_ne_center G hc he)
    have := Finset.card_le_card hsub
    simp only [Finset.card_univ] at this
    omega
  · have he := (card_leaves_eq_card_sub_one_iff G hT hn).mpr ⟨c, hc⟩
    simp only [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
    omega

/-- Stars stop precisely when all but one of their leaves have appeared. -/
theorem resolving_star_iff_almostAllLeaves (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) (hstar : IsStar G) (S : Finset V) :
    Resolving G S ↔ AlmostAllCoupons (treeLeavesFor G) S := by
  obtain ⟨c, hc⟩ := hstar
  have hsets := leaves_eq_erase_of_star_center G hT hn hc
  constructor
  · intro hres
    by_contra hbad
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.not_le.mp hbad)
    have haleaf := (mem_treeLeavesFor G a).mp (Finset.mem_sdiff.mp ha).1
    have hbleaf := (mem_treeLeavesFor G b).mp (Finset.mem_sdiff.mp hb).1
    have hac : a ≠ c := by simpa [hsets] using (Finset.mem_sdiff.mp ha).1
    have hbc : b ≠ c := by simpa [hsets] using (Finset.mem_sdiff.mp hb).1
    have hacadj := (hc a c).mpr (Or.inr ⟨rfl, hac⟩)
    have hbcadj := (hc b c).mpr (Or.inr ⟨rfl, hbc⟩)
    obtain ⟨s, hs, hdist⟩ := hres a b hab
    have hsa : s ≠ a := fun he => (Finset.mem_sdiff.mp ha).2 (he ▸ hs)
    have hsb : s ≠ b := fun he => (Finset.mem_sdiff.mp hb).2 (he ▸ hs)
    have h₁ := leaf_dist_eq_neighbor_add_one G hT haleaf hacadj hsa
    have h₂ := leaf_dist_eq_neighbor_add_one G hT hbleaf hbcadj hsb
    exact hdist (by change G.dist s a = G.dist s b; omega)
  · intro h
    by_cases hmajor : ∃ m, IsMajor G m
    · apply allButOneTerminalBranches_imp_resolving G hT hmajor
      intro m _
      apply (Finset.card_le_card (show missedTerminalLeaves G S m ⊆ treeLeavesFor G \ S from ?_)).trans h
      intro l hl
      have ht := (mem_missedTerminalLeaves G).mp hl
      refine Finset.mem_sdiff.mpr ⟨(mem_treeLeavesFor G l).mpr ht.1.1, ?_⟩
      intro hlS
      exact ht.2 ⟨l, hlS, ht.1, by simp [OnGeodesic], ht.1.2.2.1.symm⟩
    · have hhit : ∃ l ∈ treeLeavesFor G, l ∈ S := by
        by_contra hnone
        have hdis : treeLeavesFor G \ S = treeLeavesFor G := by
          ext l
          simp only [Finset.mem_sdiff]
          constructor
          · exact And.left
          · intro hl
            exact ⟨hl, fun hs => hnone ⟨l, hl, hs⟩⟩
        have hcard := (card_leaves_eq_card_sub_one_iff G hT hn).mpr ⟨c, hc⟩
        unfold AlmostAllCoupons at h
        rw [hdis, hcard] at h
        omega
      obtain ⟨l, hl, hlS⟩ := hhit
      apply ResolverSystem.resolving_mono (resolverSystem G) (Finset.singleton_subset_iff.mpr hlS)
      exact resolving_singleton_leaf_of_no_major G hT hmajor ((mem_treeLeavesFor G l).mp hl)

/-- The standard star value, including the three-vertex star. -/
theorem pdimClosedForm_star (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) (hstar : IsStar G) :
    pdimClosedForm V (Resolving G) =
      (Fintype.card V : Rat) * (harmonic (Fintype.card V - 1) - 1) := by
  rw [pdimClosedForm_congr (resolving_star_iff_almostAllLeaves G hT hn hstar),
    pdimClosedForm_almostAllCoupons _ ?_,
    (card_leaves_eq_card_sub_one_iff G hT hn).mpr hstar]
  apply Finset.card_pos.mp
  rw [(card_leaves_eq_card_sub_one_iff G hT hn).mpr hstar]
  omega

/-- Every co-singleton in a connected tree resolves. -/
theorem nonResolvingCount_sub_one_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 1 ≤ Fintype.card V) :
    nonResolvingCount V (Resolving G) (Fintype.card V - 1) = 0 := by
  unfold nonResolvingCount nonResolvingSubsets
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hbad
  have hcard := (Finset.mem_powersetCard.mp hS).2
  have hcomp : ((Finset.univ : Finset V) \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard]
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcomp
  have hS : S = (Finset.univ : Finset V).erase c := by
    have he := congrArg (fun p => (Finset.univ : Finset V) \ p) hc
    simpa [Finset.sdiff_singleton_eq_erase] using he
  apply hbad
  rw [hS]
  exact ProbMetricDimProof.Graph.coSingleton_vertex_resolving G hT.connected c

/-- The three-vertex case is already a star. -/
theorem isStar_of_card_eq_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : Fintype.card V = 3) : IsStar G := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  apply isStar_of_card_leaves_eq G hT (by omega)
  have hlow := two_le_card_leaves G hT
  have hupp := card_leaves_le_card_sub_one G hT (by omega)
  omega

/-- At all levels the star dominates a tree's non-resolving profile. -/
theorem nonResolvingCount_le_star_profile (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 4 ≤ Fintype.card V) (c : V) {k : Nat}
    (hk : k < Fintype.card V) :
    nonResolvingCount V (Resolving G) k ≤
      nonResolvingCount V (AlmostAllCoupons ((Finset.univ : Finset V).erase c)) k := by
  by_cases hlow : k < Fintype.card V - 2
  · rw [nonResolvingCount_almostAll_erase_low c hlow]
    exact nonResolvingCount_le_choose _ _
  · by_cases heq : k = Fintype.card V - 2
    · rw [heq, nonResolvingCount_almostAll_erase_sub_two c (by omega)]
      exact (nonResolvingCount_sub_two_le_choose_leaves G hT hn).trans
        (Nat.choose_le_choose 2 (card_leaves_le_card_sub_one G hT (by omega)))
    · have heq : k = Fintype.card V - 1 := by omega
      rw [heq, nonResolvingCount_sub_one_eq_zero G hT (by omega)]
      exact Nat.zero_le _

/-- The standard upper bound in Theorem 6.7. -/
theorem pdimClosedForm_le_star (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    pdimClosedForm V (Resolving G) ≤
      (Fintype.card V : Rat) * (harmonic (Fintype.card V - 1) - 1) := by
  by_cases hthree : Fintype.card V = 3
  · exact le_of_eq (pdimClosedForm_star G hT hn (isStar_of_card_eq_three G hT hthree))
  · letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let c : V := Classical.choice inferInstance
    have hbound := pdimClosedForm_le_of_nonResolvingCount_le
      (fun k hk => nonResolvingCount_le_star_profile G hT (by omega) c hk)
    have heq := pdimClosedForm_almostAllCoupons ((Finset.univ : Finset V).erase c)
      (Finset.card_pos.mp (by simp; omega))
    simpa using hbound.trans_eq heq

/-- Equality at the standard upper bound forces the star. -/
theorem pdimClosedForm_eq_star_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    pdimClosedForm V (Resolving G) =
      (Fintype.card V : Rat) * (harmonic (Fintype.card V - 1) - 1) ↔ IsStar G := by
  refine ⟨?_, pdimClosedForm_star G hT hn⟩
  intro heq
  by_cases hthree : Fintype.card V = 3
  · exact isStar_of_card_eq_three G hT hthree
  · apply isStar_of_card_leaves_eq G hT hn
    have hle := card_leaves_le_card_sub_one G hT hn
    by_contra hne
    have hlt : (treeLeavesFor G).card < Fintype.card V - 1 := lt_of_le_of_ne hle hne
    letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let c : V := Classical.choice inferInstance
    have htwo := two_le_card_leaves G hT
    have hstep : Nat.choose (treeLeavesFor G).card 2 <
        Nat.choose ((treeLeavesFor G).card + 1) 2 := by
      rw [show (treeLeavesFor G).card + 1 = Nat.succ (treeLeavesFor G).card by rfl,
        Nat.choose_succ_succ]
      simp only [Nat.choose_one_right, Nat.succ_eq_add_one, show 1 + 1 = 2 by rfl]
      omega
    have hchoose : Nat.choose (treeLeavesFor G).card 2 < Nat.choose (Fintype.card V - 1) 2 :=
      hstep.trans_le (Nat.choose_le_choose 2 (by omega))
    have hstrict : pdimClosedForm V (Resolving G) <
        pdimClosedForm V (AlmostAllCoupons ((Finset.univ : Finset V).erase c)) := by
      apply pdimClosedForm_lt_of_nonResolvingCount_lt
        (fun k hk => nonResolvingCount_le_star_profile G hT (by omega) c hk)
      refine ⟨Fintype.card V - 2, by omega, ?_⟩
      rw [nonResolvingCount_almostAll_erase_sub_two c (by omega)]
      exact (nonResolvingCount_sub_two_le_choose_leaves G hT (by omega)).trans_lt hchoose
    have hvalue := pdimClosedForm_almostAllCoupons ((Finset.univ : Finset V).erase c)
      (Finset.card_pos.mp (by simp; omega))
    simp only [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ] at hvalue
    rw [hvalue, heq] at hstrict
    exact (lt_irrefl _) hstrict

/-- Harmonic numbers strictly increase, so their values retain the leaf count. -/
theorem harmonic_strictMono : StrictMono harmonic := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [harmonic_succ]
  have hpos : (0 : Rat) < ((k + 1 : Nat) : Rat)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.succ_pos k)
  linarith

/-- The lower leaf equality case recognizes a path of the same order. -/
theorem card_leaves_eq_two_iff_isPathGraph
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 3 ≤ Fintype.card V) :
    (treeLeavesFor G).card = 2 ↔ ProbMetricDimProof.Graph.IsPathGraph G := by
  constructor
  · intro heq
    have hno : ¬ ∃ m, IsMajor G m := by
      rintro ⟨m, hm⟩
      have := three_le_card_leaves_of_major G hT hm
      omega
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (by omega : 0 < (treeLeavesFor G).card)
    apply ProbMetricDimProof.Graph.isPathGraph_of_resolving_singleton G hT.connected l
    exact resolving_singleton_leaf_of_no_major G hT hno ((mem_treeLeavesFor G l).mp hl)
  · rintro ⟨f⟩
    letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hneq : (Fintype.card V : Rat) ≠ 0 := by exact_mod_cast (by omega : Fintype.card V ≠ 0)
    apply harmonic_strictMono.injective
    apply mul_left_cancel₀ hneq
    calc
      (Fintype.card V : Rat) * harmonic (treeLeavesFor G).card =
          ProbMetricDimProof.Graph.mixedPDimClosedForm G := (mixedPDimClosedForm_eq_card_mul_harmonic_leaves G hT).symm
      _ = ProbMetricDimProof.Graph.mixedPDimClosedForm (pathGraph (Fintype.card V)) :=
        ProbMetricDimProof.Graph.mixedPDimClosedForm_iso f
      _ = 3 * (Fintype.card V : Rat) / 2 := ProbMetricDimProof.Graph.path_mixedPDimClosedForm (by omega)
      _ = (Fintype.card V : Rat) * harmonic 2 := by norm_num [harmonic, Finset.sum_range_succ]; ring

/-- Mixed bounds in Theorem 6.7. -/
theorem mixedPDimClosedForm_tree_bounds (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    3 * (Fintype.card V : Rat) / 2 ≤ ProbMetricDimProof.Graph.mixedPDimClosedForm G ∧
      ProbMetricDimProof.Graph.mixedPDimClosedForm G ≤
        (Fintype.card V : Rat) * harmonic (Fintype.card V - 1) := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [mixedPDimClosedForm_eq_card_mul_harmonic_leaves G hT]
  constructor
  · calc
      3 * (Fintype.card V : Rat) / 2 = (Fintype.card V : Rat) * harmonic 2 := by
        norm_num [harmonic, Finset.sum_range_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (harmonic_strictMono.monotone (two_le_card_leaves G hT)) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (harmonic_strictMono.monotone (card_leaves_le_card_sub_one G hT hn)) (Nat.cast_nonneg _)

theorem mixedPDimClosedForm_eq_path_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    ProbMetricDimProof.Graph.mixedPDimClosedForm G = 3 * (Fintype.card V : Rat) / 2 ↔
      ProbMetricDimProof.Graph.IsPathGraph G := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [← card_leaves_eq_two_iff_isPathGraph G hT hn,
    mixedPDimClosedForm_eq_card_mul_harmonic_leaves G hT]
  have hneq : (Fintype.card V : Rat) ≠ 0 := by exact_mod_cast (by omega : Fintype.card V ≠ 0)
  have htwo : 3 * (Fintype.card V : Rat) / 2 = (Fintype.card V : Rat) * harmonic 2 := by
    norm_num [harmonic, Finset.sum_range_succ]; ring
  rw [htwo, mul_right_inj' hneq, harmonic_strictMono.injective.eq_iff]

theorem mixedPDimClosedForm_eq_star_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    ProbMetricDimProof.Graph.mixedPDimClosedForm G =
      (Fintype.card V : Rat) * harmonic (Fintype.card V - 1) ↔ IsStar G := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [mixedPDimClosedForm_eq_card_mul_harmonic_leaves G hT]
  have hneq : (Fintype.card V : Rat) ≠ 0 := by exact_mod_cast (by omega : Fintype.card V ≠ 0)
  rw [mul_right_inj' hneq, harmonic_strictMono.injective.eq_iff]
  exact card_leaves_eq_card_sub_one_iff G hT hn

/-- The edge upper bound and its sharp equality case. -/
theorem edge_pdimClosedForm_le_star (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    pdimClosedForm V (EdgeResolving G) ≤
      (Fintype.card V : Rat) * (harmonic (Fintype.card V - 1) - 1) := by
  rw [edge_pdimClosedForm_eq G hT hn]
  exact pdimClosedForm_le_star G hT hn

theorem edge_pdimClosedForm_eq_star_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    pdimClosedForm V (EdgeResolving G) =
      (Fintype.card V : Rat) * (harmonic (Fintype.card V - 1) - 1) ↔ IsStar G := by
  rw [edge_pdimClosedForm_eq G hT hn]
  exact pdimClosedForm_eq_star_iff G hT hn

/-- The standard bounds and both equality cases of Theorem 6.7. -/
theorem standard_tree_extremal (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    ((2 * (Fintype.card V : Rat) - 3) / ((Fintype.card V : Rat) - 1) ≤
      pdimClosedForm V (Resolving G)) ∧
    (pdimClosedForm V (Resolving G) ≤
      (Fintype.card V : Rat) * (harmonic (Fintype.card V - 1) - 1)) ∧
    (pdimClosedForm V (Resolving G) =
      (2 * (Fintype.card V : Rat) - 3) / ((Fintype.card V : Rat) - 1) ↔
      ProbMetricDimProof.Graph.IsPathGraph G) ∧
    (pdimClosedForm V (Resolving G) =
      (Fintype.card V : Rat) * (harmonic (Fintype.card V - 1) - 1) ↔ IsStar G) := by
  exact ⟨ProbMetricDimProof.Graph.vertex_pdim_ge_path G hT.connected (by omega),
    pdimClosedForm_le_star G hT hn,
    ProbMetricDimProof.Graph.vertex_pdim_eq_path_iff G hT.connected (by omega),
    pdimClosedForm_eq_star_iff G hT hn⟩

/-- The edge bounds and both equality cases of Theorem 6.7. -/
theorem edge_tree_extremal (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    ((2 * (Fintype.card V : Rat) - 3) / ((Fintype.card V : Rat) - 1) ≤
      pdimClosedForm V (EdgeResolving G)) ∧
    (pdimClosedForm V (EdgeResolving G) ≤
      (Fintype.card V : Rat) * (harmonic (Fintype.card V - 1) - 1)) ∧
    (pdimClosedForm V (EdgeResolving G) =
      (2 * (Fintype.card V : Rat) - 3) / ((Fintype.card V : Rat) - 1) ↔
      ProbMetricDimProof.Graph.IsPathGraph G) ∧
    (pdimClosedForm V (EdgeResolving G) =
      (Fintype.card V : Rat) * (harmonic (Fintype.card V - 1) - 1) ↔ IsStar G) := by
  rw [edge_pdimClosedForm_eq G hT hn]
  exact standard_tree_extremal G hT hn

/-- The mixed bounds and both equality cases of Theorem 6.7. -/
theorem mixed_tree_extremal (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    (3 * (Fintype.card V : Rat) / 2 ≤ ProbMetricDimProof.Graph.mixedPDimClosedForm G) ∧
    (ProbMetricDimProof.Graph.mixedPDimClosedForm G ≤
      (Fintype.card V : Rat) * harmonic (Fintype.card V - 1)) ∧
    (ProbMetricDimProof.Graph.mixedPDimClosedForm G = 3 * (Fintype.card V : Rat) / 2 ↔
      ProbMetricDimProof.Graph.IsPathGraph G) ∧
    (ProbMetricDimProof.Graph.mixedPDimClosedForm G =
      (Fintype.card V : Rat) * harmonic (Fintype.card V - 1) ↔ IsStar G) :=
  ⟨(mixedPDimClosedForm_tree_bounds G hT hn).1, (mixedPDimClosedForm_tree_bounds G hT hn).2,
    mixedPDimClosedForm_eq_path_iff G hT hn, mixedPDimClosedForm_eq_star_iff G hT hn⟩

/-- A tree of order at least three fails to be a path exactly when it has a major vertex. -/
theorem not_isPathGraph_iff_exists_major (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    ¬ ProbMetricDimProof.Graph.IsPathGraph G ↔ ∃ m, IsMajor G m := by
  constructor
  · intro hP
    by_contra hno
    letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
    exact hP (ProbMetricDimProof.Graph.isPathGraph_of_resolving_singleton G hT.connected l
      (resolving_singleton_leaf_of_no_major G hT hno hl))
  · rintro ⟨m, hm⟩ hP
    have h3 := three_le_card_leaves_of_major G hT hm
    have h2 := (card_leaves_eq_two_iff_isPathGraph G hT hn).mpr hP
    omega

/-- Lemma 4.11 with the paper's hypothesis that the tree is not a path. -/
theorem resolving_iff_allButOneTerminalBranches_of_not_path (G : SimpleGraph V)
    [DecidableRel G.Adj] (hT : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (hP : ¬ ProbMetricDimProof.Graph.IsPathGraph G) (S : Finset V) :
    Resolving G S ↔ AllButOneTerminalBranches G S :=
  resolving_iff_allButOneTerminalBranches G hT ((not_isPathGraph_iff_exists_major G hT hn).mp hP) S

/-- Theorem 4.13 with the paper's hypothesis that the tree is not a path. -/
theorem resolvingPolynomial_eq_canonicalTreePolynomial_of_not_path (G : SimpleGraph V)
    [DecidableRel G.Adj] (hT : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (hP : ¬ ProbMetricDimProof.Graph.IsPathGraph G) :
    resolvingPolynomial G = canonicalTreePolynomial G :=
  resolvingPolynomial_eq_canonicalTreePolynomial G hT ((not_isPathGraph_iff_exists_major G hT hn).mp hP)

/-- The closed formula of Theorem 4.13, for standard and edge resolution of a non-path tree. -/
theorem pdimClosedForm_eq_canonicalTreePolynomial_of_not_path (G : SimpleGraph V)
    [DecidableRel G.Adj] (hT : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (hP : ¬ ProbMetricDimProof.Graph.IsPathGraph G) :
    pdimClosedForm V (Resolving G) =
        (Fintype.card V : Rat) * harmonic (Fintype.card V) -
          ∑ k ∈ Finset.range (Fintype.card V),
            ((canonicalTreePolynomial G).coeff k : Rat) / (Nat.choose (Fintype.card V - 1) k : Rat) ∧
      pdimClosedForm V (EdgeResolving G) = pdimClosedForm V (Resolving G) :=
  ⟨pdimClosedForm_eq_canonicalTreePolynomial_coeff_sum G hT
    ((not_isPathGraph_iff_exists_major G hT hn).mp hP), edge_pdimClosedForm_eq G hT hn⟩

end ProbMetricDimProof.Tree.Graph
