import ProbMetricDimProof.Tree.LeafGeometry

/-!
# The standard resolving-set criterion for non-path trees

We first pass from terminal branches to all components after deleting a major
vertex.  A component with no landmark cannot contain a major: a farthest major
in that component would have two missed terminal branches.  The resulting
component condition separates arbitrary pairs, including vertices in the core.
-/

namespace ProbMetricDimProof.Tree.Graph

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A chosen set meets the component on the neighbor side of an oriented edge. -/
def HitsSide (G : SimpleGraph V) (S : Finset V) (root nbr : V) : Prop :=
  ∃ s ∈ S, RootedSide G root nbr s

/-- At most one component at each major vertex avoids the landmarks. -/
def MajorSideCondition (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ m, IsMajor G m → ∀ a b, G.Adj m a → G.Adj m b → a ≠ b →
    HitsSide G S m a ∨ HitsSide G S m b

omit [Fintype V] [DecidableEq V] in
theorem rootedSide_of_geodesic_extension
    (G : SimpleGraph V) (hT : G.IsTree) {r a m x : V}
    (ha : G.Adj r a) (hm : RootedSide G r a m) (hgeo : OnGeodesic G r x m) :
    RootedSide G r a x := by
  have ht : G.dist a x ≤ G.dist a m + G.dist m x := hT.connected.dist_triangle
  rcases hT.dist_eq_dist_add_one_of_adj x ha with h | h
  all_goals
    unfold RootedSide OnGeodesic at *
    simp only [SimpleGraph.dist_comm (G := G) (u := x)] at h
    omega

theorem rootedSide_of_geodesic_prefix
    (G : SimpleGraph V) (hT : G.IsTree) {r a l x : V}
    (ha : G.Adj r a) (hl : RootedSide G r a l)
    (hgeo : OnGeodesic G r l x) (hxr : x ≠ r) : RootedSide G r a x := by
  obtain ⟨b, hb, _⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hxr
  by_cases hba : b = a
  · simpa [hba] using hb.2
  · have hcross := onGeodesic_root_of_rootedSide_ne G hT hb.1 ha hba hb.2 hl
    have hpos := hT.connected.pos_dist_of_ne hxr.symm
    unfold OnGeodesic at hgeo hcross
    rw [SimpleGraph.dist_comm (G := G) (u := x) (v := r)] at hcross
    omega

theorem exists_two_neighbors_ne
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : V} (hm : IsMajor G m) (p : V) :
    ∃ a b, G.Adj m a ∧ G.Adj m b ∧ a ≠ b ∧ a ≠ p ∧ b ≠ p := by
  classical
  have hcard : 2 ≤ ((G.neighborFinset m).erase p).card := by
    have hdeg : 3 ≤ (G.neighborFinset m).card := hm
    rw [Finset.card_erase_eq_ite]
    split_ifs <;> omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset m).erase p).card)
  exact ⟨a, b, (SimpleGraph.mem_neighborFinset G m a).mp (Finset.mem_erase.mp ha).2,
    (SimpleGraph.mem_neighborFinset G m b).mp (Finset.mem_erase.mp hb).2,
    hab, (Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp hb).1⟩

/-- A side with no major vertex is a terminal branch of its major root. -/
theorem exists_terminalLeaf_on_side_of_no_major
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m a : V} (hm : IsMajor G m) (ha : G.Adj m a)
    (hno : ∀ z, RootedSide G m a z → ¬ IsMajor G z) :
    ∃ l, IsTerminalLeafFor G m l ∧ RootedSide G m a l := by
  obtain ⟨l, hl, hgeo⟩ := exists_leaf_beyond G hT ha.ne'
  have hside : RootedSide G m a l := rootedSide_of_onGeodesic G ha hgeo
  refine ⟨l, ⟨hl, hm, ?_, ?_⟩, hside⟩
  · intro hml
    exact not_rootedSide_self G ha (hml.symm ▸ hside)
  · intro z hz hzm
    obtain ⟨b, hb, _⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hzm
    have hab : a ≠ b := by
      intro heq
      exact hno z (heq.symm ▸ hb.2) hz
    have hcross := onGeodesic_root_of_rootedSide_ne G hT ha hb.1 hab hside hb.2
    have hpos := hT.connected.pos_dist_of_ne hzm.symm
    unfold OnGeodesic at hcross
    omega

theorem terminalBranch_missed_of_side_missed
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {S : Finset V} {m a l : V} (ha : G.Adj m a) (hl : RootedSide G m a l)
    (hmiss : ¬ HitsSide G S m a) : ¬ HitsTerminalBranch G S m l := by
  rintro ⟨s, hs, hbranch⟩
  exact hmiss ⟨s, hs, rootedSide_of_geodesic_prefix G hT ha hl hbranch.2.1 hbranch.2.2⟩

/-- A side without landmarks contains no major vertex. -/
theorem no_major_on_missed_side
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {S : Finset V} (hS : AllButOneTerminalBranches G S)
    {r a : V} (ha : G.Adj r a) (hmiss : ¬ HitsSide G S r a) :
    ∀ z, RootedSide G r a z → ¬ IsMajor G z := by
  classical
  intro z hz hzmajor
  let majors := (Finset.univ : Finset V).filter (fun m => RootedSide G r a m ∧ IsMajor G m)
  have hzmem : z ∈ majors := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz, hzmajor⟩
  obtain ⟨m, hm, hmax⟩ := majors.exists_max_image (G.dist r) ⟨z, hzmem⟩
  obtain ⟨hmside, hmmajor⟩ := (Finset.mem_filter.mp hm).2
  have hrm : r ≠ m := by
    intro heq
    exact not_rootedSide_self G ha (heq.symm ▸ hmside)
  obtain ⟨p, hp, _⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hrm
  have hchild (c : V) (hc : G.Adj m c) (hcp : c ≠ p) :
      ∀ x, RootedSide G m c x → OnGeodesic G r x m ∧ RootedSide G r a x := by
    intro x hx
    have hgeo := onGeodesic_root_of_rootedSide_ne G hT hp.1 hc hcp.symm hp.2 hx
    exact ⟨hgeo, rootedSide_of_geodesic_extension G hT ha hmside hgeo⟩
  have hno (c : V) (hc : G.Adj m c) (hcp : c ≠ p) :
      ∀ x, RootedSide G m c x → ¬ IsMajor G x := by
    intro x hx hxmajor
    obtain ⟨hgeo, hxside⟩ := hchild c hc hcp x hx
    have hxmem : x ∈ majors := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxside, hxmajor⟩
    have hle := hmax x hxmem
    have hxm : x ≠ m := by
      intro heq
      exact not_rootedSide_self G hc (heq ▸ hx)
    have hpos := hT.connected.pos_dist_of_ne hxm.symm
    unfold OnGeodesic at hgeo
    omega
  obtain ⟨b, c, hb, hc, hbc, hbp, hcp⟩ := exists_two_neighbors_ne G hmmajor p
  obtain ⟨l₁, ht₁, hl₁⟩ := exists_terminalLeaf_on_side_of_no_major G hT hmmajor hb (hno b hb hbp)
  obtain ⟨l₂, ht₂, hl₂⟩ := exists_terminalLeaf_on_side_of_no_major G hT hmmajor hc (hno c hc hcp)
  have hlne : l₁ ≠ l₂ := by
    intro heq
    exact hbc (rootedSide_neighbor_unique G hT hb hc hl₁ (heq.symm ▸ hl₂))
  have hmisschild (d : V) (hd : G.Adj m d) (hdp : d ≠ p) : ¬ HitsSide G S m d := by
    rintro ⟨s, hs, hside⟩
    exact hmiss ⟨s, hs, (hchild d hd hdp s hside).2⟩
  exact two_missed_branches_contradiction G hS ht₁ ht₂ hlne
    (isExteriorMajor_of_isTerminalLeafFor G ht₁)
    (terminalBranch_missed_of_side_missed G hT hb hl₁ (hmisschild b hb hbp))
    (terminalBranch_missed_of_side_missed G hT hc hl₂ (hmisschild c hc hcp))

theorem majorSideCondition_of_allButOneTerminalBranches
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {S : Finset V} (hS : AllButOneTerminalBranches G S) : MajorSideCondition G S := by
  classical
  intro m hm a b ha hb hab
  by_contra hnone
  have hmissA : ¬ HitsSide G S m a := fun h => hnone (Or.inl h)
  have hmissB : ¬ HitsSide G S m b := fun h => hnone (Or.inr h)
  obtain ⟨l₁, ht₁, hl₁⟩ := exists_terminalLeaf_on_side_of_no_major G hT hm ha
    (no_major_on_missed_side G hT hS ha hmissA)
  obtain ⟨l₂, ht₂, hl₂⟩ := exists_terminalLeaf_on_side_of_no_major G hT hm hb
    (no_major_on_missed_side G hT hS hb hmissB)
  have hlne : l₁ ≠ l₂ := by
    intro heq
    exact hab (rootedSide_neighbor_unique G hT ha hb hl₁ (heq.symm ▸ hl₂))
  exact two_missed_branches_contradiction G hS ht₁ ht₂ hlne
    (isExteriorMajor_of_isTerminalLeafFor G ht₁)
    (terminalBranch_missed_of_side_missed G hT ha hl₁ hmissA)
    (terminalBranch_missed_of_side_missed G hT hb hl₂ hmissB)

/-- Three tree geodesics have a common branching point (their median). -/
theorem exists_geodesic_median
    (G : SimpleGraph V) (hT : G.IsTree) (s x y : V) :
    ∃ m, OnGeodesic G x y m ∧ OnGeodesic G s x m ∧ OnGeodesic G s y m := by
  classical
  let candidates := (Finset.univ : Finset V).filter (fun m => OnGeodesic G x y m)
  have hx : x ∈ candidates := by simp [candidates, OnGeodesic]
  obtain ⟨m, hm, hmin⟩ := candidates.exists_min_image (G.dist s) ⟨x, hx⟩
  have hgeo : OnGeodesic G x y m := (Finset.mem_filter.mp hm).2
  have hproj (u v : V) (huv : OnGeodesic G u v m)
      (hmem : ∀ z, OnGeodesic G u v z → z ∈ candidates) : OnGeodesic G s u m := by
    by_cases hsm : s = m
    · simp [OnGeodesic, hsm]
    by_cases hum : u = m
    · simp [OnGeodesic, hum]
    obtain ⟨a, ha, _⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hum
    obtain ⟨b, hb, _⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hsm
    have hacand : a ∈ candidates := by
      apply hmem
      have htri : G.dist a v ≤ G.dist a m + G.dist m v := hT.connected.dist_triangle
      have htri' : G.dist u v ≤ G.dist u a + G.dist a v := hT.connected.dist_triangle
      have hadist : G.dist a m = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ha.1.symm
      have hside : G.dist m u = G.dist u a + 1 := by
        simpa [RootedSide, SimpleGraph.dist_comm (G := G) (u := a)] using ha.2
      unfold OnGeodesic at huv ⊢
      rw [SimpleGraph.dist_comm (G := G) (u := u) (v := m)] at huv
      omega
    have hab : a ≠ b := by
      intro heq
      have hside : G.dist s m = G.dist s a + 1 := by
        simpa [RootedSide, ← heq, SimpleGraph.dist_comm] using hb.2
      have hle := hmin a hacand
      omega
    exact onGeodesic_root_of_rootedSide_ne G hT hb.1 ha.1 hab.symm hb.2 ha.2
  refine ⟨m, hgeo, hproj x y hgeo ?_, hproj y x ?_ ?_⟩
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
  · simpa [OnGeodesic, SimpleGraph.dist_comm, Nat.add_comm] using hgeo
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by
      simpa [OnGeodesic, SimpleGraph.dist_comm, Nat.add_comm] using hz⟩

private theorem two_le_card_of_hitsSides
    (G : SimpleGraph V) (hT : G.IsTree) {S : Finset V} {m a b : V}
    (ha : G.Adj m a) (hb : G.Adj m b) (hab : a ≠ b)
    (hA : HitsSide G S m a) (hB : HitsSide G S m b) : 2 ≤ S.card := by
  obtain ⟨s, hs, hsa⟩ := hA
  obtain ⟨t, ht, htb⟩ := hB
  have hst : s ≠ t := by
    intro heq
    exact hab (rootedSide_neighbor_unique G hT ha hb hsa (heq.symm ▸ htb))
  exact Nat.succ_le_of_lt (Finset.one_lt_card.mpr ⟨s, hs, t, ht, hst⟩)

/-- Non-path trees need at least two landmarks under the component condition. -/
theorem two_le_card_of_majorSideCondition
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {S : Finset V} (hS : MajorSideCondition G S) (hmajor : ∃ m, IsMajor G m) :
    2 ≤ S.card := by
  classical
  obtain ⟨m, hm⟩ := hmajor
  have hpos : (G.neighborFinset m).Nonempty :=
    Finset.card_pos.mp (by have hdeg : 3 ≤ (G.neighborFinset m).card := hm; omega)
  obtain ⟨a, ha⟩ := hpos
  have ha' : G.Adj m a := (SimpleGraph.mem_neighborFinset G m a).mp ha
  obtain ⟨b, c, hb, hc, hbc, hba, hca⟩ := exists_two_neighbors_ne G hm a
  rcases hS m hm a b ha' hb hba.symm with hA | hB
  · rcases hS m hm b c hb hc hbc with hB | hC
    · exact two_le_card_of_hitsSides G hT ha' hb hba.symm hA hB
    · exact two_le_card_of_hitsSides G hT ha' hc hca.symm hA hC
  · rcases hS m hm a c ha' hc hca.symm with hA | hC
    · exact two_le_card_of_hitsSides G hT ha' hb hba.symm hA hB
    · exact two_le_card_of_hitsSides G hT hb hc hbc hB hC

/-- The component condition resolves arbitrary pairs once two landmarks are present. -/
theorem resolving_of_majorSideCondition
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {S : Finset V} (hS : MajorSideCondition G S) (hcard : 2 ≤ S.card) : Resolving G S := by
  classical
  intro x y hxy
  by_contra hsep
  have hcodes : ∀ s ∈ S, G.dist s x = G.dist s y := by
    intro s hs
    by_contra hne
    exact hsep ⟨s, hs, hne⟩
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨m, hgeo, hmx, hmy⟩ := exists_geodesic_median G hT s₀ x y
  have heq : G.dist m x = G.dist m y := by
    have h := hcodes s₀ hs₀
    unfold OnGeodesic at hmx hmy
    omega
  have hxm : x ≠ m := by
    intro he
    have hzero : G.dist m y = 0 := by simpa [he] using heq.symm
    exact hxy (he.trans (hT.connected.dist_eq_zero_iff.mp hzero))
  have hym : y ≠ m := by
    intro he
    have hzero : G.dist m x = 0 := by simpa [he] using heq
    exact hxy ((hT.connected.dist_eq_zero_iff.mp hzero).symm.trans he.symm)
  obtain ⟨a, ha, _⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hxm
  obtain ⟨b, hb, _⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hym
  have hab : a ≠ b := by
    intro he
    have htri : G.dist x y ≤ G.dist x a + G.dist a y := hT.connected.dist_triangle
    have hax : G.dist m x = G.dist x a + 1 := by
      simpa [RootedSide, SimpleGraph.dist_comm (G := G) (u := a)] using ha.2
    have hby : G.dist m y = G.dist a y + 1 := by simpa [RootedSide, ← he] using hb.2
    unfold OnGeodesic at hgeo
    rw [SimpleGraph.dist_comm (G := G) (u := x) (v := m)] at hgeo
    omega
  have hmiss (u v z : V) (hu : G.Adj m u) (hv : G.Adj m v) (huv : u ≠ v)
      (huz : RootedSide G m u z) (hvz : RootedSide G m v y)
      (hzy : G.dist m z = G.dist m y)
      (hcodes' : ∀ s ∈ S, G.dist s z = G.dist s y) : ¬ HitsSide G S m u := by
    rintro ⟨s, hs, hsu⟩
    have hcross := onGeodesic_root_of_rootedSide_ne G hT hu hv huv hsu hvz
    have ht : G.dist s z ≤ G.dist s u + G.dist u z := hT.connected.dist_triangle
    have hsm : G.dist s m = G.dist s u + 1 := by
      simpa [RootedSide, SimpleGraph.dist_comm] using hsu
    have hmz : G.dist m z = G.dist u z + 1 := huz
    have hc := hcodes' s hs
    unfold OnGeodesic at hcross
    omega
  have hmissA : ¬ HitsSide G S m a := hmiss a b x ha.1 hb.1 hab ha.2 hb.2 heq hcodes
  have hmissB : ¬ HitsSide G S m b := by
    rintro ⟨s, hs, hsb⟩
    have hcross := onGeodesic_root_of_rootedSide_ne G hT hb.1 ha.1 hab.symm hsb ha.2
    have ht : G.dist s y ≤ G.dist s b + G.dist b y := hT.connected.dist_triangle
    have hsm : G.dist s m = G.dist s b + 1 := by
      simpa [RootedSide, SimpleGraph.dist_comm] using hsb
    have hmy' : G.dist m y = G.dist b y + 1 := hb.2
    have hc := hcodes s hs
    unfold OnGeodesic at hcross
    omega
  obtain ⟨s, hs, hsm⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) m
  obtain ⟨c, hc, _⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hsm
  have hca : c ≠ a := fun he => hmissA ⟨s, hs, he ▸ hc.2⟩
  have hcb : c ≠ b := fun he => hmissB ⟨s, hs, he ▸ hc.2⟩
  have hmmajor : IsMajor G m := isMajor_of_three_neighbors G ha.1 hb.1 hc.1 hab hca.symm hcb.symm
  exact (hS m hmmajor a b ha.1 hb.1 hab).elim hmissA hmissB

/-- The missing converse of Lemma 4.11; existence of a major excludes paths. -/
theorem allButOneTerminalBranches_imp_resolving
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hmajor : ∃ m, IsMajor G m) {S : Finset V} (hS : AllButOneTerminalBranches G S) :
    Resolving G S := by
  have hside := majorSideCondition_of_allButOneTerminalBranches G hT hS
  exact resolving_of_majorSideCondition G hT hside (two_le_card_of_majorSideCondition G hT hside hmajor)

/-- The full standard-tree characterization, with non-pathness expressed by a major vertex. -/
theorem resolving_iff_allButOneTerminalBranches
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hmajor : ∃ m, IsMajor G m) (S : Finset V) :
    Resolving G S ↔ AllButOneTerminalBranches G S :=
  ⟨resolving_imp_allButOneTerminalBranches_of_isTree G hT,
    allButOneTerminalBranches_imp_resolving G hT hmajor⟩

omit [Fintype V] [DecidableEq V] in
theorem rootedSide_neighbors_ne_of_onGeodesic
    (G : SimpleGraph V) (hT : G.IsTree) {m a b x y : V}
    (_ha : G.Adj m a) (_hb : G.Adj m b)
    (hx : RootedSide G m a x) (hy : RootedSide G m b y)
    (hgeo : OnGeodesic G x y m) : a ≠ b := by
  intro heq
  have ht : G.dist x y ≤ G.dist x a + G.dist a y := hT.connected.dist_triangle
  have hx' : G.dist m x = G.dist x a + 1 := by
    simpa [RootedSide, SimpleGraph.dist_comm (G := G) (u := a)] using hx
  have hy' : G.dist m y = G.dist a y + 1 := by simpa [RootedSide, ← heq] using hy
  unfold OnGeodesic at hgeo
  rw [SimpleGraph.dist_comm (G := G) (u := x) (v := m)] at hgeo
  omega

theorem exists_major_of_three_leaves
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hleaves : HasAtLeastThreeLeaves G) : ∃ m, IsMajor G m := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
    (show 1 < (treeLeavesFor G).card by unfold HasAtLeastThreeLeaves at hleaves; omega)
  have hxleaf := (mem_treeLeavesFor G x).mp hx
  have hyleaf := (mem_treeLeavesFor G y).mp hy
  obtain ⟨z, hzleaf, hzx, hzy⟩ := exists_treeLeaf_ne_pair G hleaves hxleaf hyleaf hxy
  obtain ⟨m, hxygeo, hzxgeo, hzygeo⟩ := exists_geodesic_median G hT z x y
  have hnoLeaf (l a b : V) (hl : IsLeaf G l) (hla : l ≠ a) (hlb : l ≠ b)
      (hgeo : OnGeodesic G a b l) : False := by
    obtain ⟨p, hp, _⟩ := hT.connected.exists_path_of_dist a b
    exact not_isLeaf_of_internal_path G hp
      (mem_support_of_onGeodesic_shortest_path G hT hp hgeo) hla hlb hl
  have hxm : x ≠ m := by
    intro heq
    exact hnoLeaf x z y hxleaf hzx.symm hxy (heq.symm ▸ hzygeo)
  have hym : y ≠ m := by
    intro heq
    exact hnoLeaf y z x hyleaf hzy.symm hxy.symm (heq.symm ▸ hzxgeo)
  have hzm : z ≠ m := by
    intro heq
    exact hnoLeaf z x y hzleaf hzx hzy (heq.symm ▸ hxygeo)
  obtain ⟨a, ha, _⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hxm
  obtain ⟨b, hb, _⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hym
  obtain ⟨c, hc, _⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hzm
  exact ⟨m, isMajor_of_three_neighbors G ha.1 hb.1 hc.1
    (rootedSide_neighbors_ne_of_onGeodesic G hT ha.1 hb.1 ha.2 hb.2 hxygeo)
    (rootedSide_neighbors_ne_of_onGeodesic G hT hc.1 ha.1 hc.2 ha.2 hzxgeo).symm
    (rootedSide_neighbors_ne_of_onGeodesic G hT hc.1 hb.1 hc.2 hb.2 hzygeo).symm⟩

/-- Lemma 4.11 with non-pathness expressed by at least three leaves. -/
theorem resolving_iff_allButOneTerminalBranches_of_three_leaves
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hleaves : HasAtLeastThreeLeaves G) (S : Finset V) :
    Resolving G S ↔ AllButOneTerminalBranches G S :=
  resolving_iff_allButOneTerminalBranches G hT (exists_major_of_three_leaves G hT hleaves) S

end ProbMetricDimProof.Tree.Graph
