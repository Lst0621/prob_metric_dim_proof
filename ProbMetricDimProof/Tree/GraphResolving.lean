import ProbMetricDimProof.Tree.StandardResolvingPolynomial
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option linter.unusedSectionVars false
set_option linter.checkUnivs false

/-!
# Graph-facing resolving notions for trees

This file connects the abstract resolving-polynomial API to Mathlib's
`SimpleGraph` API.  The central resolver system is the ordinary graph metric:
a vertex `s` observes an object vertex `v` by the graph distance `G.dist s v`.

The terminal-branch definitions below are phrased directly in graph language;
they are intended as the graph side of the standard tree theorem.  The
polynomial product is indexed by exterior major vertices: major vertices that
have at least one terminal leaf.  The stronger all-major formulation is kept
separately below, since it is a common way to state the resolving-set
characterization.
-/

namespace ProbMetricDimProof
namespace Tree
namespace Graph

open SimpleGraph Walk

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordinary vertex resolving system of a graph, using graph distance. -/
noncomputable def resolverSystem (G : SimpleGraph V) : ResolverSystem V V where
  dist := fun s v => G.dist s v

/-- A standard resolving set in a graph. -/
def Resolving (G : SimpleGraph V) (S : Finset V) : Prop :=
  (resolverSystem G).Resolving S

noncomputable instance resolving.decidablePred (G : SimpleGraph V) :
    DecidablePred (Resolving G) := by
  classical
  infer_instance

theorem resolving_iff (G : SimpleGraph V) (S : Finset V) :
    Resolving G S ↔
      ∀ x y : V, x ≠ y -> ∃ s, s ∈ S ∧ G.dist s x ≠ G.dist s y := by
  rfl

/-- Ordinary graph resolving families are upward closed. -/
theorem resolving_upwardClosed (G : SimpleGraph V) :
    UpwardClosed (Resolving G) :=
  ResolverSystem.resolving_upwardClosed (resolverSystem G)

/-- The standard resolving polynomial of a graph. -/
noncomputable def resolvingPolynomial (G : SimpleGraph V) : Polynomial Int :=
  by
    classical
    exact ProbMetricDimProof.resolvingPolynomial V (Resolving G)

/-- A leaf is a vertex of degree one. -/
def IsLeaf (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  G.degree v = 1

instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (IsLeaf G) := fun v => by
  unfold IsLeaf
  infer_instance

/-- All leaves of the graph. -/
noncomputable def treeLeavesFor (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (IsLeaf G)

@[simp]
theorem mem_treeLeavesFor (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ treeLeavesFor G ↔ IsLeaf G v := by
  classical
  simp [treeLeavesFor]

/-- The tree has at least three leaves in total (paths are excluded). -/
def HasAtLeastThreeLeaves (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  3 ≤ (treeLeavesFor G).card

/-- From at least three global leaves, extract a leaf distinct from two given ones. -/
theorem exists_treeLeaf_ne_pair
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hleaves : HasAtLeastThreeLeaves G) {l₁ l₂ : V}
    (hl₁ : IsLeaf G l₁) (hl₂ : IsLeaf G l₂) (hlne : l₁ ≠ l₂) :
    ∃ l, IsLeaf G l ∧ l ≠ l₁ ∧ l ≠ l₂ := by
  classical
  unfold HasAtLeastThreeLeaves at hleaves
  have hsub : ({l₁, l₂} : Finset V) ⊆ treeLeavesFor G := by
    intro l hl
    rw [mem_treeLeavesFor]
    rcases Finset.mem_insert.mp hl with rfl | hl'
    · exact hl₁
    · rwa [Finset.mem_singleton.mp hl']
  have hpos : 0 < (treeLeavesFor G \ {l₁, l₂}).card := by
    have h := Finset.card_sdiff_of_subset hsub
    have hpair : ({l₁, l₂} : Finset V).card = 2 := by simp [hlne]
    rw [hpair] at h
    omega
  obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff, mem_treeLeavesFor] at hl
  obtain ⟨hlleaf, hlnot⟩ := hl
  have hne1 : l ≠ l₁ := by
    intro heq
    apply hlnot
    simpa [heq]
  have hne2 : l ≠ l₂ := by
    intro heq
    apply hlnot
    simpa [heq, Finset.mem_insert]
  exact ⟨l, hlleaf, hne1, hne2⟩

/-- A major vertex is a vertex of degree at least three. -/
def IsMajor (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  3 ≤ G.degree v

/-- Three pairwise distinct neighbors make a vertex major. -/
theorem isMajor_of_three_neighbors
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsMajor G v := by
  classical
  unfold IsMajor
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    simp [hab, hac, hbc]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc
    3 = ({a, b, c} : Finset V).card := hcard.symm
    _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub

/-- Two distinct neighbors give degree at least two. -/
theorem two_le_degree_of_two_neighbors
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    2 ≤ G.degree v := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hcard : ({a, b} : Finset V).card = 2 := by
    simp [hab]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc
    2 = ({a, b} : Finset V).card := hcard.symm
    _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub

/-- `x` lies on a geodesic from `a` to `b`.

For trees this is the same as saying that `x` is on the unique `a`--`b` path. -/
def OnGeodesic (G : SimpleGraph V) (a b x : V) : Prop :=
  G.dist a x + G.dist x b = G.dist a b

/-- The side of an oriented edge `root -- nbr` in a tree, expressed purely in
the graph metric: `x` is on the `nbr` side when the shortest path from `root`
to `x` starts by crossing to `nbr`. -/
def RootedSide (G : SimpleGraph V) (root nbr x : V) : Prop :=
  G.dist root x = G.dist nbr x + 1

/-- Any vertex on a shortest walk satisfies the geodesic distance equality. -/
theorem onGeodesic_of_mem_shortest_walk
    (G : SimpleGraph V) {a b x : V} {p : G.Walk a b}
    (hp : p.length = G.dist a b) (hx : x ∈ p.support) :
    OnGeodesic G a b x := by
  unfold OnGeodesic
  have htake :
      (p.takeUntil x hx).length = G.dist a x :=
    SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_takeUntil hx)
  have hdrop :
      (p.dropUntil x hx).length = G.dist x b :=
    SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_dropUntil hx)
  have hsplit :
      (p.takeUntil x hx).length + (p.dropUntil x hx).length = p.length := by
    calc
      (p.takeUntil x hx).length + (p.dropUntil x hx).length =
          ((p.takeUntil x hx).append (p.dropUntil x hx)).length := by
            rw [SimpleGraph.Walk.length_append]
      _ = p.length := by rw [p.take_spec hx]
  omega

/-- The endpoint `nbr` lies on its own side of the oriented edge
`root -- nbr`. -/
theorem rootedSide_self_of_adj
    (G : SimpleGraph V) {root nbr : V} (hadj : G.Adj root nbr) :
    RootedSide G root nbr nbr := by
  unfold RootedSide
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, SimpleGraph.dist_self]

/-- In a tree, the rooted-side predicate is equivalent to saying that a chosen
shortest path from `root` starts with the neighbor `nbr`. -/
theorem rootedSide_iff_snd_eq_of_shortest_path
    (G : SimpleGraph V) (hT : G.IsTree)
    {root nbr x : V} (hadj : G.Adj root nbr) {p : G.Walk root x}
    (hpPath : p.IsPath) (hpLen : p.length = G.dist root x)
    (hx : x ≠ root) :
    RootedSide G root nbr x ↔ p.snd = nbr := by
  classical
  constructor
  · intro hside
    obtain ⟨q, hqPath, hqLen⟩ := hT.connected.exists_path_of_dist nbr x
    let r : G.Walk root x := hadj.toWalk.append q
    have hrLen : r.length = G.dist root x := by
      unfold RootedSide at hside
      change (hadj.toWalk.append q).length = G.dist root x
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, hqLen, hside]
      omega
    have hrPath : r.IsPath := r.isPath_of_length_eq_dist hrLen
    have hpEq : p = r :=
      (hT.existsUnique_path root x).unique hpPath hrPath
    rw [hpEq]
    simp [r]
  · intro hsnd
    have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hx.symm
    have htailLen :
        p.tail.length = G.dist nbr x := by
      have htailLen' :
          p.tail.length = G.dist p.snd x :=
        SimpleGraph.length_eq_dist_of_subwalk hpLen
          ((SimpleGraph.Walk.isSubwalk_drop p 1) :
            p.tail.IsSubwalk p)
      simpa [hsnd] using htailLen'
    have htailAdd : p.tail.length + 1 = p.length :=
      p.length_tail_add_one hnil
    unfold RootedSide
    rw [← hpLen, ← htailLen]
    exact htailAdd.symm

/-- A vertex on a rooted side has the edge-neighbor on the root--vertex
geodesic. -/
theorem onGeodesic_of_rootedSide
    (G : SimpleGraph V) {root nbr x : V} (hadj : G.Adj root nbr)
    (hside : RootedSide G root nbr x) :
    OnGeodesic G root x nbr := by
  unfold RootedSide at hside
  unfold OnGeodesic
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
  omega

/-- For an adjacent neighbor, being on the root--vertex geodesic is the same
metric statement as belonging to that neighbor's rooted side. -/
theorem rootedSide_of_onGeodesic
    (G : SimpleGraph V) {root nbr x : V} (hadj : G.Adj root nbr)
    (hgeo : OnGeodesic G root x nbr) :
    RootedSide G root nbr x := by
  unfold OnGeodesic at hgeo
  unfold RootedSide
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hgeo
  omega

/-- The root itself does not lie on any neighbor-side of an oriented edge. -/
theorem not_rootedSide_self
    (G : SimpleGraph V) {root nbr : V} (hadj : G.Adj root nbr) :
    ¬ RootedSide G root nbr root := by
  intro hside
  unfold RootedSide at hside
  rw [SimpleGraph.dist_self,
    SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm] at hside
  omega

/-- Rooted-side membership is the same metric condition as lying on the
root--vertex geodesic through an adjacent neighbor. -/
theorem rootedSide_iff_onGeodesic
    (G : SimpleGraph V) {root nbr x : V} (hadj : G.Adj root nbr) :
    RootedSide G root nbr x ↔ OnGeodesic G root x nbr :=
  ⟨onGeodesic_of_rootedSide G hadj, rootedSide_of_onGeodesic G hadj⟩

/-- Neighbor-sides at a fixed root are disjoint in a tree. -/
theorem rootedSide_neighbor_unique
    (G : SimpleGraph V) (hT : G.IsTree)
    {root nbr₁ nbr₂ x : V}
    (hadj₁ : G.Adj root nbr₁) (hadj₂ : G.Adj root nbr₂)
    (hside₁ : RootedSide G root nbr₁ x)
    (hside₂ : RootedSide G root nbr₂ x) :
    nbr₁ = nbr₂ := by
  classical
  by_cases hx : x = root
  · subst x
    exact False.elim (not_rootedSide_self G hadj₁ hside₁)
  · obtain ⟨p, hpPath, hpLen⟩ := hT.connected.exists_path_of_dist root x
    have hsnd₁ :
        p.snd = nbr₁ :=
      (rootedSide_iff_snd_eq_of_shortest_path G hT hadj₁
        hpPath hpLen hx).mp hside₁
    have hsnd₂ :
        p.snd = nbr₂ :=
      (rootedSide_iff_snd_eq_of_shortest_path G hT hadj₂
        hpPath hpLen hx).mp hside₂
    exact hsnd₁.symm.trans hsnd₂

/-- In a tree, every vertex different from the root lies on exactly one
neighbor-side. -/
theorem existsUnique_rootedSide_neighbor_of_ne
    (G : SimpleGraph V) (hT : G.IsTree) {root x : V} (hx : x ≠ root) :
    ∃! nbr, G.Adj root nbr ∧ RootedSide G root nbr x := by
  classical
  obtain ⟨p, hpPath, hpLen⟩ := hT.connected.exists_path_of_dist root x
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hx.symm
  let nbr := p.snd
  have hadj : G.Adj root nbr := p.adj_snd hnil
  have hside : RootedSide G root nbr x :=
    (rootedSide_iff_snd_eq_of_shortest_path G hT hadj hpPath hpLen hx).mpr rfl
  refine ⟨nbr, ⟨hadj, hside⟩, fun y hy => ?_⟩
  rcases hy with ⟨hadj', hside'⟩
  exact (rootedSide_neighbor_unique G hT
    (root := root) (nbr₁ := nbr) (nbr₂ := y) (x := x)
    hadj hadj' hside hside').symm

/-- In a tree, the adjacent neighbor of the root on the root--`x` geodesic is
unique. -/
theorem onGeodesic_adj_neighbor_unique
    (G : SimpleGraph V) (hT : G.IsTree)
    {root x y₁ y₂ : V}
    (hadj₁ : G.Adj root y₁) (hadj₂ : G.Adj root y₂)
    (hgeo₁ : OnGeodesic G root x y₁) (hgeo₂ : OnGeodesic G root x y₂) :
    y₁ = y₂ :=
  rootedSide_neighbor_unique G hT hadj₁ hadj₂
    (rootedSide_of_onGeodesic G hadj₁ hgeo₁)
    (rootedSide_of_onGeodesic G hadj₂ hgeo₂)

/-- Every non-root vertex has a unique adjacent neighbor of the root on its
shortest path from the root. -/
theorem existsUnique_onGeodesic_adj_neighbor_of_ne
    (G : SimpleGraph V) (hT : G.IsTree) {root x : V} (hx : x ≠ root) :
    ∃! y, G.Adj root y ∧ OnGeodesic G root x y := by
  classical
  obtain ⟨nbr, ⟨hadj, hside⟩, hunique⟩ :=
    existsUnique_rootedSide_neighbor_of_ne G hT hx
  refine ⟨nbr, ⟨hadj, (rootedSide_iff_onGeodesic G hadj).mp hside⟩, ?_⟩
  intro y hy
  rcases hy with ⟨hadj', hgeo'⟩
  exact hunique y ⟨hadj', (rootedSide_iff_onGeodesic G hadj').mpr hgeo'⟩

/-- In a tree, the distance equality defining `OnGeodesic` puts the vertex on
the unique shortest path. -/
theorem mem_support_of_onGeodesic_shortest_path
    (G : SimpleGraph V) (hT : G.IsTree)
    {a b x : V} {p : G.Walk a b}
    (hpPath : p.IsPath) (hgeo : OnGeodesic G a b x) :
    x ∈ p.support := by
  classical
  obtain ⟨q₁, _hq₁Path, hq₁Len⟩ := hT.connected.exists_path_of_dist a x
  obtain ⟨q₂, _hq₂Path, hq₂Len⟩ := hT.connected.exists_path_of_dist x b
  have hAppendLen : (q₁.append q₂).length = G.dist a b := by
    unfold OnGeodesic at hgeo
    rw [SimpleGraph.Walk.length_append, hq₁Len, hq₂Len]
    exact hgeo
  have hAppendPath : (q₁.append q₂).IsPath :=
    (q₁.append q₂).isPath_of_length_eq_dist hAppendLen
  have hpEq : p = q₁.append q₂ :=
    (hT.existsUnique_path a b).unique hpPath hAppendPath
  rw [hpEq, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inr q₂.start_mem_support

/-- An internal vertex of a simple path with an off-path neighbor has degree at
least three. -/
theorem isMajor_of_internal_path_offpath_neighbor
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b z y : V} {p : G.Walk a b} (hp : p.IsPath)
    (hz : z ∈ p.support) (hza : z ≠ a) (hzb : z ≠ b)
    (hadj : G.Adj z y) (hy : y ∉ p.support) :
    IsMajor G z := by
  classical
  let q₁ : G.Walk a z := p.takeUntil z hz
  let q₂ : G.Walk z b := p.dropUntil z hz
  have hq₁ : ¬ q₁.Nil := SimpleGraph.Walk.not_nil_of_ne hza.symm
  have hq₂ : ¬ q₂.Nil := SimpleGraph.Walk.not_nil_of_ne hzb
  let u : V := q₁.penultimate
  let w : V := q₂.snd
  have huq₁ : u ∈ q₁.support :=
    List.mem_of_mem_dropLast (q₁.penultimate_mem_dropLast_support hq₁)
  have hwq₂ : w ∈ q₂.support :=
    List.mem_of_mem_tail (q₂.snd_mem_tail_support hq₂)
  have hup : u ∈ p.support :=
    p.support_takeUntil_subset_support hz huq₁
  have hwp : w ∈ p.support :=
    p.support_dropUntil_subset_support hz hwq₂
  have huw : u ≠ w := by
    have hpq : (q₁.append q₂).IsPath := by
      change ((p.takeUntil z hz).append (p.dropUntil z hz)).IsPath
      rw [p.take_spec hz]
      exact hp
    exact hpq.ne_of_mem_support_of_append (q := q₂)
      ((q₂.adj_snd hq₂).ne') huq₁ hwq₂
  have huy : u ≠ y := fun h => hy (h ▸ hup)
  have hwy : w ≠ y := fun h => hy (h ▸ hwp)
  exact isMajor_of_three_neighbors G
    ((q₁.adj_penultimate hq₁).symm)
    (q₂.adj_snd hq₂)
    hadj
    huw huy hwy

/-- An internal vertex of a simple path is not a leaf. -/
theorem not_isLeaf_of_internal_path
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b z : V} {p : G.Walk a b} (hp : p.IsPath)
    (hz : z ∈ p.support) (hza : z ≠ a) (hzb : z ≠ b) :
    ¬ IsLeaf G z := by
  classical
  intro hleaf
  let q₁ : G.Walk a z := p.takeUntil z hz
  let q₂ : G.Walk z b := p.dropUntil z hz
  have hq₁ : ¬ q₁.Nil := SimpleGraph.Walk.not_nil_of_ne hza.symm
  have hq₂ : ¬ q₂.Nil := SimpleGraph.Walk.not_nil_of_ne hzb
  let u : V := q₁.penultimate
  let w : V := q₂.snd
  have huq₁ : u ∈ q₁.support :=
    List.mem_of_mem_dropLast (q₁.penultimate_mem_dropLast_support hq₁)
  have hwq₂ : w ∈ q₂.support :=
    List.mem_of_mem_tail (q₂.snd_mem_tail_support hq₂)
  have huw : u ≠ w := by
    have hpq : (q₁.append q₂).IsPath := by
      change ((p.takeUntil z hz).append (p.dropUntil z hz)).IsPath
      rw [p.take_spec hz]
      exact hp
    exact hpq.ne_of_mem_support_of_append (q := q₂)
      ((q₂.adj_snd hq₂).ne') huq₁ hwq₂
  have hdeg : 2 ≤ G.degree z :=
    two_le_degree_of_two_neighbors G
      ((q₁.adj_penultimate hq₁).symm)
      (q₂.adj_snd hq₂)
      huw
  unfold IsLeaf at hleaf
  omega

/-- A leaf `l` is terminal for a major vertex `m` if `m` is the unique closest
major vertex to `l`.  The strict inequality encodes uniqueness. -/
def IsTerminalLeafFor (G : SimpleGraph V) [DecidableRel G.Adj]
    (m l : V) : Prop :=
  IsLeaf G l ∧ IsMajor G m ∧ m ≠ l ∧
    ∀ m' : V, IsMajor G m' -> m' ≠ m -> G.dist l m < G.dist l m'

/-- A vertex on the terminal branch from `m` to `l`.  The major vertex itself is
not counted as part of the branch, but the leaf and internal branch vertices
are. -/
def TerminalBranchVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (m l x : V) : Prop :=
  IsTerminalLeafFor G m l ∧ OnGeodesic G m l x ∧ x ≠ m

/-- Internal vertices on a terminal branch have no off-branch neighbors. -/
theorem neighbor_mem_terminal_geodesic_of_internal
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l z y : V} {p : G.Walk m l}
    (hterm : IsTerminalLeafFor G m l)
    (hpPath : p.IsPath) (hpLen : p.length = G.dist m l)
    (hz : z ∈ p.support) (hzm : z ≠ m) (hzl : z ≠ l)
    (hadj : G.Adj z y) :
    y ∈ p.support := by
  classical
  by_contra hy
  have hzMajor : IsMajor G z :=
    isMajor_of_internal_path_offpath_neighbor G hpPath hz hzm hzl hadj hy
  have hgeo : OnGeodesic G m l z :=
    onGeodesic_of_mem_shortest_walk G hpLen hz
  have hdist_z_l_lt : G.dist z l < G.dist m l := by
    unfold OnGeodesic at hgeo
    have hpos : 0 < G.dist m z :=
      hT.connected.pos_dist_of_ne hzm.symm
    omega
  have hdist_l_z_lt : G.dist l z < G.dist l m := by
    simpa [SimpleGraph.dist_comm] using hdist_z_l_lt
  have hdist_l_m_lt : G.dist l m < G.dist l z :=
    hterm.2.2.2 z hzMajor hzm
  omega

/-- If `x` is the first vertex on a terminal branch and a vertex `s` is
closer to `x` than to the major `m`, then `s` lies on that terminal branch. -/
theorem terminalBranchVertex_of_dist_eq_adjacent_terminalBranch
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l x s : V}
    (hterm : IsTerminalLeafFor G m l)
    (hxAdj : G.Adj m x)
    (hxBranch : TerminalBranchVertex G m l x)
    (hcloser : G.dist s m = G.dist s x + 1) :
    TerminalBranchVertex G m l s := by
  classical
  obtain ⟨p, hpPath, hpLen⟩ := hT.connected.exists_path_of_dist m l
  have hxp : x ∈ p.support :=
    mem_support_of_onGeodesic_shortest_path G hT hpPath hxBranch.2.1
  have hsm : s ≠ m := by
    intro hsm'
    subst s
    have hpos : 0 < G.dist m x :=
      hT.connected.pos_dist_of_ne hxAdj.ne
    rw [SimpleGraph.dist_self] at hcloser
    omega
  have hsp : s ∈ p.support := by
    by_contra hsNot
    obtain ⟨r, _hrPath, hrLen⟩ := hT.connected.exists_path_of_dist x s
    let q : G.Walk m s := hxAdj.toWalk.append r
    have hqLen : q.length = G.dist m s := by
      have hcloser' : G.dist m s = G.dist x s + 1 := by
        simpa [SimpleGraph.dist_comm, Nat.add_comm] using hcloser
      change (hxAdj.toWalk.append r).length = G.dist m s
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, hrLen, hcloser']
      omega
    have hqPath : q.IsPath := q.isPath_of_length_eq_dist hqLen
    have hqSnd : q.snd = x := by
      simp [q]
    obtain ⟨d, hdq, hdfst, hdsnd⟩ :=
      q.exists_boundary_dart {v | v ∈ p.support} p.start_mem_support hsNot
    have hfst_ne_m : d.fst ≠ m := by
      intro hfst
      have hmemEdge : s(m, d.snd) ∈ q.edges := by
        have hdedge : d.edge ∈ q.edges := by
          change d.edge ∈ q.darts.map SimpleGraph.Dart.edge
          exact List.mem_map.mpr ⟨d, hdq, rfl⟩
        have hdeq : d.edge = s(m, d.snd) := by
          rw [SimpleGraph.Dart.edge, hfst]
        exact hdeq ▸ hdedge
      have hsnd_eq_q : d.snd = q.snd := hqPath.eq_snd_of_mem_edges hmemEdge
      have hsnd_eq_x : d.snd = x := hsnd_eq_q.trans hqSnd
      exact hdsnd (by simpa [hsnd_eq_x] using hxp)
    have hfst_ne_l : d.fst ≠ l := by
      intro hfst
      have hpNonNil : ¬ p.Nil :=
        SimpleGraph.Walk.not_nil_of_ne hterm.2.2.1
      have hpredAdj : G.Adj l p.penultimate :=
        by simpa [hfst] using (p.adj_penultimate hpNonNil).symm
      have hpredMem : p.penultimate ∈ p.support :=
        List.mem_of_mem_dropLast (p.penultimate_mem_dropLast_support hpNonNil)
      obtain ⟨u, huAdj, huUnique⟩ :=
        SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hterm.1
      have hyAdj : G.Adj l d.snd := by simpa [hfst] using d.adj
      have hyEq : d.snd = u := huUnique d.snd hyAdj
      have hpredEq : p.penultimate = u := huUnique p.penultimate hpredAdj
      exact hdsnd (by simpa [hyEq, hpredEq] using hpredMem)
    have hsndMem : d.snd ∈ p.support :=
      neighbor_mem_terminal_geodesic_of_internal G hT hterm hpPath hpLen
        hdfst hfst_ne_m hfst_ne_l d.adj
    exact hdsnd hsndMem
  exact ⟨hterm, onGeodesic_of_mem_shortest_walk G hpLen hsp, hsm⟩

/-- A terminal leaf cannot be a proper internal point of another terminal branch
from the same major. -/
theorem terminalLeaf_eq_of_terminalBranchVertex
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l₁ l₂ : V}
    (hterm₂ : IsTerminalLeafFor G m l₂)
    (hbranch : TerminalBranchVertex G m l₁ l₂) :
    l₁ = l₂ := by
  classical
  by_contra hne
  obtain ⟨p, hpPath, _hpLen⟩ := hT.connected.exists_path_of_dist m l₁
  have hl₂p : l₂ ∈ p.support :=
    mem_support_of_onGeodesic_shortest_path G hT hpPath hbranch.2.1
  have hl₂_ne_m : l₂ ≠ m := hterm₂.2.2.1.symm
  have hl₂_ne_l₁ : l₂ ≠ l₁ := fun h => hne h.symm
  exact (not_isLeaf_of_internal_path G hpPath hl₂p hl₂_ne_m hl₂_ne_l₁)
    hterm₂.1

/-- On a shortest path, equal distance from the start forces equal vertices. -/
theorem eq_of_onGeodesic_dist_eq
    (G : SimpleGraph V) (hT : G.IsTree)
    {a b x y : V} (hax : OnGeodesic G a b x) (hay : OnGeodesic G a b y)
    (hdist : G.dist a x = G.dist a y) :
    x = y := by
  classical
  obtain ⟨p, hpPath, hpLen⟩ := hT.connected.exists_path_of_dist a b
  have hx : x ∈ p.support :=
    mem_support_of_onGeodesic_shortest_path G hT hpPath hax
  have hy : y ∈ p.support :=
    mem_support_of_onGeodesic_shortest_path G hT hpPath hay
  have hxLen : (p.takeUntil x hx).length = G.dist a x :=
    SimpleGraph.length_eq_dist_of_subwalk hpLen
      (p.isSubwalk_takeUntil hx)
  have hyLen : (p.takeUntil y hy).length = G.dist a y :=
    SimpleGraph.length_eq_dist_of_subwalk hpLen
      (p.isSubwalk_takeUntil hy)
  calc
    x = p.getVert (p.takeUntil x hx).length := (getVert_length_takeUntil hx).symm
    _ = p.getVert (p.takeUntil y hy).length := by rw [hxLen, hyLen, hdist]
    _ = y := getVert_length_takeUntil hy

/-- Two distinct terminal leaves of the same major have different first-step
neighbors on the major-to-leaf paths. -/
theorem adj_terminalBranchVertex_ne_of_terminalLeaf_ne
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l₁ l₂ x₁ x₂ : V}
    (hterm₁ : IsTerminalLeafFor G m l₁)
    (hterm₂ : IsTerminalLeafFor G m l₂)
    (hlne : l₁ ≠ l₂)
    (hx₁ : G.Adj m x₁) (hx₁Branch : TerminalBranchVertex G m l₁ x₁)
    (hx₂ : G.Adj m x₂) (hx₂Branch : TerminalBranchVertex G m l₂ x₂) :
    x₁ ≠ x₂ := by
  intro heq
  have hcloser₂ : G.dist l₂ m = G.dist l₂ x₂ + 1 := by
    have hgeo₂ := hx₂Branch.2.1
    unfold OnGeodesic at hgeo₂
    have hmx₂ : G.dist m x₂ = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hx₂
    rw [hmx₂] at hgeo₂
    rw [SimpleGraph.dist_comm (G := G) (u := l₂) (v := m),
      SimpleGraph.dist_comm (G := G) (u := l₂) (v := x₂)]
    omega
  have hcloser₂' : G.dist l₂ m = G.dist l₂ x₁ + 1 := by
    simpa [heq] using hcloser₂
  have hbranch₁₂ : TerminalBranchVertex G m l₁ l₂ :=
    terminalBranchVertex_of_dist_eq_adjacent_terminalBranch G hT
      hterm₁ hx₁ hx₁Branch hcloser₂'
  exact hlne (terminalLeaf_eq_of_terminalBranchVertex G hT hterm₂ hbranch₁₂)

/-- The first vertex on a terminal branch adjacent to the major is unique. -/
theorem adj_terminalBranchVertex_unique
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l x y : V} (_hterm : IsTerminalLeafFor G m l)
    (hx : TerminalBranchVertex G m l x) (hy : TerminalBranchVertex G m l y)
    (hxAdj : G.Adj m x) (hyAdj : G.Adj m y) :
    x = y := by
  obtain ⟨p, hpPath, hpLen⟩ := hT.connected.exists_path_of_dist m l
  have hxMem := mem_support_of_onGeodesic_shortest_path G hT hpPath hx.2.1
  have hyMem := mem_support_of_onGeodesic_shortest_path G hT hpPath hy.2.1
  have hxLen : (p.takeUntil x hxMem).length = G.dist m x :=
    SimpleGraph.length_eq_dist_of_subwalk hpLen (p.isSubwalk_takeUntil hxMem)
  have hyLen : (p.takeUntil y hyMem).length = G.dist m y :=
    SimpleGraph.length_eq_dist_of_subwalk hpLen (p.isSubwalk_takeUntil hyMem)
  have h1x : G.dist m x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxAdj
  have h1y : G.dist m y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hyAdj
  calc
    x = p.getVert (p.takeUntil x hxMem).length := (getVert_length_takeUntil hxMem).symm
    _ = p.getVert 1 := by rw [hxLen, h1x]
    _ = p.getVert (p.takeUntil y hyMem).length := by rw [hyLen, h1y]
    _ = y := getVert_length_takeUntil hyMem

/-- In a tree, shortest paths from a root to vertices on different neighbor-sides
meet only at the root. -/
theorem not_mem_support_intersection_of_rootedSide_ne
    (G : SimpleGraph V) (hT : G.IsTree)
    {root nbr₁ nbr₂ s x w : V}
    (hadj₁ : G.Adj root nbr₁) (hadj₂ : G.Adj root nbr₂)
    (hnbr : nbr₁ ≠ nbr₂)
    (hside₁ : RootedSide G root nbr₁ s)
    (hside₂ : RootedSide G root nbr₂ x)
    (hw : w ≠ root)
    {p : G.Walk root s} (hpPath : p.IsPath) (hpLen : p.length = G.dist root s)
    (hw₁ : w ∈ p.support)
    {q : G.Walk root x} (hqPath : q.IsPath) (hqLen : q.length = G.dist root x)
    (hw₂ : w ∈ q.support) :
    False := by
  classical
  have hsne : s ≠ root := by
    intro hsm
    subst hsm
    exact not_rootedSide_self G hadj₁ hside₁
  have hxne : x ≠ root := by
    intro hxm
    subst hxm
    exact not_rootedSide_self G hadj₂ hside₂
  have hsnd₁ : p.snd = nbr₁ :=
    (rootedSide_iff_snd_eq_of_shortest_path G hT hadj₁ hpPath hpLen hsne).mp hside₁
  have hsnd₂ : q.snd = nbr₂ :=
    (rootedSide_iff_snd_eq_of_shortest_path G hT hadj₂ hqPath hqLen hxne).mp hside₂
  let pr := p.takeUntil w hw₁
  let qr := q.takeUntil w hw₂
  have hrPath₁ : pr.IsPath := hpPath.takeUntil hw₁
  have hrPath₂ : qr.IsPath := hqPath.takeUntil hw₂
  have hrLen₁ : pr.length = G.dist root w :=
    SimpleGraph.length_eq_dist_of_subwalk hpLen (p.isSubwalk_takeUntil hw₁)
  have hrLen₂ : qr.length = G.dist root w :=
    SimpleGraph.length_eq_dist_of_subwalk hqLen (q.isSubwalk_takeUntil hw₂)
  have hpEq : pr = qr :=
    (hT.existsUnique_path root w).unique hrPath₁ (by simpa [hrLen₁] using hrPath₂)
  have hsnd_eq : pr.snd = qr.snd := congrArg SimpleGraph.Walk.snd hpEq
  rw [SimpleGraph.Walk.snd_takeUntil hw, SimpleGraph.Walk.snd_takeUntil hw,
    hsnd₁, hsnd₂] at hsnd_eq
  exact hnbr hsnd_eq

/-- If two vertices lie on different neighbor-sides of a root in a tree, the root
lies on their geodesic. -/
theorem onGeodesic_root_of_rootedSide_ne
    (G : SimpleGraph V) (hT : G.IsTree)
    {root nbr₁ nbr₂ s x : V}
    (hadj₁ : G.Adj root nbr₁) (hadj₂ : G.Adj root nbr₂)
    (hnbr : nbr₁ ≠ nbr₂)
    (hside₁ : RootedSide G root nbr₁ s)
    (hside₂ : RootedSide G root nbr₂ x) :
    OnGeodesic G s x root := by
  classical
  unfold OnGeodesic
  obtain ⟨ps, hpPath, hpLen⟩ := hT.connected.exists_path_of_dist root s
  obtain ⟨px, hqPath, hqLen⟩ := hT.connected.exists_path_of_dist root x
  obtain ⟨r, hrPath, hrLen⟩ := hT.connected.exists_path_of_dist s x
  have hsne : s ≠ root := by
    intro hsm
    subst hsm
    exact not_rootedSide_self G hadj₁ hside₁
  have hxne : x ≠ root := by
    intro hxm
    subst hxm
    exact not_rootedSide_self G hadj₂ hside₂
  have hqNonNil : ¬ px.Nil := Walk.not_nil_of_ne hxne.symm
  have hdisj : ps.reverse.support.Disjoint px.support.tail := by
    intro w hwRev hwTail
    by_cases hw : w = root
    · rw [hw] at hwTail
      have hnodup := hqPath.support_nodup
      cases px with
      | nil => exact hqNonNil Walk.nil_nil
      | cons hadj p =>
          simp only [Walk.support, List.nodup_cons] at hnodup hwTail ⊢
          exact hnodup.1 hwTail
    · exact not_mem_support_intersection_of_rootedSide_ne G hT hadj₁ hadj₂ hnbr
        hside₁ hside₂ hw hpPath hpLen
        (by
          rw [Walk.support_reverse] at hwRev
          exact List.mem_reverse.mp hwRev)
        hqPath hqLen (List.mem_of_mem_tail hwTail)
  have hwPath : (ps.reverse.append px).IsPath :=
    IsPath.mk' (by
      rw [Walk.support_append]
      exact List.Nodup.append (IsPath.support_nodup (IsPath.reverse hpPath))
        (IsPath.support_nodup hqPath).tail hdisj)
  have hwLen : (ps.reverse.append px).length = G.dist s root + G.dist root x := by
    rw [Walk.length_append, Walk.length_reverse, hpLen, hqLen,
      SimpleGraph.dist_comm (G := G) (u := root) (v := s)]
  have hrEq : r = ps.reverse.append px :=
    (hT.existsUnique_path s x).unique hrPath hwPath
  calc
    G.dist s root + G.dist root x
        = (ps.reverse.append px).length := hwLen.symm
    _ = r.length := by rw [hrEq]
    _ = G.dist s x := hrLen

/-- An exterior major vertex is a major vertex with at least one terminal leaf. -/
def IsExteriorMajor (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) : Prop :=
  IsMajor G m ∧ ∃ l : V, IsTerminalLeafFor G m l

/-- The first vertex after a major on the path to a terminal leaf is a
terminal-branch vertex adjacent to the major. -/
theorem exists_adjacent_terminalBranchVertex_of_isTerminalLeafFor
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l : V} (h : IsTerminalLeafFor G m l) :
    ∃ x, G.Adj m x ∧ TerminalBranchVertex G m l x := by
  classical
  obtain ⟨p, _hpPath, hpLen⟩ := hT.connected.exists_path_of_dist m l
  let x : V := p.snd
  have hne : m ≠ l := h.2.2.1
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  have hadj : G.Adj m x := by
    simpa [x] using p.adj_snd hnil
  refine ⟨x, hadj, h, ?_, ?_⟩
  · exact onGeodesic_of_mem_shortest_walk G hpLen (p.getVert_mem_support 1)
  · exact hadj.ne'

/-- In a tree, vertices on different terminal branches of the same major lie on
opposite neighbor-sides of that major. -/
theorem rootedSide_adj_terminalBranchVertex_ne
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l₁ l₂ s x nbr₁ nbr₂ : V}
    (hterm₁ : IsTerminalLeafFor G m l₁)
    (hterm₂ : IsTerminalLeafFor G m l₂)
    (hlne : l₁ ≠ l₂)
    (hs : TerminalBranchVertex G m l₁ s)
    (hx : TerminalBranchVertex G m l₂ x)
    (hadj₁ : G.Adj m nbr₁) (hside₁ : RootedSide G m nbr₁ s)
    (hadj₂ : G.Adj m nbr₂) (hside₂ : RootedSide G m nbr₂ x) :
    nbr₁ ≠ nbr₂ := by
  obtain ⟨x₁, hxAdj₁, hxBranch₁⟩ :=
    exists_adjacent_terminalBranchVertex_of_isTerminalLeafFor G hT hterm₁
  obtain ⟨x₂, hxAdj₂, hxBranch₂⟩ :=
    exists_adjacent_terminalBranchVertex_of_isTerminalLeafFor G hT hterm₂
  have hxne : x₁ ≠ x₂ :=
    adj_terminalBranchVertex_ne_of_terminalLeaf_ne G hT hterm₁ hterm₂ hlne
      hxAdj₁ hxBranch₁ hxAdj₂ hxBranch₂
  have hnbr₁_eq : nbr₁ = x₁ := by
    obtain ⟨pms, hpmsPath, hpmsLen⟩ := hT.connected.exists_path_of_dist m s
    have hpSnd : pms.snd = x₁ := by
      obtain ⟨pl, hplPath, hplLen⟩ := hT.connected.exists_path_of_dist m l₁
      have hsMem := mem_support_of_onGeodesic_shortest_path G hT hplPath hs.2.1
      have hpmsEq : pms = pl.takeUntil s hsMem :=
        (hT.existsUnique_path m s).unique hpmsPath (hplPath.takeUntil hsMem)
      have hnil : ¬ pl.Nil := Walk.not_nil_of_ne hterm₁.2.2.1
      have hplBranch : TerminalBranchVertex G m l₁ pl.snd := by
        refine ⟨hterm₁, onGeodesic_of_mem_shortest_walk G hplLen (pl.getVert_mem_support 1),
          (pl.adj_snd hnil).ne'⟩
      rw [hpmsEq, Walk.snd_takeUntil (by intro h; exact hs.2.2 h) pl hsMem]
      exact adj_terminalBranchVertex_unique G hT hterm₁ hplBranch hxBranch₁
        (pl.adj_snd hnil) hxAdj₁
    exact (existsUnique_rootedSide_neighbor_of_ne G hT hs.2.2).unique
      ⟨hadj₁, hside₁⟩
      ⟨hxAdj₁, (rootedSide_iff_snd_eq_of_shortest_path G hT hxAdj₁ hpmsPath hpmsLen hs.2.2).mpr hpSnd⟩
  have hnbr₂_eq : nbr₂ = x₂ := by
    obtain ⟨pmx, hpmxPath, hpmxLen⟩ := hT.connected.exists_path_of_dist m x
    have hpSnd : pmx.snd = x₂ := by
      obtain ⟨pl, hplPath, hplLen⟩ := hT.connected.exists_path_of_dist m l₂
      have hxMem := mem_support_of_onGeodesic_shortest_path G hT hplPath hx.2.1
      have hpmxEq : pmx = pl.takeUntil x hxMem :=
        (hT.existsUnique_path m x).unique hpmxPath (hplPath.takeUntil hxMem)
      have hnil : ¬ pl.Nil := Walk.not_nil_of_ne hterm₂.2.2.1
      have hplBranch : TerminalBranchVertex G m l₂ pl.snd := by
        refine ⟨hterm₂, onGeodesic_of_mem_shortest_walk G hplLen (pl.getVert_mem_support 1),
          (pl.adj_snd hnil).ne'⟩
      rw [hpmxEq, Walk.snd_takeUntil (by intro h; exact hx.2.2 h) pl hxMem]
      exact adj_terminalBranchVertex_unique G hT hterm₂ hplBranch hxBranch₂
        (pl.adj_snd hnil) hxAdj₂
    exact (existsUnique_rootedSide_neighbor_of_ne G hT hx.2.2).unique
      ⟨hadj₂, hside₂⟩
      ⟨hxAdj₂, (rootedSide_iff_snd_eq_of_shortest_path G hT hxAdj₂ hpmxPath hpmxLen hx.2.2).mpr hpSnd⟩
  intro heq
  exact hxne ((hnbr₁_eq.symm.trans heq).trans hnbr₂_eq)

/-- Vertices on different terminal branches of the same major have the major on
their geodesic. -/
theorem onGeodesic_major_of_terminalBranchVertex_ne
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l₁ l₂ s x : V}
    (hterm₁ : IsTerminalLeafFor G m l₁)
    (hterm₂ : IsTerminalLeafFor G m l₂)
    (hlne : l₁ ≠ l₂)
    (hs : TerminalBranchVertex G m l₁ s)
    (hx : TerminalBranchVertex G m l₂ x) :
    OnGeodesic G s x m := by
  classical
  obtain ⟨nbr₁, ⟨hadj₁, hside₁⟩, _⟩ :=
    existsUnique_rootedSide_neighbor_of_ne G hT (by intro h; exact hs.2.2 h)
  obtain ⟨nbr₂, ⟨hadj₂, hside₂⟩, _⟩ :=
    existsUnique_rootedSide_neighbor_of_ne G hT (by intro h; exact hx.2.2 h)
  have hnbr : nbr₁ ≠ nbr₂ :=
    rootedSide_adj_terminalBranchVertex_ne G hT hterm₁ hterm₂ hlne hs hx
      hadj₁ hside₁ hadj₂ hside₂
  exact onGeodesic_root_of_rootedSide_ne G hT hadj₁ hadj₂ hnbr hside₁ hside₂

/-- Distances through a major split add along different terminal branches. -/
theorem dist_add_major_of_terminalBranchVertex_ne
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l₁ l₂ s x : V}
    (hterm₁ : IsTerminalLeafFor G m l₁)
    (hterm₂ : IsTerminalLeafFor G m l₂)
    (hlne : l₁ ≠ l₂)
    (hs : TerminalBranchVertex G m l₁ s)
    (hx : TerminalBranchVertex G m l₂ x) :
    G.dist s x = G.dist s m + G.dist m x := by
  have hgeo := onGeodesic_major_of_terminalBranchVertex_ne G hT hterm₁ hterm₂ hlne hs hx
  unfold OnGeodesic at hgeo
  exact hgeo.symm

/-- A witness on one terminal branch separates two distinct vertices on another
terminal branch of the same major. -/
theorem dist_ne_of_terminalBranchVertex_cross_branch
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l₁ l₂ s x y : V}
    (hterm₁ : IsTerminalLeafFor G m l₁)
    (hterm₂ : IsTerminalLeafFor G m l₂)
    (hlne : l₁ ≠ l₂)
    (hs : TerminalBranchVertex G m l₁ s)
    (hx : TerminalBranchVertex G m l₂ x)
    (hy : TerminalBranchVertex G m l₂ y)
    (hxy : x ≠ y) :
    G.dist s x ≠ G.dist s y := by
  have haddx := dist_add_major_of_terminalBranchVertex_ne G hT hterm₁ hterm₂ hlne hs hx
  have haddy := dist_add_major_of_terminalBranchVertex_ne G hT hterm₁ hterm₂ hlne hs hy
  intro heq
  have hmy : G.dist m x ≠ G.dist m y := by
    intro hmy
    exact hxy (eq_of_onGeodesic_dist_eq G hT hx.2.1 hy.2.1 hmy)
  omega

/-- A witness on a third terminal branch separates cross-branch vertices at
different major distance. -/
theorem dist_ne_of_terminalBranchVertex_witness_three_branches
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_s l_x l_y s x y : V}
    (hterm_s : IsTerminalLeafFor G m l_s)
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne_sx : l_s ≠ l_x)
    (hlne_sy : l_s ≠ l_y)
    (hs : TerminalBranchVertex G m l_s s)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hne : G.dist m x ≠ G.dist m y) :
    G.dist s x ≠ G.dist s y := by
  have haddx :=
    dist_add_major_of_terminalBranchVertex_ne G hT hterm_s hterm_x hlne_sx hs hx
  have haddy :=
    dist_add_major_of_terminalBranchVertex_ne G hT hterm_s hterm_y hlne_sy hs hy
  intro heq
  omega

/-- A chosen set hits the terminal branch from `m` to `l` when it contains
some vertex on that branch path, excluding `m`; it need not contain the leaf. -/
def HitsTerminalBranch (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (m l : V) : Prop :=
  ∃ x, x ∈ S ∧ TerminalBranchVertex G m l x

/-- Terminal leaves of `m`. -/
noncomputable def terminalLeavesFor (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) : Finset V := by
  classical
  exact Finset.univ.filter fun l => IsTerminalLeafFor G m l

/-- Terminal leaves of `m` whose branches are missed by `S`.  A branch is
missed exactly when `S` contains no vertex on that terminal branch path
excluding the major vertex. -/
noncomputable def missedTerminalLeaves (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (m : V) : Finset V := by
  classical
  exact (terminalLeavesFor G m).filter fun l => ¬ HitsTerminalBranch G S m l

/-- The product-form all-but-one terminal-branch condition for trees, indexed
only by exterior major vertices. -/
def AllButOneTerminalBranches (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Prop :=
  ∀ m, IsExteriorMajor G m -> (missedTerminalLeaves G S m).card ≤ 1

/-- The stronger-looking all-major formulation often used in the metric
dimension literature.  Non-exterior majors have no terminal leaves, so this is
equivalent to `AllButOneTerminalBranches`; the exterior version is the one that
matches the product formula. -/
def AllButOneTerminalBranchesAtAllMajors
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ m, IsMajor G m -> (missedTerminalLeaves G S m).card ≤ 1

@[simp]
theorem mem_terminalLeavesFor (G : SimpleGraph V) [DecidableRel G.Adj]
    {m l : V} :
    l ∈ terminalLeavesFor G m ↔ IsTerminalLeafFor G m l := by
  classical
  simp [terminalLeavesFor]

@[simp]
theorem mem_missedTerminalLeaves (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {m l : V} :
    l ∈ missedTerminalLeaves G S m ↔
      IsTerminalLeafFor G m l ∧ ¬ HitsTerminalBranch G S m l := by
  classical
  simp [missedTerminalLeaves]

/-- A terminal leaf witnesses that its associated major vertex is exterior. -/
theorem isExteriorMajor_of_isTerminalLeafFor
    (G : SimpleGraph V) [DecidableRel G.Adj] {m l : V}
    (h : IsTerminalLeafFor G m l) :
    IsExteriorMajor G m :=
  ⟨h.2.1, ⟨l, h⟩⟩

/-- Exterior majors are exactly the major vertices with a nonempty terminal
leaf set. -/
theorem isExteriorMajor_iff_terminalLeavesFor_nonempty
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : V} :
    IsExteriorMajor G m ↔ (terminalLeavesFor G m).Nonempty := by
  classical
  constructor
  · rintro ⟨_hm, l, hl⟩
    exact ⟨l, (mem_terminalLeavesFor G).mpr hl⟩
  · rintro ⟨l, hl⟩
    exact isExteriorMajor_of_isTerminalLeafFor G ((mem_terminalLeavesFor G).mp hl)

/-- The exterior-major and all-major all-but-one formulations agree for the
terminal-leaf definition above. -/
theorem allButOneTerminalBranchesAtAllMajors_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    AllButOneTerminalBranchesAtAllMajors G S ↔
      AllButOneTerminalBranches G S := by
  classical
  constructor
  · intro h m hm
    exact h m hm.1
  · intro h m hmMajor
    by_cases hmExt : IsExteriorMajor G m
    · exact h m hmExt
    · have hempty : missedTerminalLeaves G S m = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro l hl
        have hterm : IsTerminalLeafFor G m l :=
          ((mem_missedTerminalLeaves G).mp hl).1
        exact hmExt ⟨hmMajor, ⟨l, hterm⟩⟩
      rw [hempty]
      simp

/-- Forward direction of the classical tree characterization: a resolving set
can miss at most one terminal branch at each exterior major vertex. -/
theorem resolving_imp_allButOneTerminalBranches_of_isTree
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {S : Finset V} (hres : Resolving G S) :
    AllButOneTerminalBranches G S := by
  classical
  intro m _hmExt
  rw [Finset.card_le_one_iff]
  intro l₁ l₂ hl₁ hl₂
  by_contra hne
  have h₁ := (mem_missedTerminalLeaves G).mp hl₁
  have h₂ := (mem_missedTerminalLeaves G).mp hl₂
  rcases h₁ with ⟨hterm₁, hmiss₁⟩
  rcases h₂ with ⟨hterm₂, hmiss₂⟩
  obtain ⟨x₁, hxAdj₁, hxBranch₁⟩ :=
    exists_adjacent_terminalBranchVertex_of_isTerminalLeafFor G hT hterm₁
  obtain ⟨x₂, hxAdj₂, hxBranch₂⟩ :=
    exists_adjacent_terminalBranchVertex_of_isTerminalLeafFor G hT hterm₂
  have hx_ne : x₁ ≠ x₂ := by
    intro hxEq
    have hmx₂ : G.dist m x₂ = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hxAdj₂
    have hcloser₂ : G.dist l₂ m = G.dist l₂ x₂ + 1 := by
      have hgeo₂ := hxBranch₂.2.1
      unfold OnGeodesic at hgeo₂
      rw [hmx₂] at hgeo₂
      rw [SimpleGraph.dist_comm (G := G) (u := l₂) (v := m),
        SimpleGraph.dist_comm (G := G) (u := l₂) (v := x₂)]
      omega
    have hcloser₂' : G.dist l₂ m = G.dist l₂ x₁ + 1 := by
      simpa [hxEq] using hcloser₂
    have hbranch₁₂ : TerminalBranchVertex G m l₁ l₂ :=
      terminalBranchVertex_of_dist_eq_adjacent_terminalBranch G hT
        hterm₁ hxAdj₁ hxBranch₁ hcloser₂'
    have hl_eq : l₁ = l₂ :=
      terminalLeaf_eq_of_terminalBranchVertex G hT hterm₂ hbranch₁₂
    exact hne hl_eq
  obtain ⟨s, hsS, hsdiff⟩ := (resolving_iff G S).mp hres x₁ x₂ hx_ne
  have hsnot₁ : ¬ TerminalBranchVertex G m l₁ s := by
    intro hsbranch
    exact hmiss₁ ⟨s, hsS, hsbranch⟩
  have hsnot₂ : ¬ TerminalBranchVertex G m l₂ s := by
    intro hsbranch
    exact hmiss₂ ⟨s, hsS, hsbranch⟩
  have hdist₁ : G.dist s x₁ = G.dist s m + 1 := by
    rcases hT.dist_eq_dist_add_one_of_adj s hxAdj₁ with hcloser | hfar
    · exact False.elim
        (hsnot₁ (terminalBranchVertex_of_dist_eq_adjacent_terminalBranch G hT
          hterm₁ hxAdj₁ hxBranch₁ hcloser))
    · exact hfar
  have hdist₂ : G.dist s x₂ = G.dist s m + 1 := by
    rcases hT.dist_eq_dist_add_one_of_adj s hxAdj₂ with hcloser | hfar
    · exact False.elim
        (hsnot₂ (terminalBranchVertex_of_dist_eq_adjacent_terminalBranch G hT
          hterm₂ hxAdj₂ hxBranch₂ hcloser))
    · exact hfar
  exact hsdiff (by omega)

/-- Any non-major vertex on a shortest path to a terminal leaf is a terminal-branch
vertex for that leaf. -/
theorem terminalBranchVertex_of_mem_shortest_path_to_terminalLeaf
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m l x : V} (hterm : IsTerminalLeafFor G m l)
    {p : G.Walk m l} (hpLen : p.length = G.dist m l)
    (hx : x ∈ p.support) (hxm : x ≠ m) :
    TerminalBranchVertex G m l x := by
  refine ⟨hterm, onGeodesic_of_mem_shortest_walk G hpLen hx, hxm⟩

/-- If not every terminal branch is missed, some terminal branch is hit. -/
theorem exists_hitsTerminalBranch_of_allButOne_not_allMissed
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (_h : AllButOneTerminalBranches G S) {m : V}
    (_hm : IsExteriorMajor G m)
    (hnotAllMissed :
      (missedTerminalLeaves G S m).card ≠ (terminalLeavesFor G m).card) :
    ∃ l, HitsTerminalBranch G S m l := by
  classical
  by_contra hall
  have hall' : ∀ l, ¬ HitsTerminalBranch G S m l := fun l h => hall ⟨l, h⟩
  have hmissed_eq : missedTerminalLeaves G S m = terminalLeavesFor G m := by
    ext l
    rw [mem_missedTerminalLeaves, mem_terminalLeavesFor]
    constructor
    · intro ⟨hterm, _⟩
      exact hterm
    · intro hterm
      exact ⟨hterm, hall' l⟩
  have hcard :
      (terminalLeavesFor G m).card = (missedTerminalLeaves G S m).card := by
    rw [hmissed_eq]
  exact hnotAllMissed hcard.symm

/-- An exterior major with at least two terminal leaves has a hit branch once at
most one branch may be missed. -/
theorem exists_hitsTerminalBranch_of_allButOne_two_terminalLeaves
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (h : AllButOneTerminalBranches G S) {m : V}
    (hm : IsExteriorMajor G m)
    (hleaves : 2 ≤ (terminalLeavesFor G m).card) :
    ∃ l, HitsTerminalBranch G S m l :=
  exists_hitsTerminalBranch_of_allButOne_not_allMissed G h hm (by
    intro hcard
    have := h m hm
    rw [hcard] at this
    omega)

/-- On the same terminal branch, distinct vertices have distinct distance from
the major. -/
theorem dist_major_ne_of_terminalBranchVertex_ne
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l x y : V}
    (hx : TerminalBranchVertex G m l x) (hy : TerminalBranchVertex G m l y)
    (hxy : x ≠ y) :
    G.dist m x ≠ G.dist m y := by
  intro heq
  exact hxy (eq_of_onGeodesic_dist_eq G hT hx.2.1 hy.2.1 heq)

/-- On a shared terminal branch, a closer vertex lies on the geodesic to a farther
one. -/
theorem onGeodesic_of_terminalBranchVertex_dist_lt
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l s x : V}
    (hs : TerminalBranchVertex G m l s) (hx : TerminalBranchVertex G m l x)
    (hlt : G.dist m s < G.dist m x) :
    OnGeodesic G m x s := by
  obtain ⟨p, _hpPath, hpLen⟩ := hT.connected.exists_path_of_dist m l
  have hsMem := mem_support_of_onGeodesic_shortest_path G hT _hpPath hs.2.1
  have hxMem := mem_support_of_onGeodesic_shortest_path G hT _hpPath hx.2.1
  have hsLen : (p.takeUntil s hsMem).length = G.dist m s :=
    SimpleGraph.length_eq_dist_of_subwalk hpLen (p.isSubwalk_takeUntil hsMem)
  have hxLen : (p.takeUntil x hxMem).length = G.dist m x :=
    SimpleGraph.length_eq_dist_of_subwalk hpLen (p.isSubwalk_takeUntil hxMem)
  have hxAfterS : x ∈ (p.dropUntil s hsMem).support := by
    have hxMem' : x ∈ ((p.takeUntil s hsMem).append (p.dropUntil s hsMem)).support :=
      (p.take_spec hsMem).symm ▸ hxMem
    have hxMemSplit :=
      (SimpleGraph.Walk.mem_support_append_iff _ _).mp hxMem'
    by_contra hnot
    have hxInTake := hxMemSplit.resolve_right hnot
    have hxSub := p.support_takeUntil_subset_support hsMem hxInTake
    have hxLe : (p.takeUntil x hxMem).length ≤ (p.takeUntil s hsMem).length := by
      conv_lhs => rw [← SimpleGraph.Walk.takeUntil_takeUntil p hsMem hxInTake]
      exact (p.takeUntil s hsMem).length_takeUntil_le_length hxInTake
    rw [hxLen, hsLen] at hxLe
    omega
  have hdropLen : (p.dropUntil s hsMem).length = G.dist s l :=
    SimpleGraph.length_eq_dist_of_subwalk hpLen (p.isSubwalk_dropUntil hsMem)
  have hxOnBranch : G.dist s x + G.dist x l = G.dist s l :=
    onGeodesic_of_mem_shortest_walk G hdropLen hxAfterS
  unfold OnGeodesic
  have hsGeo := hs.2.1
  have hxGeo := hx.2.1
  unfold OnGeodesic at hsGeo hxGeo
  omega

/-- On a shared terminal branch, a farther vertex lies on the geodesic from the
major to a closer one. -/
theorem onGeodesic_of_terminalBranchVertex_dist_gt
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l x s : V}
    (hx : TerminalBranchVertex G m l x) (hs : TerminalBranchVertex G m l s)
    (hgt : G.dist m x < G.dist m s) :
    OnGeodesic G m s x := by
  obtain ⟨p, _hpPath, hpLen⟩ := hT.connected.exists_path_of_dist m l
  have hsMem := mem_support_of_onGeodesic_shortest_path G hT _hpPath hs.2.1
  have hxMem := mem_support_of_onGeodesic_shortest_path G hT _hpPath hx.2.1
  have hsLen : (p.takeUntil s hsMem).length = G.dist m s :=
    SimpleGraph.length_eq_dist_of_subwalk hpLen (p.isSubwalk_takeUntil hsMem)
  have hxLen : (p.takeUntil x hxMem).length = G.dist m x :=
    SimpleGraph.length_eq_dist_of_subwalk hpLen (p.isSubwalk_takeUntil hxMem)
  have hxBeforeS : x ∈ (p.takeUntil s hsMem).support := by
    have hxMem' : x ∈ ((p.takeUntil s hsMem).append (p.dropUntil s hsMem)).support :=
      (p.take_spec hsMem).symm ▸ hxMem
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hxMem' with hxInTake | hxInDrop
    · exact hxInTake
    · by_cases hxEqS : x = s
      · rw [hxEqS] at hgt
        exact absurd hgt (Nat.lt_irrefl (G.dist m s))
      · exfalso
        have hdropLen : (p.dropUntil s hsMem).length = G.dist s l :=
          SimpleGraph.length_eq_dist_of_subwalk hpLen (p.isSubwalk_dropUntil hsMem)
        have hxGeo := onGeodesic_of_mem_shortest_walk G hdropLen hxInDrop
        unfold OnGeodesic at hxGeo
        have hsGeo := hs.2.1
        have hxGeo' := hx.2.1
        unfold OnGeodesic at hsGeo hxGeo'
        have hsxPos : 0 < G.dist s x := by
          rw [SimpleGraph.dist_comm (G := G) (u := s) (v := x)]
          exact hT.connected.pos_dist_of_ne hxEqS
        have hgt' : G.dist m s < G.dist m x := by omega
        exact Nat.lt_asymm hgt hgt'
  have htakeLen : (p.takeUntil s hsMem).length = G.dist m s := hsLen
  exact onGeodesic_of_mem_shortest_walk G htakeLen hxBeforeS

/-- On a shared terminal branch, equal distance from the major forces equality. -/
theorem eq_of_terminalBranchVertex_dist_major_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l s x : V}
    (hs : TerminalBranchVertex G m l s) (hx : TerminalBranchVertex G m l x)
    (heq : G.dist m s = G.dist m x) :
    s = x :=
  eq_of_onGeodesic_dist_eq G hT hs.2.1 hx.2.1 heq

/-- A hit-branch witness beyond `x` on the same branch separates `x` from a
cross-branch vertex. -/
theorem dist_ne_of_terminalBranchVertex_witness_beyond_branch
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y s x y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hs : TerminalBranchVertex G m l_x s)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hxy : x ≠ y)
    (hgt : G.dist m x < G.dist m s) :
    G.dist s x ≠ G.dist s y := by
  have haddy :=
    dist_add_major_of_terminalBranchVertex_ne G hT hterm_x hterm_y hlne hs hy
  have hgeo := onGeodesic_of_terminalBranchVertex_dist_gt G hT hx hs hgt
  intro heq
  unfold OnGeodesic at hgeo
  rw [SimpleGraph.dist_comm (G := G) (u := x) (v := s)] at hgeo
  rw [heq, haddy] at hgeo
  have hxm : 0 < G.dist m x := hT.connected.pos_dist_of_ne hx.2.2.symm
  have hsym : G.dist m s = G.dist s m := SimpleGraph.dist_comm (G := G) (u := m) (v := s)
  omega

/-- A hit-branch witness closer to the major than `v` separates `v` from a
cross-branch vertex when both sit at the same distance from the major. -/
theorem dist_ne_of_terminalBranchVertex_equal_major_witness_closer
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y s v w : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hs : TerminalBranchVertex G m l_x s)
    (hsame : TerminalBranchVertex G m l_x v)
    (hother : TerminalBranchVertex G m l_y w)
    (_hvw : v ≠ w)
    (hM : G.dist m v = G.dist m w)
    (hlt : G.dist m s < G.dist m v) :
    G.dist s v ≠ G.dist s w := by
  have haddy :=
    dist_add_major_of_terminalBranchVertex_ne G hT hterm_x hterm_y hlne hs hother
  have hgeo := onGeodesic_of_terminalBranchVertex_dist_lt G hT hs hsame hlt
  intro heq
  unfold OnGeodesic at hgeo
  rw [heq, haddy, hM] at hgeo
  have hsne : s ≠ m := hs.2.2
  have hpos : 0 < G.dist m s := hT.connected.pos_dist_of_ne hsne.symm
  omega

/-- Equal distance from the major on different terminal branches forces any
hit-branch witness on one branch to separate the two vertices. -/
theorem dist_ne_of_terminalBranchVertex_equal_major_dist
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y s v w : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hs : TerminalBranchVertex G m l_x s)
    (hsame : TerminalBranchVertex G m l_x v)
    (hother : TerminalBranchVertex G m l_y w)
    (hvw : v ≠ w)
    (hM : G.dist m v = G.dist m w) :
    G.dist s v ≠ G.dist s w := by
  have haddy :=
    dist_add_major_of_terminalBranchVertex_ne G hT hterm_x hterm_y hlne hs hother
  intro heq
  rcases lt_trichotomy (G.dist m s) (G.dist m v) with hlt | hEq | hgt
  · exact (dist_ne_of_terminalBranchVertex_equal_major_witness_closer G hT hterm_x hterm_y
      hlne hs hsame hother hvw hM hlt) heq
  · have hsEq : s = v := eq_of_terminalBranchVertex_dist_major_eq G hT hs hsame hEq
    rw [hsEq, SimpleGraph.dist_self] at heq
    exact hvw ((hT.connected.dist_eq_zero_iff).mp (Eq.symm heq))
  · have hgeo := onGeodesic_of_terminalBranchVertex_dist_gt G hT hsame hs hgt
    unfold OnGeodesic at hgeo
    rw [← SimpleGraph.dist_comm (G := G) (u := v) (v := s)] at heq
    rw [heq, haddy, hM] at hgeo
    have hpos : 0 < G.dist m v := hT.connected.pos_dist_of_ne hsame.2.2.symm
    have hsym : G.dist m s = G.dist s m := SimpleGraph.dist_comm (G := G) (u := m) (v := s)
    omega

/-- A witness on the same branch as `x` separates `x` from a cross-branch vertex
when `x` is strictly closer to the major than `y`. -/
theorem dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_lt
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y s x y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hs : TerminalBranchVertex G m l_x s)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hxy : x ≠ y)
    (hlt : G.dist m x < G.dist m y) :
    G.dist s x ≠ G.dist s y := by
  have haddy :=
    dist_add_major_of_terminalBranchVertex_ne G hT hterm_x hterm_y hlne hs hy
  intro heq
  rcases lt_trichotomy (G.dist m s) (G.dist m x) with hsLt | hsEq | hsGt
  · have hgeo := onGeodesic_of_terminalBranchVertex_dist_lt G hT hs hx hsLt
    unfold OnGeodesic at hgeo
    rw [heq, haddy] at hgeo
    rw [SimpleGraph.dist_comm (G := G) (u := m) (v := s)] at hgeo
    omega
  · have hsEq' := eq_of_terminalBranchVertex_dist_major_eq G hT hs hx hsEq
    rw [hsEq', SimpleGraph.dist_self] at heq
    exact hxy ((hT.connected.dist_eq_zero_iff).mp heq.symm)
  · have hgeo := onGeodesic_of_terminalBranchVertex_dist_gt G hT hx hs hsGt
    unfold OnGeodesic at hgeo
    rw [SimpleGraph.dist_comm (G := G) (u := x) (v := s)] at hgeo
    rw [heq, haddy] at hgeo
    rw [SimpleGraph.dist_comm (G := G) (u := m) (v := s)] at hgeo
    omega

/-- A witness on the same branch as `y` separates `x` from `y` when `y` is strictly
closer to the major than `x`. -/
theorem dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_gt
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y s x y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hs : TerminalBranchVertex G m l_y s)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hxy : x ≠ y)
    (hgt : G.dist m y < G.dist m x) :
    G.dist s x ≠ G.dist s y := by
  have haddx :=
    dist_add_major_of_terminalBranchVertex_ne G hT hterm_y hterm_x hlne.symm hs hx
  intro heq
  rcases lt_trichotomy (G.dist m s) (G.dist m y) with hsLt | hsEq | hsGt
  · have hgeo := onGeodesic_of_terminalBranchVertex_dist_lt G hT hs hy hsLt
    unfold OnGeodesic at hgeo
    rw [heq.symm, haddx] at hgeo
    rw [SimpleGraph.dist_comm (G := G) (u := m) (v := s)] at hgeo
    omega
  · have hsEq' := eq_of_terminalBranchVertex_dist_major_eq G hT hs hy hsEq
    rw [hsEq', SimpleGraph.dist_self] at heq
    exact hxy ((hT.connected.dist_eq_zero_iff).mp
      ((SimpleGraph.dist_comm (G := G) (u := y) (v := x)).symm ▸ heq))
  · have hgeo := onGeodesic_of_terminalBranchVertex_dist_gt G hT hy hs hsGt
    unfold OnGeodesic at hgeo
    rw [SimpleGraph.dist_comm (G := G) (u := y) (v := s)] at hgeo
    rw [heq.symm, haddx] at hgeo
    rw [SimpleGraph.dist_comm (G := G) (u := m) (v := s)] at hgeo
    omega

/-- A terminal leaf lies on its own terminal branch. -/
theorem terminalBranchVertex_self
    (G : SimpleGraph V) [DecidableRel G.Adj] {m l : V}
    (hterm : IsTerminalLeafFor G m l) :
    TerminalBranchVertex G m l l := by
  refine ⟨hterm, ?_, hterm.2.2.1.symm⟩
  unfold OnGeodesic
  simp only [SimpleGraph.dist_self, add_zero]

/-- The terminal leaf on a hit branch separates an interior branch point from a
cross-branch vertex. -/
theorem dist_ne_of_terminalLeafWitness
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y x y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hleaf : y ≠ l_y) :
    G.dist l_y x ≠ G.dist l_y y := by
  have hl_y := terminalBranchVertex_self G hterm_y
  have haddx :=
    dist_add_major_of_terminalBranchVertex_ne G hT hterm_y hterm_x hlne.symm hl_y hx
  have hgt : G.dist m y < G.dist m l_y := by
    by_contra hnot
    have hle : G.dist m l_y ≤ G.dist m y := Nat.le_of_not_gt hnot
    have hge : G.dist m y ≤ G.dist m l_y := by
      rcases hy with ⟨_, hygeo, _⟩
      unfold OnGeodesic at hygeo
      omega
    exact hleaf (eq_of_terminalBranchVertex_dist_major_eq G hT hy hl_y (le_antisymm hge hle))
  have hgeo := onGeodesic_of_terminalBranchVertex_dist_gt G hT hy hl_y hgt
  intro heq
  unfold OnGeodesic at hgeo
  rw [SimpleGraph.dist_comm (G := G) (u := l_y) (v := m)] at haddx
  rw [SimpleGraph.dist_comm (G := G) (u := y) (v := l_y)] at hgeo
  rw [← heq, haddx] at hgeo
  have hxpos : 0 < G.dist m x := by
    rcases hx with ⟨_, _, hxne⟩
    exact hT.connected.pos_dist_of_ne hxne.symm
  have hypos : 0 < G.dist m y := by
    rcases hy with ⟨_, _, hyne⟩
    exact hT.connected.pos_dist_of_ne hyne.symm
  omega

/-- The terminal leaf on a hit branch separates any cross-branch pair. -/
theorem dist_ne_of_terminalLeaf_separates
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y x y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hxy : x ≠ y) :
    G.dist l_y x ≠ G.dist l_y y := by
  by_cases hyne : y = l_y
  · intro heq
    have hpos : 0 < G.dist l_y x := by
      rw [SimpleGraph.dist_comm (G := G) (u := l_y) (v := x)]
      exact hT.connected.pos_dist_of_ne (hyne ▸ hxy)
    rw [hyne, SimpleGraph.dist_self] at heq
    exact hpos.ne' heq
  · exact dist_ne_of_terminalLeafWitness G hT hterm_x hterm_y hlne hx hy hyne

/-- When `x` is closer to the major than `y`, a witness on the `l_x` branch that
is closer to the major than `x` separates `x` and `y`. -/
theorem dist_ne_of_terminalBranchVertex_witness_closer_than_closer_major
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y s x y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hs : TerminalBranchVertex G m l_x s)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hxy : x ≠ y)
    (hlt : G.dist m x < G.dist m y)
    (hsLt : G.dist m s < G.dist m x) :
    G.dist s x ≠ G.dist s y := by
  have haddy :=
    dist_add_major_of_terminalBranchVertex_ne G hT hterm_x hterm_y hlne hs hy
  have hgeo := onGeodesic_of_terminalBranchVertex_dist_lt G hT hs hx hsLt
  intro heq
  unfold OnGeodesic at hgeo
  rw [heq, haddy] at hgeo
  rw [SimpleGraph.dist_comm (G := G) (u := m) (v := s)] at hgeo
  have hdiff : 0 < G.dist m y - G.dist m x := Nat.sub_pos_of_lt hlt
  omega

/-- When `y` is closer to the major than `x`, a witness on the `l_y` branch that
is closer to the major than `y` separates `x` and `y`. -/
theorem dist_ne_of_terminalBranchVertex_witness_closer_than_farther_major
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y s x y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hs : TerminalBranchVertex G m l_y s)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hxy : x ≠ y)
    (hgt : G.dist m y < G.dist m x)
    (hsLt : G.dist m s < G.dist m y) :
    G.dist s x ≠ G.dist s y := by
  have haddx :=
    dist_add_major_of_terminalBranchVertex_ne G hT hterm_y hterm_x hlne.symm hs hx
  have hgeo := onGeodesic_of_terminalBranchVertex_dist_lt G hT hs hy hsLt
  intro heq
  unfold OnGeodesic at hgeo
  rw [heq.symm, haddx] at hgeo
  rw [SimpleGraph.dist_comm (G := G) (u := m) (v := s)] at hgeo
  have hdiff : 0 < G.dist m x - G.dist m y := Nat.sub_pos_of_lt hgt
  omega

/-- A hit-branch witness beyond `y` on the `l_y` branch separates `x` from `y`. -/
theorem dist_ne_of_terminalBranchVertex_witness_beyond_branch_right
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y s x y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hs : TerminalBranchVertex G m l_y s)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hxy : x ≠ y)
    (hgt : G.dist m y < G.dist m s) :
    G.dist s x ≠ G.dist s y := by
  have haddx :=
    dist_add_major_of_terminalBranchVertex_ne G hT hterm_y hterm_x hlne.symm hs hx
  have hgeo := onGeodesic_of_terminalBranchVertex_dist_gt G hT hy hs hgt
  intro heq
  unfold OnGeodesic at hgeo
  rw [SimpleGraph.dist_comm (G := G) (u := y) (v := s)] at hgeo
  rw [heq.symm, haddx] at hgeo
  rw [SimpleGraph.dist_comm (G := G) (u := m) (v := s)] at hgeo
  have hym : 0 < G.dist m y := by
    rcases hy with ⟨_, _, hyne⟩
    exact hT.connected.pos_dist_of_ne hyne.symm
  omega

/-- A witness on the `l_y` branch separates a cross-branch pair when `x` is
strictly closer to the major than `y`. -/
theorem dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_lt_on_y
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y s x y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hs : TerminalBranchVertex G m l_y s)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hxy : x ≠ y)
    (hlt : G.dist m x < G.dist m y)
    (htieNe : 2 * G.dist m s + G.dist m x ≠ G.dist m y) :
    G.dist s x ≠ G.dist s y := by
  by_cases hsBeyond : G.dist m y < G.dist m s
  · exact dist_ne_of_terminalBranchVertex_witness_beyond_branch_right G hT
      hterm_x hterm_y hlne hs hx hy hxy hsBeyond
  · by_cases hsEq : s = y
    · intro heq
      rw [hsEq, SimpleGraph.dist_self] at heq
      exact hxy ((hT.connected.dist_eq_zero_iff).mp
        ((SimpleGraph.dist_comm (G := G) (u := y) (v := x)).symm ▸ heq))
    · have hsNe : s ≠ y := hsEq
      have hsDistNe : G.dist m s ≠ G.dist m y := by
        intro heqDist
        exact hsNe (eq_of_terminalBranchVertex_dist_major_eq G hT hs hy heqDist)
      have hsLt : G.dist m s < G.dist m y :=
        lt_of_le_of_ne (le_of_not_gt hsBeyond) hsDistNe
      intro heq
      have haddx :=
        dist_add_major_of_terminalBranchVertex_ne G hT hterm_y hterm_x hlne.symm hs hx
      have hOnGeo := onGeodesic_of_terminalBranchVertex_dist_lt G hT hs hy hsLt
      unfold OnGeodesic at hOnGeo
      have htie : 2 * G.dist m s + G.dist m x = G.dist m y := by
        have h1 : G.dist m s + G.dist s x = G.dist m y := by rw [← hOnGeo, heq]
        have h2 : G.dist m s + G.dist s m + G.dist m x = G.dist m y := by
          calc G.dist m s + G.dist s m + G.dist m x
              _ = G.dist m s + (G.dist s m + G.dist m x) := Nat.add_assoc _ _ _
              _ = G.dist m s + G.dist s x := by rw [haddx.symm]
              _ = G.dist m y := h1
        have hsym : G.dist s m = G.dist m s :=
          (SimpleGraph.dist_comm (G := G) (u := m) (v := s)).symm
        calc 2 * G.dist m s + G.dist m x
            _ = G.dist m s + G.dist m s + G.dist m x := by rw [Nat.two_mul]
            _ = G.dist m s + G.dist s m + G.dist m x := by rw [hsym]
            _ = G.dist m y := h2
      exact absurd htie htieNe

/-- A witness on the `l_x` branch separates a cross-branch pair when `y` is
strictly closer to the major than `x`. -/
theorem dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_gt_on_x
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y s x y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hs : TerminalBranchVertex G m l_x s)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hxy : x ≠ y)
    (hgt : G.dist m y < G.dist m x)
    (htieNe : 2 * G.dist m s + G.dist m y ≠ G.dist m x) :
    G.dist s x ≠ G.dist s y := by
  by_cases hsBeyond : G.dist m x < G.dist m s
  · exact dist_ne_of_terminalBranchVertex_witness_beyond_branch G hT
      hterm_x hterm_y hlne hs hx hy hxy hsBeyond
  · by_cases hsEq : s = x
    · intro heq
      rw [hsEq, SimpleGraph.dist_self] at heq
      exact hxy ((hT.connected.dist_eq_zero_iff).mp
        ((SimpleGraph.dist_comm (G := G) (u := x) (v := y)).symm ▸ heq.symm))
    · have hsNe : s ≠ x := hsEq
      have hsDistNe : G.dist m s ≠ G.dist m x := by
        intro heqDist
        exact hsNe (eq_of_terminalBranchVertex_dist_major_eq G hT hs hx heqDist)
      have hsLt : G.dist m s < G.dist m x :=
        lt_of_le_of_ne (le_of_not_gt hsBeyond) hsDistNe
      intro heq
      have haddy :=
        dist_add_major_of_terminalBranchVertex_ne G hT hterm_x hterm_y hlne hs hy
      have hOnGeo := onGeodesic_of_terminalBranchVertex_dist_lt G hT hs hx hsLt
      unfold OnGeodesic at hOnGeo
      have htie : 2 * G.dist m s + G.dist m y = G.dist m x := by
        have h1 : G.dist m s + G.dist s y = G.dist m x := by rw [← hOnGeo, heq]
        have h2 : G.dist m s + G.dist s m + G.dist m y = G.dist m x := by
          calc G.dist m s + G.dist s m + G.dist m y
              _ = G.dist m s + (G.dist s m + G.dist m y) := Nat.add_assoc _ _ _
              _ = G.dist m s + G.dist s y := by rw [haddy.symm]
              _ = G.dist m x := h1
        have hsym : G.dist s m = G.dist m s :=
          (SimpleGraph.dist_comm (G := G) (u := m) (v := s)).symm
        calc 2 * G.dist m s + G.dist m y
            _ = G.dist m s + G.dist m s + G.dist m y := by rw [Nat.two_mul]
            _ = G.dist m s + G.dist s m + G.dist m y := by rw [hsym]
            _ = G.dist m x := h2
      exact absurd htie htieNe

/-- With exactly two terminal leaves, every terminal leaf is `l_x` or `l_y`. -/
theorem terminalLeavesFor_subset_pair_of_card_two
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m l_x l_y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hcard : (terminalLeavesFor G m).card = 2) :
    terminalLeavesFor G m ⊆ {l_x, l_y} := by
  intro l hl
  rw [mem_terminalLeavesFor] at hl
  by_contra hnotin
  have hne1 : l ≠ l_x := by intro h; apply hnotin; simp [h]
  have hne2 : l ≠ l_y := by intro h; apply hnotin; simp [h]
  have hsub_pair : ({l_x, l_y} : Finset V) ⊆ terminalLeavesFor G m := by
    intro l' hl'
    rw [mem_terminalLeavesFor]
    rcases Finset.mem_insert.mp hl' with rfl | hl''
    · exact hterm_x
    · rw [Finset.mem_singleton.mp hl'']
      exact hterm_y
  have hsub_triple : insert l ({l_x, l_y} : Finset V) ⊆ terminalLeavesFor G m := by
    intro l' hl'
    rw [mem_terminalLeavesFor]
    simp only [Finset.mem_insert] at hl'
    rcases hl' with rfl | hl''
    · exact hl
    · rcases hl'' with hlx | hly
      · subst hlx
        exact hterm_x
      · rw [Finset.mem_singleton.mp hly]
        exact hterm_y
  have hin : l ∉ ({l_x, l_y} : Finset V) := by
    intro hin
    simp only [Finset.mem_insert, Finset.mem_singleton] at hin
    rcases hin with h | h
    · exact hne1 h
    · exact hne2 h
  have hcard_pair : ({l_x, l_y} : Finset V).card = 2 := by simp [hlne]
  have hcard3 : 3 ≤ (terminalLeavesFor G m).card := by
    calc
      3 = ({l_x, l_y} : Finset V).card + 1 := by rw [hcard_pair]
      _ = (insert l ({l_x, l_y} : Finset V)).card := by rw [Finset.card_insert_of_notMem hin]
      _ ≤ (terminalLeavesFor G m).card := Finset.card_le_card hsub_triple
  omega

/-- Tie at a hit-branch witness is impossible when the witness lies beyond `y`. -/
theorem tie_ne_of_terminalBranchVertex_witness_beyond_y
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y s x y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hs : TerminalBranchVertex G m l_y s)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hlt : G.dist m x < G.dist m y)
    (hsBeyond : G.dist m y < G.dist m s) :
    2 * G.dist m s + G.dist m x ≠ G.dist m y := by
  intro htie
  have hgeo := onGeodesic_of_terminalBranchVertex_dist_gt G hT hy hs hsBeyond
  rcases hy with ⟨_, hyGeo, hyne⟩
  rcases hs with ⟨_, hsGeo, _⟩
  rcases hx with ⟨_, _, hxne⟩
  unfold OnGeodesic at hgeo hyGeo hsGeo
  have hxpos : 0 < G.dist m x := hT.connected.pos_dist_of_ne hxne.symm
  omega

/-- Tie at a hit-branch witness is impossible when the witness lies beyond `x`. -/
theorem tie_ne_of_terminalBranchVertex_witness_beyond_x
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y s x y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hs : TerminalBranchVertex G m l_x s)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hgt : G.dist m y < G.dist m x)
    (hsBeyond : G.dist m x < G.dist m s) :
    2 * G.dist m s + G.dist m y ≠ G.dist m x := by
  intro htie
  have hgeo := onGeodesic_of_terminalBranchVertex_dist_gt G hT hx hs hsBeyond
  rcases hx with ⟨_, hxGeo, hxne⟩
  rcases hs with ⟨_, hsGeo, _⟩
  rcases hy with ⟨_, _, hyne⟩
  unfold OnGeodesic at hgeo hxGeo hsGeo
  have hypos : 0 < G.dist m y := hT.connected.pos_dist_of_ne hyne.symm
  omega

/-- Tie at a hit-branch witness is impossible one step before `y`. -/
theorem tie_ne_of_terminalBranchVertex_witness_one_before_y
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y s x y : V}
    (_hterm_x : IsTerminalLeafFor G m l_x)
    (_hterm_y : IsTerminalLeafFor G m l_y)
    (_hlne : l_x ≠ l_y)
    (_hs : TerminalBranchVertex G m l_y s)
    (hx : TerminalBranchVertex G m l_x x)
    (_hy : TerminalBranchVertex G m l_y y)
    (hlt : G.dist m x < G.dist m y)
    (hsOne : G.dist m s + 1 = G.dist m y) :
    2 * G.dist m s + G.dist m x ≠ G.dist m y := by
  intro htie
  rcases hx with ⟨_, _, hxne⟩
  have hxpos : 0 < G.dist m x := hT.connected.pos_dist_of_ne hxne.symm
  omega

/-- Tie at a hit-branch witness is impossible one step before `x`. -/
theorem tie_ne_of_terminalBranchVertex_witness_one_before_x
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y s x y : V}
    (_hterm_x : IsTerminalLeafFor G m l_x)
    (_hterm_y : IsTerminalLeafFor G m l_y)
    (_hlne : l_x ≠ l_y)
    (_hs : TerminalBranchVertex G m l_x s)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hgt : G.dist m y < G.dist m x)
    (hsOne : G.dist m s + 1 = G.dist m x) :
    2 * G.dist m s + G.dist m y ≠ G.dist m x := by
  intro htie
  rcases hy with ⟨_, _, hyne⟩
  have hypos : 0 < G.dist m y := hT.connected.pos_dist_of_ne hyne.symm
  omega

/-- Tie at a hit-branch witness is impossible when the major-distance gap is odd. -/
theorem tie_ne_of_terminalBranchVertex_witness_odd_gap_on_y
    (G : SimpleGraph V) {m l_x l_y s x y : V}
    (hlt : G.dist m x < G.dist m y)
    (hodd : Odd (G.dist m y - G.dist m x)) :
    2 * G.dist m s + G.dist m x ≠ G.dist m y := by
  intro htie
  rcases hodd with ⟨k, hk⟩
  omega

/-- Tie at a hit-branch witness is impossible when the major-distance gap is odd. -/
theorem tie_ne_of_terminalBranchVertex_witness_odd_gap_on_x
    (G : SimpleGraph V) {m l_x l_y s x y : V}
    (hgt : G.dist m y < G.dist m x)
    (hodd : Odd (G.dist m x - G.dist m y)) :
    2 * G.dist m s + G.dist m y ≠ G.dist m x := by
  intro htie
  rcases hodd with ⟨k, hk⟩
  omega

/-- At most one major distance on a terminal branch can satisfy the tie equation. -/
theorem tie_dist_unique_of_terminalBranchVertex_witness_on_y
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y s t x y : V}
    (hs : TerminalBranchVertex G m l_y s)
    (ht : TerminalBranchVertex G m l_y t)
    (hx : TerminalBranchVertex G m l_x x)
    (hlt : G.dist m x < G.dist m y)
    (hdist : G.dist m s ≠ G.dist m t) :
    2 * G.dist m s + G.dist m x = G.dist m y →
      2 * G.dist m t + G.dist m x ≠ G.dist m y := by
  intro htie hsTie
  have hsEq : G.dist m s = G.dist m t := by omega
  exact hdist hsEq

/-- At most one major distance on a terminal branch can satisfy the tie equation. -/
theorem tie_dist_unique_of_terminalBranchVertex_witness_on_x
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y s t x y : V}
    (hs : TerminalBranchVertex G m l_x s)
    (ht : TerminalBranchVertex G m l_x t)
    (hy : TerminalBranchVertex G m l_y y)
    (hgt : G.dist m y < G.dist m x)
    (hdist : G.dist m s ≠ G.dist m t) :
    2 * G.dist m s + G.dist m y = G.dist m x →
      2 * G.dist m t + G.dist m y ≠ G.dist m x := by
  intro htie hsTie
  have hsEq : G.dist m s = G.dist m t := by omega
  exact hdist hsEq

/-- Tie at a hit-branch witness is impossible when the witness is not at the
unique tie distance. -/
theorem tie_ne_of_terminalBranchVertex_witness_not_tie_dist_on_y
    (G : SimpleGraph V) {m s x y : V}
    (hlt : G.dist m x < G.dist m y)
    (hnot : G.dist m s ≠ (G.dist m y - G.dist m x) / 2) :
    2 * G.dist m s + G.dist m x ≠ G.dist m y := by
  intro htie
  exact hnot (by omega)

theorem tie_ne_of_terminalBranchVertex_witness_not_tie_dist_on_x
    (G : SimpleGraph V) {m s x y : V}
    (hgt : G.dist m y < G.dist m x)
    (hnot : G.dist m s ≠ (G.dist m x - G.dist m y) / 2) :
    2 * G.dist m s + G.dist m y ≠ G.dist m x := by
  intro htie
  exact hnot (by omega)

/-- A vertex off both terminal branches splits distances through the major. -/
theorem dist_ne_of_off_terminalBranches_witness
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {m l_x l_y t x y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hlt : G.dist m x < G.dist m y)
    (htnotx : ¬ TerminalBranchVertex G m l_x t)
    (htnoty : ¬ TerminalBranchVertex G m l_y t)
    (htm : t ≠ m) :
    G.dist t x ≠ G.dist t y := by
  obtain ⟨nbr_t, ⟨hadj_t, hside_t⟩, huniq_t⟩ := existsUnique_rootedSide_neighbor_of_ne G hT htm
  obtain ⟨nbr_x, ⟨hadj_x, hside_x⟩, huniq_x⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hx.2.2
  obtain ⟨nbr_y, ⟨hadj_y, hside_y⟩, huniq_y⟩ := existsUnique_rootedSide_neighbor_of_ne G hT hy.2.2
  have hnbr_tx : nbr_t ≠ nbr_x := by
    intro heq
    obtain ⟨a, haAdj, haBranch⟩ :=
      exists_adjacent_terminalBranchVertex_of_isTerminalLeafFor G hT hterm_x
    have h1a : G.dist m a = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr haAdj
    have hOnGeoAx : OnGeodesic G m x a := by
      by_cases hx1 : G.dist m x = 1
      · have hxAdj : G.Adj m x := (SimpleGraph.dist_eq_one_iff_adj).mp hx1
        have hxEqA : x = a :=
          adj_terminalBranchVertex_unique G hT hterm_x hx haBranch hxAdj haAdj
        subst hxEqA
        unfold OnGeodesic
        simp
      · exact onGeodesic_of_terminalBranchVertex_dist_lt G hT haBranch hx
          (by rw [h1a]; exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt
            (hT.connected.pos_dist_of_ne hx.2.2.symm)) (by omega))
    have ha_eq : a = nbr_x :=
      rootedSide_neighbor_unique G hT haAdj hadj_x
        (rootedSide_of_onGeodesic G haAdj hOnGeoAx) hside_x
    have hnbrBranch : TerminalBranchVertex G m l_x nbr_t := by
      simpa [ha_eq, heq] using haBranch
    have hcloser : G.dist t m = G.dist t nbr_t + 1 := by
      have hside := hside_t
      unfold RootedSide at hside
      rw [SimpleGraph.dist_comm (G := G) (u := m) (v := t),
        SimpleGraph.dist_comm (G := G) (u := nbr_t) (v := t)] at hside
      exact hside
    have htBranch : TerminalBranchVertex G m l_x t :=
      terminalBranchVertex_of_dist_eq_adjacent_terminalBranch G hT hterm_x hadj_t
        hnbrBranch hcloser
    exact htnotx htBranch
  have hnbr_ty : nbr_t ≠ nbr_y := by
    intro heq
    obtain ⟨b, hbAdj, hbBranch⟩ :=
      exists_adjacent_terminalBranchVertex_of_isTerminalLeafFor G hT hterm_y
    have h1b : G.dist m b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hbAdj
    have hOnGeoBy : OnGeodesic G m y b := by
      by_cases hy1 : G.dist m y = 1
      · have hyAdj : G.Adj m y := (SimpleGraph.dist_eq_one_iff_adj).mp hy1
        have hyEqB : y = b :=
          adj_terminalBranchVertex_unique G hT hterm_y hy hbBranch hyAdj hbAdj
        subst hyEqB
        unfold OnGeodesic
        simp
      · exact onGeodesic_of_terminalBranchVertex_dist_lt G hT hbBranch hy
          (by rw [h1b]; exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt
            (hT.connected.pos_dist_of_ne hy.2.2.symm)) (by omega))
    have hb_eq : b = nbr_y :=
      rootedSide_neighbor_unique G hT hbAdj hadj_y
        (rootedSide_of_onGeodesic G hbAdj hOnGeoBy) hside_y
    have hnbrBranch : TerminalBranchVertex G m l_y nbr_t := by
      simpa [hb_eq, heq] using hbBranch
    have hcloser : G.dist t m = G.dist t nbr_t + 1 := by
      have hside := hside_t
      unfold RootedSide at hside
      rw [SimpleGraph.dist_comm (G := G) (u := m) (v := t),
        SimpleGraph.dist_comm (G := G) (u := nbr_t) (v := t)] at hside
      exact hside
    have htBranch : TerminalBranchVertex G m l_y t :=
      terminalBranchVertex_of_dist_eq_adjacent_terminalBranch G hT hterm_y hadj_t
        hnbrBranch hcloser
    exact htnoty htBranch
  have hgeox := onGeodesic_root_of_rootedSide_ne G hT hadj_t hadj_x hnbr_tx hside_t hside_x
  have hgeoy := onGeodesic_root_of_rootedSide_ne G hT hadj_t hadj_y hnbr_ty hside_t hside_y
  intro heq
  unfold OnGeodesic at hgeox hgeoy
  rw [← hgeox, ← hgeoy] at heq
  exact hlt.ne (by omega)


/-- From a hit on the `l_y` branch with `x` closer to the major, pick a separating witness. -/
theorem exists_dist_ne_witness_of_hitTerminalBranch_y_hlt
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {S : Finset V}
    {m l_x l_y x y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hxy : x ≠ y)
    (hlt : G.dist m x < G.dist m y)
    (hhit_y : HitsTerminalBranch G S m l_y)
    (hhit_x : ¬ HitsTerminalBranch G S m l_x)
    (hl_y_not : l_y ∉ S)
    (h : AllButOneTerminalBranches G S)
    (hm : IsExteriorMajor G m)
    (hcard2 : (terminalLeavesFor G m).card = 2)
    (hS2 : 2 ≤ S.card) :
    ∃ s ∈ S, G.dist s x ≠ G.dist s y := by
  classical
  obtain ⟨s, hsS, hsBranch⟩ := hhit_y
  let S_y := S.filter (fun v => TerminalBranchVertex G m l_y v)
  by_cases htieS : 2 * G.dist m s + G.dist m x = G.dist m y
  · by_cases hl_yS : l_y ∈ S
    · exact ⟨l_y, hl_yS, dist_ne_of_terminalLeaf_separates G hT hterm_x hterm_y hlne hx hy hxy⟩
    · by_cases hmS : m ∈ S
      · refine ⟨m, hmS, ?_⟩
        intro heq
        exact hlt.ne heq
      · by_cases hyS : y ∈ S
        · refine ⟨y, hyS, ?_⟩
          intro heq
          rw [SimpleGraph.dist_self] at heq
          have hpos : 0 < G.dist y x := hT.connected.pos_dist_of_ne (Ne.symm hxy)
          exact hpos.ne' heq
        · by_cases hSy2 : 2 ≤ S_y.card
          · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hSy2
            by_cases hs_eq_a : s = a
            · subst hs_eq_a
              have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
              have hbBranch : TerminalBranchVertex G m l_y b := (Finset.mem_filter.mp hb).2
              have htieNe : 2 * G.dist m b + G.dist m x ≠ G.dist m y :=
                tie_dist_unique_of_terminalBranchVertex_witness_on_y G hT hsBranch hbBranch hx hlt
                  (fun heq => hab (eq_of_terminalBranchVertex_dist_major_eq G hT hsBranch hbBranch heq))
                  htieS
              exact ⟨b, hbS, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_lt_on_y G hT
                hterm_x hterm_y hlne hbBranch hx hy hxy hlt htieNe⟩
            · have haS : a ∈ S := (Finset.mem_filter.mp ha).1
              have haBranch : TerminalBranchVertex G m l_y a := (Finset.mem_filter.mp ha).2
              have htieNe : 2 * G.dist m a + G.dist m x ≠ G.dist m y :=
                tie_dist_unique_of_terminalBranchVertex_witness_on_y G hT hsBranch haBranch hx hlt
                  (fun heq => hs_eq_a (eq_of_terminalBranchVertex_dist_major_eq G hT hsBranch haBranch heq))
                  htieS
              exact ⟨a, haS, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_lt_on_y G hT
                hterm_x hterm_y hlne haBranch hx hy hxy hlt htieNe⟩
          · by_cases hsBeyond : G.dist m y < G.dist m s
            · exact ⟨s, hsS, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_lt_on_y G hT
                hterm_x hterm_y hlne hsBranch hx hy hxy hlt
                (tie_ne_of_terminalBranchVertex_witness_beyond_y G hT hterm_x hterm_y hlne hsBranch hx hy
                  hlt hsBeyond)⟩
            · by_cases hsOne : G.dist m s + 1 = G.dist m y
              · exfalso
                exact (tie_ne_of_terminalBranchVertex_witness_one_before_y G hT hterm_x hterm_y hlne
                  hsBranch hx hy hlt hsOne) htieS
              · by_cases hodd : Odd (G.dist m y - G.dist m x)
                · exact ⟨s, hsS, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_lt_on_y G hT
                    hterm_x hterm_y hlne hsBranch hx hy hxy hlt
                    (tie_ne_of_terminalBranchVertex_witness_odd_gap_on_y (G := G) (m := m) (l_x := l_x)
                      (l_y := l_y) (s := s) (x := x) (y := y) hlt hodd)⟩
                · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.succ_le_iff.mp hS2)
                  by_cases hs_eq_a : s = a
                  · have hsBranch' : TerminalBranchVertex G m l_y a := hs_eq_a ▸ hsBranch
                    by_cases ht_x : TerminalBranchVertex G m l_x b
                    · exact absurd (⟨b, hb, ht_x⟩) hhit_x
                    · by_cases ht_y : TerminalBranchVertex G m l_y b
                      · have htBranch : TerminalBranchVertex G m l_y b := ht_y
                        have htieNe : 2 * G.dist m b + G.dist m x ≠ G.dist m y :=
                          tie_dist_unique_of_terminalBranchVertex_witness_on_y G hT hsBranch' htBranch hx hlt
                            (fun heqDist => hab (eq_of_terminalBranchVertex_dist_major_eq G hT hsBranch' htBranch heqDist))
                            (by rw [hs_eq_a] at htieS; exact htieS)
                        exact ⟨b, hb, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_lt_on_y G hT
                          hterm_x hterm_y hlne htBranch hx hy hxy hlt htieNe⟩
                      · have htm : b ≠ m := fun h => hmS (h ▸ hb)
                        exact ⟨b, hb, dist_ne_of_off_terminalBranches_witness G hT hterm_x hterm_y hlne
                          hx hy hlt ht_x ht_y htm⟩
                  · by_cases hs_eq_b : s = b
                    · have hsBranch' : TerminalBranchVertex G m l_y b := hs_eq_b ▸ hsBranch
                      by_cases ht_x : TerminalBranchVertex G m l_x a
                      · exact absurd (⟨a, ha, ht_x⟩) hhit_x
                      · by_cases ht_y : TerminalBranchVertex G m l_y a
                        · have htBranch : TerminalBranchVertex G m l_y a := ht_y
                          have htieNe : 2 * G.dist m a + G.dist m x ≠ G.dist m y :=
                            tie_dist_unique_of_terminalBranchVertex_witness_on_y G hT hsBranch' htBranch hx hlt
                              (fun heqDist => hab (eq_of_terminalBranchVertex_dist_major_eq G hT htBranch hsBranch' heqDist.symm))
                              (by rw [hs_eq_b] at htieS; exact htieS)
                          exact ⟨a, ha, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_lt_on_y G hT
                            hterm_x hterm_y hlne htBranch hx hy hxy hlt htieNe⟩
                        · have htm : a ≠ m := fun h => hmS (h ▸ ha)
                          exact ⟨a, ha, dist_ne_of_off_terminalBranches_witness G hT hterm_x hterm_y hlne
                            hx hy hlt ht_x ht_y htm⟩
                    · by_cases ht_x : TerminalBranchVertex G m l_x a
                      · exact absurd (⟨a, ha, ht_x⟩) hhit_x
                      · by_cases ht_y : TerminalBranchVertex G m l_y a
                        · have htBranch : TerminalBranchVertex G m l_y a := ht_y
                          have htieNe : 2 * G.dist m a + G.dist m x ≠ G.dist m y :=
                            tie_dist_unique_of_terminalBranchVertex_witness_on_y G hT hsBranch htBranch hx hlt
                              (fun heq => hs_eq_a (eq_of_terminalBranchVertex_dist_major_eq G hT hsBranch htBranch heq))
                              htieS
                          exact ⟨a, ha, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_lt_on_y G hT
                            hterm_x hterm_y hlne htBranch hx hy hxy hlt htieNe⟩
                        · have htm : a ≠ m := fun h => hmS (h ▸ ha)
                          exact ⟨a, ha, dist_ne_of_off_terminalBranches_witness G hT hterm_x hterm_y hlne
                            hx hy hlt ht_x ht_y htm⟩
  · exact ⟨s, hsS, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_lt_on_y G hT
      hterm_x hterm_y hlne hsBranch hx hy hxy hlt (by intro h; exact htieS h)⟩

theorem exists_dist_ne_witness_of_hitTerminalBranch_x_hgt
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {S : Finset V}
    {m l_x l_y x y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hxy : x ≠ y)
    (hgt : G.dist m y < G.dist m x)
    (hhit_x : HitsTerminalBranch G S m l_x)
    (hhit_y : ¬ HitsTerminalBranch G S m l_y)
    (hl_x_not : l_x ∉ S)
    (h : AllButOneTerminalBranches G S)
    (hm : IsExteriorMajor G m)
    (hcard2 : (terminalLeavesFor G m).card = 2)
    (hS2 : 2 ≤ S.card) :
    ∃ s ∈ S, G.dist s x ≠ G.dist s y := by
  classical
  obtain ⟨s, hsS, hsBranch⟩ := hhit_x
  let S_x := S.filter (fun v => TerminalBranchVertex G m l_x v)
  by_cases htieS : 2 * G.dist m s + G.dist m y = G.dist m x
  · by_cases hl_xS : l_x ∈ S
    · exact ⟨l_x, hl_xS, (dist_ne_of_terminalLeaf_separates G hT
        (m := m) (l_x := l_y) (l_y := l_x) (x := y) (y := x)
        hterm_y hterm_x (Ne.symm hlne) hy hx (Ne.symm hxy)).symm⟩
    · by_cases hmS : m ∈ S
      · refine ⟨m, hmS, ?_⟩
        intro heq
        exact hgt.ne (Eq.symm heq)
      · by_cases hxS : x ∈ S
        · refine ⟨x, hxS, ?_⟩
          intro heq
          rw [SimpleGraph.dist_self] at heq
          have hpos : 0 < G.dist x y := hT.connected.pos_dist_of_ne hxy
          exact hpos.ne' (Eq.symm heq)
        · by_cases hSx2 : 2 ≤ S_x.card
          · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hSx2
            by_cases hs_eq_a : s = a
            · subst hs_eq_a
              have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
              have hbBranch : TerminalBranchVertex G m l_x b := (Finset.mem_filter.mp hb).2
              have htieNe : 2 * G.dist m b + G.dist m y ≠ G.dist m x :=
                tie_dist_unique_of_terminalBranchVertex_witness_on_x G hT hsBranch hbBranch hy hgt
                  (fun heq => hab (eq_of_terminalBranchVertex_dist_major_eq G hT hsBranch hbBranch heq))
                  htieS
              exact ⟨b, hbS, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_gt_on_x G hT
                hterm_x hterm_y hlne hbBranch hx hy hxy hgt htieNe⟩
            · have haS : a ∈ S := (Finset.mem_filter.mp ha).1
              have haBranch : TerminalBranchVertex G m l_x a := (Finset.mem_filter.mp ha).2
              have htieNe : 2 * G.dist m a + G.dist m y ≠ G.dist m x :=
                tie_dist_unique_of_terminalBranchVertex_witness_on_x G hT hsBranch haBranch hy hgt
                  (fun heq => hs_eq_a (eq_of_terminalBranchVertex_dist_major_eq G hT hsBranch haBranch heq))
                  htieS
              exact ⟨a, haS, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_gt_on_x G hT
                hterm_x hterm_y hlne haBranch hx hy hxy hgt htieNe⟩
          · by_cases hsBeyond : G.dist m x < G.dist m s
            · exact ⟨s, hsS, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_gt_on_x G hT
                hterm_x hterm_y hlne hsBranch hx hy hxy hgt
                (tie_ne_of_terminalBranchVertex_witness_beyond_x G hT hterm_x hterm_y hlne hsBranch hx hy
                  hgt hsBeyond)⟩
            · by_cases hsOne : G.dist m s + 1 = G.dist m x
              · exfalso
                exact (tie_ne_of_terminalBranchVertex_witness_one_before_x G hT hterm_x hterm_y hlne
                  hsBranch hx hy hgt hsOne) htieS
              · by_cases hodd : Odd (G.dist m x - G.dist m y)
                · exact ⟨s, hsS, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_gt_on_x G hT
                    hterm_x hterm_y hlne hsBranch hx hy hxy hgt
                    (tie_ne_of_terminalBranchVertex_witness_odd_gap_on_x (G := G) (m := m) (l_x := l_x)
                      (l_y := l_y) (s := s) (x := x) (y := y) hgt hodd)⟩
                · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.succ_le_iff.mp hS2)
                  by_cases hs_eq_a : s = a
                  · have hsBranch' : TerminalBranchVertex G m l_x a := hs_eq_a ▸ hsBranch
                    by_cases ht_y : TerminalBranchVertex G m l_y b
                    · exact absurd (⟨b, hb, ht_y⟩) hhit_y
                    · by_cases ht_x : TerminalBranchVertex G m l_x b
                      · have htBranch : TerminalBranchVertex G m l_x b := ht_x
                        have htieNe : 2 * G.dist m b + G.dist m y ≠ G.dist m x :=
                          tie_dist_unique_of_terminalBranchVertex_witness_on_x G hT hsBranch' htBranch hy hgt
                            (fun heqDist =>
                              hab (eq_of_terminalBranchVertex_dist_major_eq G hT hsBranch' htBranch heqDist))
                            (by rw [hs_eq_a] at htieS; exact htieS)
                        exact ⟨b, hb, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_gt_on_x G hT
                          hterm_x hterm_y hlne htBranch hx hy hxy hgt htieNe⟩
                      · have htm : b ≠ m := fun h => hmS (h ▸ hb)
                        exact ⟨b, hb, (dist_ne_of_off_terminalBranches_witness G hT
                          (m := m) (l_x := l_y) (l_y := l_x) (t := b) (x := y) (y := x)
                          hterm_y hterm_x (Ne.symm hlne) hy hx hgt ht_y ht_x htm).symm⟩
                  · by_cases hs_eq_b : s = b
                    · have hsBranch' : TerminalBranchVertex G m l_x b := hs_eq_b ▸ hsBranch
                      by_cases ht_y : TerminalBranchVertex G m l_y a
                      · exact absurd (⟨a, ha, ht_y⟩) hhit_y
                      · by_cases ht_x : TerminalBranchVertex G m l_x a
                        · have htBranch : TerminalBranchVertex G m l_x a := ht_x
                          have htieNe : 2 * G.dist m a + G.dist m y ≠ G.dist m x :=
                            tie_dist_unique_of_terminalBranchVertex_witness_on_x G hT hsBranch' htBranch hy hgt
                              (fun heqDist =>
                                hab (eq_of_terminalBranchVertex_dist_major_eq G hT htBranch hsBranch' heqDist.symm))
                              (by rw [hs_eq_b] at htieS; exact htieS)
                          exact ⟨a, ha, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_gt_on_x G hT
                            hterm_x hterm_y hlne htBranch hx hy hxy hgt htieNe⟩
                        · have htm : a ≠ m := fun h => hmS (h ▸ ha)
                          exact ⟨a, ha, (dist_ne_of_off_terminalBranches_witness G hT
                            (m := m) (l_x := l_y) (l_y := l_x) (t := a) (x := y) (y := x)
                            hterm_y hterm_x (Ne.symm hlne) hy hx hgt ht_y ht_x htm).symm⟩
                    · by_cases ht_y : TerminalBranchVertex G m l_y a
                      · exact absurd (⟨a, ha, ht_y⟩) hhit_y
                      · by_cases ht_x : TerminalBranchVertex G m l_x a
                        · have htBranch : TerminalBranchVertex G m l_x a := ht_x
                          have htieNe : 2 * G.dist m a + G.dist m y ≠ G.dist m x :=
                            tie_dist_unique_of_terminalBranchVertex_witness_on_x G hT hsBranch htBranch hy hgt
                              (fun heqDist =>
                                hs_eq_a (eq_of_terminalBranchVertex_dist_major_eq G hT hsBranch htBranch heqDist))
                              htieS
                          exact ⟨a, ha, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_gt_on_x G hT
                            hterm_x hterm_y hlne htBranch hx hy hxy hgt htieNe⟩
                        · have htm : a ≠ m := fun h => hmS (h ▸ ha)
                          exact ⟨a, ha, (dist_ne_of_off_terminalBranches_witness G hT
                            (m := m) (l_x := l_y) (l_y := l_x) (t := a) (x := y) (y := x)
                            hterm_y hterm_x (Ne.symm hlne) hy hx hgt ht_y ht_x htm).symm⟩
  · exact ⟨s, hsS, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_gt_on_x G hT
      hterm_x hterm_y hlne hsBranch hx hy hxy hgt (by intro h; exact htieS h)⟩

/-- When a major has at least three terminal leaves, some terminal leaf is
neither `l_x` nor `l_y`. -/
theorem exists_third_terminalLeaf
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m l_x l_y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hcard : 3 ≤ (terminalLeavesFor G m).card) :
    ∃ l, l ≠ l_x ∧ l ≠ l_y ∧ IsTerminalLeafFor G m l := by
  classical
  by_contra h
  push_neg at h
  have hsub : terminalLeavesFor G m ⊆ {l_x, l_y} := by
    intro l hl
    rw [mem_terminalLeavesFor] at hl
    by_contra hnotin
    have hne1 : l ≠ l_x := by intro h; apply hnotin; simp [h]
    have hne2 : l ≠ l_y := by intro h; apply hnotin; simp [h]
    exact (h l hne1 hne2) hl
  have hcard_le : (terminalLeavesFor G m).card ≤ 2 := by
    calc
      (terminalLeavesFor G m).card ≤ ({l_x, l_y} : Finset V).card :=
        Finset.card_le_card hsub
      _ = 2 := by simp [hlne]
  omega

/-- A third terminal leaf distinct from a missed one is hit by `S`. -/
theorem hitsTerminalBranch_of_third_terminalLeaf
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (h : AllButOneTerminalBranches G S)
    {m l_x l_w : V}
    (hm : IsExteriorMajor G m)
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_w : IsTerminalLeafFor G m l_w)
    (hlne : l_w ≠ l_x)
    (hhit_x : ¬ HitsTerminalBranch G S m l_x) :
    HitsTerminalBranch G S m l_w := by
  by_contra hmiss
  have hmiss_w : l_w ∈ missedTerminalLeaves G S m := by
    rw [mem_missedTerminalLeaves]
    exact ⟨hterm_w, hmiss⟩
  have hmiss_x : l_x ∈ missedTerminalLeaves G S m := by
    rw [mem_missedTerminalLeaves]
    exact ⟨hterm_x, hhit_x⟩
  have hsubset : ({l_x, l_w} : Finset V) ⊆ missedTerminalLeaves G S m := by
    intro l hl
    rw [mem_missedTerminalLeaves]
    rcases Finset.mem_insert.mp hl with rfl | hl'
    · exact ⟨hterm_x, hhit_x⟩
    · rw [Finset.mem_singleton.mp hl']
      exact ⟨hterm_w, hmiss⟩
  have hcard_pair : ({l_x, l_w} : Finset V).card = 2 := by simp [hlne.symm]
  have hcard : 2 ≤ (missedTerminalLeaves G S m).card := by
    calc
      2 = ({l_x, l_w} : Finset V).card := hcard_pair.symm
      _ ≤ (missedTerminalLeaves G S m).card := Finset.card_le_card hsubset
  have hcard_le := h m hm
  omega

/-- Some hit terminal branch other than `l_x` exists once `l_x` is missed and
the all-but-one condition holds at an exterior major with two terminal leaves. -/
theorem exists_hitsTerminalBranch_ne
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (h : AllButOneTerminalBranches G S)
    {m l_x : V}
    (hm : IsExteriorMajor G m)
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hhit_x : ¬ HitsTerminalBranch G S m l_x)
    (hleaves : 2 ≤ (terminalLeavesFor G m).card) :
    ∃ l, l ≠ l_x ∧ IsTerminalLeafFor G m l ∧ HitsTerminalBranch G S m l := by
  obtain ⟨l, hhit⟩ := exists_hitsTerminalBranch_of_allButOne_two_terminalLeaves G h hm hleaves
  refine ⟨l, ?_, ?_, hhit⟩
  · intro heq
    subst heq
    exact hhit_x hhit
  · obtain ⟨_, _, hsBranch⟩ := hhit
    exact hsBranch.1

/-- Two missed terminal branches contradict the all-but-one condition. -/
theorem two_missed_branches_contradiction
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (h : AllButOneTerminalBranches G S)
    {m l_x l_y : V}
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hm : IsExteriorMajor G m)
    (hhit_x : ¬ HitsTerminalBranch G S m l_x)
    (hhit_y : ¬ HitsTerminalBranch G S m l_y) :
    False := by
  have hmiss_x : l_x ∈ missedTerminalLeaves G S m := by
    rw [mem_missedTerminalLeaves]
    exact ⟨hterm_x, hhit_x⟩
  have hmiss_y : l_y ∈ missedTerminalLeaves G S m := by
    rw [mem_missedTerminalLeaves]
    exact ⟨hterm_y, hhit_y⟩
  have hsubset : ({l_x, l_y} : Finset V) ⊆ missedTerminalLeaves G S m := by
    intro l hl
    rw [mem_missedTerminalLeaves]
    rcases Finset.mem_insert.mp hl with rfl | hl'
    · exact ⟨hterm_x, hhit_x⟩
    · rw [Finset.mem_singleton.mp hl']
      exact ⟨hterm_y, hhit_y⟩
  have hcard : 2 ≤ (missedTerminalLeaves G S m).card := by
    calc
      2 = ({l_x, l_y} : Finset V).card := by simp [hlne]
      _ ≤ (missedTerminalLeaves G S m).card := Finset.card_le_card hsubset
  have hcard_le := h m hm
  omega

/-- Two distinct terminal leaves of the same major give at least two terminal
leaves in total. -/
theorem two_le_terminalLeavesFor_of_ne
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m l₁ l₂ : V}
    (hterm₁ : IsTerminalLeafFor G m l₁)
    (hterm₂ : IsTerminalLeafFor G m l₂)
    (hlne : l₁ ≠ l₂) :
    2 ≤ (terminalLeavesFor G m).card := by
  have hsub : ({l₁, l₂} : Finset V) ⊆ terminalLeavesFor G m := by
    intro l hl
    rw [mem_terminalLeavesFor]
    rcases Finset.mem_insert.mp hl with rfl | hl'
    · exact hterm₁
    · rw [Finset.mem_singleton.mp hl']
      exact hterm₂
  have hcard : ({l₁, l₂} : Finset V).card = 2 := by simp [hlne]
  calc
    2 = ({l₁, l₂} : Finset V).card := hcard.symm
    _ ≤ (terminalLeavesFor G m).card := Finset.card_le_card hsub

/-- From the all-but-one terminal-branch condition, find a resolving witness for
two vertices on different terminal branches of the same exterior major. -/
theorem exists_resolvingWitness_of_distinct_terminalBranches
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hleaves : HasAtLeastThreeLeaves G)
    {S : Finset V} (h : AllButOneTerminalBranches G S)
    (hS2 : 2 ≤ S.card)
    {m l_x l_y x y : V}
    (hm : IsExteriorMajor G m)
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hxy : x ≠ y) :
    ∃ s ∈ S, G.dist s x ≠ G.dist s y := by
  classical
  rcases lt_trichotomy (G.dist m x) (G.dist m y) with hlt | hEq | hgt
  · by_cases hhit_x : HitsTerminalBranch G S m l_x
    · obtain ⟨s, hsS, hsBranch⟩ := hhit_x
      exact ⟨s, hsS, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_lt G hT
        hterm_x hterm_y hlne hsBranch hx hy hxy hlt⟩
    · by_cases hhit_y : HitsTerminalBranch G S m l_y
      · have htwo : 2 ≤ (terminalLeavesFor G m).card :=
          two_le_terminalLeavesFor_of_ne G hterm_x hterm_y hlne
        by_cases hthird : 3 ≤ (terminalLeavesFor G m).card
        · obtain ⟨l_w, hlwx, hlwy, hterm_w⟩ :=
            exists_third_terminalLeaf G hterm_x hterm_y hlne hthird
          have hhit_w :=
            hitsTerminalBranch_of_third_terminalLeaf G h hm hterm_x hterm_w hlwx hhit_x
          obtain ⟨s, hsS, hsBranch⟩ := hhit_w
          exact ⟨s, hsS, dist_ne_of_terminalBranchVertex_witness_three_branches G hT
            hterm_w hterm_x hterm_y hlwx hlwy hsBranch hx hy (ne_of_lt hlt)⟩
        · by_cases hl_y_mem : l_y ∈ S
          · exact ⟨l_y, hl_y_mem, dist_ne_of_terminalLeaf_separates G hT hterm_x hterm_y hlne hx hy hxy⟩
          · obtain ⟨l_z, hlzne, hterm_z, hhit_z⟩ :=
              exists_hitsTerminalBranch_ne G h hm hterm_x hhit_x htwo
            by_cases hlz_y : l_z = l_y
            · have hhit_y' : HitsTerminalBranch G S m l_y := hlz_y ▸ hhit_z
              have hcard2 : (terminalLeavesFor G m).card = 2 := by omega
              exact exists_dist_ne_witness_of_hitTerminalBranch_y_hlt G hT hterm_x hterm_y hlne
                hx hy hxy hlt hhit_y' hhit_x hl_y_mem h hm hcard2 hS2
            · exfalso
              have hcard2 : (terminalLeavesFor G m).card = 2 := by omega
              have hlz_mem : l_z ∈ terminalLeavesFor G m := (mem_terminalLeavesFor G).mpr hterm_z
              have hlz_in : l_z ∈ ({l_x, l_y} : Finset V) :=
                terminalLeavesFor_subset_pair_of_card_two G hterm_x hterm_y hlne hcard2 hlz_mem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hlz_in
              rcases hlz_in with hlz_x' | hlz_y'
              · exact hlzne hlz_x'
              · exact hlz_y hlz_y'
      · exfalso
        exact two_missed_branches_contradiction G h hterm_x hterm_y hlne hm hhit_x hhit_y
  · by_cases hhit_x : HitsTerminalBranch G S m l_x
    · obtain ⟨s, hsS, hsBranch⟩ := hhit_x
      exact ⟨s, hsS, dist_ne_of_terminalBranchVertex_equal_major_dist G hT hterm_x hterm_y hlne
        hsBranch hx hy hxy hEq⟩
    · by_cases hhit_y : HitsTerminalBranch G S m l_y
      · obtain ⟨s, hsS, hsBranch⟩ := hhit_y
        exact ⟨s, hsS, (dist_ne_of_terminalBranchVertex_equal_major_dist G hT
          (m := m) (l_x := l_y) (l_y := l_x) (s := s) (v := y) (w := x)
          hterm_y hterm_x (Ne.symm hlne) hsBranch hy hx (Ne.symm hxy) hEq.symm).symm⟩
      · exfalso
        exact two_missed_branches_contradiction G h hterm_x hterm_y hlne hm hhit_x hhit_y
  · by_cases hhit_y : HitsTerminalBranch G S m l_y
    · obtain ⟨s, hsS, hsBranch⟩ := hhit_y
      exact ⟨s, hsS, dist_ne_of_terminalBranchVertex_witness_same_branch_major_dist_gt G hT
        hterm_x hterm_y hlne hsBranch hx hy hxy hgt⟩
    · by_cases hhit_x : HitsTerminalBranch G S m l_x
      · have htwo : 2 ≤ (terminalLeavesFor G m).card :=
          two_le_terminalLeavesFor_of_ne G hterm_x hterm_y hlne
        by_cases hthird : 3 ≤ (terminalLeavesFor G m).card
        · obtain ⟨l_w, hlwx, hlwy, hterm_w⟩ :=
            exists_third_terminalLeaf G hterm_x hterm_y hlne hthird
          have hhit_w :=
            hitsTerminalBranch_of_third_terminalLeaf G h hm hterm_y hterm_w hlwy hhit_y
          obtain ⟨s, hsS, hsBranch⟩ := hhit_w
          exact ⟨s, hsS, dist_ne_of_terminalBranchVertex_witness_three_branches G hT
            hterm_w hterm_x hterm_y hlwx hlwy hsBranch hx hy (Ne.symm (ne_of_lt hgt))⟩
        · by_cases hl_x_mem : l_x ∈ S
          · exact ⟨l_x, hl_x_mem, (dist_ne_of_terminalLeaf_separates G hT
              (m := m) (l_x := l_y) (l_y := l_x) (x := y) (y := x)
              hterm_y hterm_x (Ne.symm hlne) hy hx (Ne.symm hxy)).symm⟩
          · obtain ⟨l_z, hlzne, hterm_z, hhit_z⟩ :=
              exists_hitsTerminalBranch_ne G h hm hterm_y hhit_y htwo
            by_cases hlz_x : l_z = l_x
            · have hhit_x' : HitsTerminalBranch G S m l_x := hlz_x ▸ hhit_z
              have hcard2 : (terminalLeavesFor G m).card = 2 := by omega
              exact exists_dist_ne_witness_of_hitTerminalBranch_x_hgt G hT hterm_x hterm_y hlne
                hx hy hxy hgt hhit_x' hhit_y hl_x_mem h hm hcard2 hS2
            · exfalso
              have hcard2 : (terminalLeavesFor G m).card = 2 := by omega
              have hlz_mem : l_z ∈ terminalLeavesFor G m := (mem_terminalLeavesFor G).mpr hterm_z
              have hlz_in : l_z ∈ ({l_x, l_y} : Finset V) :=
                terminalLeavesFor_subset_pair_of_card_two G hterm_x hterm_y hlne hcard2 hlz_mem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hlz_in
              rcases hlz_in with hlz_x' | hlz_y'
              · exact hlz_x hlz_x'
              · exact hlzne hlz_y'
      · exfalso
        exact two_missed_branches_contradiction G h hterm_x hterm_y hlne hm hhit_x hhit_y

/-- Reverse direction for non-path trees: the all-but-one terminal-branch
condition yields a resolving witness once an exterior major separates the pair
on different terminal branches. -/
theorem allButOneTerminalBranches_imp_resolving_of_distinct_terminalBranches
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hleaves : HasAtLeastThreeLeaves G)
    {S : Finset V} (h : AllButOneTerminalBranches G S)
    (hS2 : 2 ≤ S.card)
    {m l_x l_y x y : V}
    (hm : IsExteriorMajor G m)
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hterm_y : IsTerminalLeafFor G m l_y)
    (hlne : l_x ≠ l_y)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_y y)
    (hxy : x ≠ y) :
    ∃ s ∈ S, G.dist s x ≠ G.dist s y :=
  exists_resolvingWitness_of_distinct_terminalBranches G hT hleaves h hS2 hm hterm_x hterm_y hlne hx hy hxy

/-- Two vertices on the same terminal branch of an exterior major are separated
by a witness on any other hit terminal branch. -/
theorem exists_resolvingWitness_of_same_terminalBranch
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {S : Finset V} (_h : AllButOneTerminalBranches G S)
    {m l l_x x y : V}
    (_hm : IsExteriorMajor G m)
    (hterm : IsTerminalLeafFor G m l)
    (hterm_x : IsTerminalLeafFor G m l_x)
    (hlne : l ≠ l_x)
    (hsHit : HitsTerminalBranch G S m l)
    (hx : TerminalBranchVertex G m l_x x)
    (hy : TerminalBranchVertex G m l_x y)
    (hxy : x ≠ y) :
    ∃ w ∈ S, G.dist w x ≠ G.dist w y := by
  obtain ⟨s, hsS, hsBranch⟩ := hsHit
  exact ⟨s, hsS, dist_ne_of_terminalBranchVertex_cross_branch G hT hterm hterm_x hlne
    hsBranch hx hy hxy⟩

/-- The graph-distance resolving polynomial is the abstract resolving
polynomial for `Resolving G`. -/
theorem resolvingPolynomial_eq (G : SimpleGraph V) :
    resolvingPolynomial G =
      ProbMetricDimProof.resolvingPolynomial V (Resolving G) := rfl

/-- Graph-facing standard tree resolving polynomial.

The hypotheses separate the two graph-theoretic ingredients:

* `hmodel` says that the chosen equivalence with the abstract
  `StandardTreeVertex` type carries the exterior-major terminal-branch
  condition to the abstract all-but-one branch family;
* `hchar` is the standard tree characterization of resolving sets in graph
  language.

Under those graph facts, the polynomial identity follows from the fully
formalized abstract counting theorem. -/
theorem resolvingPolynomial_of_terminalBranchModel
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Type*} [Fintype M] [DecidableEq M]
    (Branch : M -> Type*) [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)]
    (c : Nat) (b : ∀ m, Branch m -> Nat)
    (e : V ≃ StandardTreeVertex Branch c b)
    (hmodel : ∀ S : Finset V,
      AllButOneTerminalBranches G S ↔
        allButOneBranchFamily (c := c) (b := b) (S.map e.toEmbedding))
    (hchar : ∀ S : Finset V, Resolving G S ↔ AllButOneTerminalBranches G S) :
    resolvingPolynomial G = standardResolvingPolynomial Branch c b := by
  classical
  rw [resolvingPolynomial_eq]
  exact (ProbMetricDimProof.resolvingPolynomial_equiv e
    (Resolving G)
    (fun S => allButOneBranchFamily (c := c) (b := b) S)
    (fun S => (hchar S).trans (hmodel S))).trans
      (resolvingPolynomial_allButOneBranchFamily Branch c b)

/-- Variant accepting the all-major form of the classical characterization.

The product data still correspond to exterior major vertices; the all-major
condition is converted to the exterior-major condition before applying the
product theorem. -/
theorem resolvingPolynomial_of_terminalBranchModel_allMajors
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Type*} [Fintype M] [DecidableEq M]
    (Branch : M -> Type*) [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)]
    (c : Nat) (b : ∀ m, Branch m -> Nat)
    (e : V ≃ StandardTreeVertex Branch c b)
    (hmodel : ∀ S : Finset V,
      AllButOneTerminalBranches G S ↔
        allButOneBranchFamily (c := c) (b := b) (S.map e.toEmbedding))
    (hchar : ∀ S : Finset V,
      Resolving G S ↔ AllButOneTerminalBranchesAtAllMajors G S) :
    resolvingPolynomial G = standardResolvingPolynomial Branch c b := by
  classical
  exact resolvingPolynomial_of_terminalBranchModel G Branch c b e hmodel
    (fun S => (hchar S).trans (allButOneTerminalBranchesAtAllMajors_iff G S))

/-- A graph together with exterior-terminal-branch data satisfying the standard
tree resolving-set characterization.  The type `ExteriorMajor` indexes the
exterior major vertices used by the polynomial product; any vertices not lying
on such terminal branches are counted by `freeCount`. -/
structure TerminalBranchModel (G : SimpleGraph V) [DecidableRel G.Adj] where
  ExteriorMajor : Type*
  [exteriorMajorFintype : Fintype ExteriorMajor]
  [exteriorMajorDecidableEq : DecidableEq ExteriorMajor]
  Branch : ExteriorMajor -> Type*
  [branchFintype : ∀ m, Fintype (Branch m)]
  [branchDecidableEq : ∀ m, DecidableEq (Branch m)]
  freeCount : Nat
  branchSize : ∀ m, Branch m -> Nat
  vertexEquiv : V ≃ StandardTreeVertex Branch freeCount branchSize
  allButOne_eq :
    ∀ S : Finset V,
      AllButOneTerminalBranches G S ↔
        allButOneBranchFamily (c := freeCount) (b := branchSize)
          (S.map vertexEquiv.toEmbedding)
  resolving_iff_allButOne :
    ∀ S : Finset V, Resolving G S ↔ AllButOneTerminalBranches G S

attribute [instance] TerminalBranchModel.exteriorMajorFintype
attribute [instance] TerminalBranchModel.exteriorMajorDecidableEq
attribute [instance] TerminalBranchModel.branchFintype
attribute [instance] TerminalBranchModel.branchDecidableEq

/-- Polynomial form of a graph equipped with a terminal-branch model. -/
theorem TerminalBranchModel.resolvingPolynomial_eq
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (model : TerminalBranchModel G) :
    resolvingPolynomial G =
      standardResolvingPolynomial model.Branch model.freeCount model.branchSize := by
  classical
  exact resolvingPolynomial_of_terminalBranchModel G
    model.Branch model.freeCount model.branchSize model.vertexEquiv
    model.allButOne_eq model.resolving_iff_allButOne

end Graph
end Tree
end ProbMetricDimProof
