import ProbMetricDimProof.Graph.Complete
import Mathlib.Data.Finset.Sum

/-!
# Complete bipartite resolving families

We use mathlib's actual complete bipartite graph on a disjoint sum of its
parts. Distances are zero on the diagonal, two within a part, and one across
parts. The standard and edge resolving families omit at most one vertex per
part. For parts of size at least three this is also the mixed family.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

local notation "K" => completeBipartiteGraph A B

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- Within a part, distinct vertices of a complete bipartite graph have distance two. -/
theorem bipartite_dist_inl [Nonempty B] {u v : A} (huv : u ≠ v) :
    (K).dist (.inl u) (.inl v) = 2 := by
  let w : B := Classical.choice inferInstance
  let p : (K).Walk (.inl u) (.inl v) := .cons
    (by simp [completeBipartiteGraph_adj] : (K).Adj (.inl u) (.inr w))
    (.cons (by simp [completeBipartiteGraph_adj]) (.nil : (K).Walk (.inl v) (.inl v)))
  have hle := SimpleGraph.dist_le p
  have hlt := p.reachable.one_lt_dist_of_ne_of_not_adj
    (by simpa using huv) (by simp [completeBipartiteGraph_adj])
  have hp : p.length = 2 := rfl
  omega

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- The analogous same-part distance in the right part. -/
theorem bipartite_dist_inr [Nonempty A] {u v : B} (huv : u ≠ v) :
    (K).dist (.inr u) (.inr v) = 2 := by
  let w : A := Classical.choice inferInstance
  let p : (K).Walk (.inr u) (.inr v) := .cons
    (by simp [completeBipartiteGraph_adj] : (K).Adj (.inr u) (.inl w))
    (.cons (by simp [completeBipartiteGraph_adj]) (.nil : (K).Walk (.inr v) (.inr v)))
  have hle := SimpleGraph.dist_le p
  have hlt := p.reachable.one_lt_dist_of_ne_of_not_adj
    (by simpa using huv) (by simp [completeBipartiteGraph_adj])
  have hp : p.length = 2 := rfl
  omega

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
@[simp] theorem bipartite_dist_inl_inr (u : A) (v : B) :
    (K).dist (.inl u) (.inr v) = 1 := dist_eq_one_iff_adj.mpr (by simp [completeBipartiteGraph_adj])

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
@[simp] theorem bipartite_dist_inr_inl (u : B) (v : A) :
    (K).dist (.inr u) (.inl v) = 1 := dist_eq_one_iff_adj.mpr (by simp [completeBipartiteGraph_adj])

/-- At most one vertex from each part remains unmarked. -/
def BipartitePartCondition (S : Finset (A ⊕ B)) : Prop :=
  (∀ u v : A, .inl u ∉ S → .inl v ∉ S → u = v) ∧
  (∀ u v : B, .inr u ∉ S → .inr v ∉ S → u = v)

private theorem card_pred_le_iff_missing_unique {C : Type*} [Fintype C] [DecidableEq C]
    (S : Finset C) :
    Fintype.card C - 1 ≤ S.card ↔ ∀ u v : C, u ∉ S → v ∉ S → u = v := by
  have hc := Finset.card_sdiff_of_subset (Finset.subset_univ S)
  rw [Finset.card_univ] at hc
  have hiff := Finset.card_le_one (s := (Finset.univ : Finset C) \ S)
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hiff
  rw [hc] at hiff
  constructor
  · intro h u v hu hv
    exact hiff.mp (by omega) u hu v hv
  · intro h
    have he := hiff.mpr (fun u hu v hv => h u v hu hv)
    have hle := Finset.card_le_univ (s := S)
    omega

theorem bipartitePartCondition_iff_card (S : Finset (A ⊕ B)) :
    BipartitePartCondition S ↔
      Fintype.card A - 1 ≤ S.toLeft.card ∧ Fintype.card B - 1 ≤ S.toRight.card := by
  rw [card_pred_le_iff_missing_unique, card_pred_le_iff_missing_unique]
  simp [BipartitePartCondition]

omit [Fintype A] [Fintype B] in
private theorem marked_of_missing_unique_left (S : Finset (A ⊕ B))
    (h : BipartitePartCondition S) {u v : A} (huv : u ≠ v) : .inl u ∈ S ∨ .inl v ∈ S := by
  by_contra hn
  push Not at hn
  exact huv (h.1 u v hn.1 hn.2)

omit [Fintype A] [Fintype B] in
private theorem marked_of_missing_unique_right (S : Finset (A ⊕ B))
    (h : BipartitePartCondition S) {u v : B} (huv : u ≠ v) : .inr u ∈ S ∨ .inr v ∈ S := by
  by_contra hn
  push Not at hn
  exact huv (h.2 u v hn.1 hn.2)

omit [Fintype A] [Fintype B] in
private theorem vertex_resolving_imp_bipartitePartCondition [Nonempty A] [Nonempty B]
    (S : Finset (A ⊕ B)) (hres : (vertexSystem K).Resolving S) :
    BipartitePartCondition S := by
  constructor
  · intro u v hu hv
    by_contra huv
    obtain ⟨s, hs, hdist⟩ := hres (.inl u) (.inl v) (by simpa using huv)
    cases s with
    | inl s =>
      have hsu : s ≠ u := fun heq => hu (heq ▸ hs)
      have hsv : s ≠ v := fun heq => hv (heq ▸ hs)
      exact hdist (by simp [vertexSystem, bipartite_dist_inl hsu, bipartite_dist_inl hsv])
    | inr s => exact hdist (by simp [vertexSystem])
  · intro u v hu hv
    by_contra huv
    obtain ⟨s, hs, hdist⟩ := hres (.inr u) (.inr v) (by simpa using huv)
    cases s with
    | inl s => exact hdist (by simp [vertexSystem])
    | inr s =>
      have hsu : s ≠ u := fun heq => hu (heq ▸ hs)
      have hsv : s ≠ v := fun heq => hv (heq ▸ hs)
      exact hdist (by simp [vertexSystem, bipartite_dist_inr hsu, bipartite_dist_inr hsv])

omit [Fintype A] [Fintype B] in
/-- Standard resolving sets of a complete bipartite graph, with both parts nontrivial. -/
theorem vertex_resolving_bipartite_iff [Nontrivial A] [Nontrivial B]
    (S : Finset (A ⊕ B)) :
    (vertexSystem K).Resolving S ↔ BipartitePartCondition S := by
  constructor
  · exact vertex_resolving_imp_bipartitePartCondition S
  · intro h x y hxy
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hne : x ≠ y := fun heq => hxy (congrArg Sum.inl heq)
        rcases marked_of_missing_unique_left S h hne with hx | hy
        · exact ⟨.inl x, hx, by simp [vertexSystem, bipartite_dist_inl hne]⟩
        · exact ⟨.inl y, hy, by simp [vertexSystem, bipartite_dist_inl hne.symm]⟩
      | inr y =>
        obtain ⟨z, hzx⟩ := exists_ne x
        rcases marked_of_missing_unique_left S h hzx with hz | hx
        · exact ⟨.inl z, hz, by simp [vertexSystem, bipartite_dist_inl hzx]⟩
        · exact ⟨.inl x, hx, by simp [vertexSystem]⟩
    | inr x =>
      cases y with
      | inl y =>
        obtain ⟨z, hzx⟩ := exists_ne x
        rcases marked_of_missing_unique_right S h hzx with hz | hx
        · exact ⟨.inr z, hz, by simp [vertexSystem, bipartite_dist_inr hzx]⟩
        · exact ⟨.inr x, hx, by simp [vertexSystem]⟩
      | inr y =>
        have hne : x ≠ y := fun heq => hxy (congrArg Sum.inr heq)
        rcases marked_of_missing_unique_right S h hne with hx | hy
        · exact ⟨.inr x, hx, by simp [vertexSystem, bipartite_dist_inr hne]⟩
        · exact ⟨.inr y, hy, by simp [vertexSystem, bipartite_dist_inr hne.symm]⟩

/-- The oriented representation of an unordered complete-bipartite edge. -/
def bipartiteEdge (u : A) (v : B) : (K).edgeSet := edgeOfAdj K
  (by simp [completeBipartiteGraph_adj] : (K).Adj (.inl u) (.inr v))

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem bipartiteEdge_injective {u u' : A} {v v' : B}
    (h : bipartiteEdge u v = bipartiteEdge u' v') : u = u' ∧ v = v' := by
  have he := Sym2.eq_iff.mp (congrArg Subtype.val h)
  simpa [bipartiteEdge, edgeOfAdj] using he

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem exists_bipartiteEdge (e : (K).edgeSet) : ∃ u v, e = bipartiteEdge u v := by
  obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints K e
  cases u with
  | inl u =>
    cases v with
    | inl v => simp [completeBipartiteGraph_adj] at huv
    | inr v => exact ⟨u, v, rfl⟩
  | inr u =>
    cases v with
    | inl v =>
      refine ⟨v, u, ?_⟩
      apply Subtype.ext
      exact Sym2.eq_swap
    | inr v => simp [completeBipartiteGraph_adj] at huv

omit [Fintype A] [Fintype B] [DecidableEq B] in
@[simp] theorem bipartite_edgeDist_inl [Nonempty B] (s u : A) (v : B) :
    edgeDist K (.inl s) (bipartiteEdge u v) = if s = u then 0 else 1 := by
  by_cases h : s = u
  · subst u; simp [bipartiteEdge]
  · simp [bipartiteEdge, bipartite_dist_inl h, h]

omit [Fintype A] [Fintype B] [DecidableEq A] in
@[simp] theorem bipartite_edgeDist_inr [Nonempty A] (s v : B) (u : A) :
    edgeDist K (.inr s) (bipartiteEdge u v) = if s = v then 0 else 1 := by
  by_cases h : s = v
  · subst v; simp [bipartiteEdge]
  · simp [bipartiteEdge, bipartite_dist_inr h, h]

omit [Fintype A] [Fintype B] in
/-- Edge resolution has exactly the same part condition as standard resolution. -/
theorem edge_resolving_bipartite_iff [Nonempty A] [Nonempty B]
    (S : Finset (A ⊕ B)) :
    (edgeSystem K).Resolving S ↔ BipartitePartCondition S := by
  constructor
  · intro hres
    constructor
    · intro u v hu hv
      by_contra huv
      let w : B := Classical.choice inferInstance
      have he : bipartiteEdge u w ≠ bipartiteEdge v w :=
        fun h => huv (bipartiteEdge_injective h).1
      obtain ⟨s, hs, hdist⟩ := hres _ _ he
      cases s with
      | inl s =>
        have hsu : s ≠ u := fun h => hu (h ▸ hs)
        have hsv : s ≠ v := fun h => hv (h ▸ hs)
        exact hdist (by simp [edgeSystem, hsu, hsv])
      | inr s => exact hdist (by simp [edgeSystem])
    · intro u v hu hv
      by_contra huv
      let w : A := Classical.choice inferInstance
      have he : bipartiteEdge w u ≠ bipartiteEdge w v :=
        fun h => huv (bipartiteEdge_injective h).2
      obtain ⟨s, hs, hdist⟩ := hres _ _ he
      cases s with
      | inl s => exact hdist (by simp [edgeSystem])
      | inr s =>
        have hsu : s ≠ u := fun h => hu (h ▸ hs)
        have hsv : s ≠ v := fun h => hv (h ▸ hs)
        exact hdist (by simp [edgeSystem, hsu, hsv])
  · intro h e f hef
    obtain ⟨u, v, rfl⟩ := exists_bipartiteEdge e
    obtain ⟨u', v', rfl⟩ := exists_bipartiteEdge f
    by_cases hu : u = u'
    · subst u'
      have hv : v ≠ v' := fun hv => hef (hv ▸ rfl)
      rcases marked_of_missing_unique_right S h hv with hmark | hmark
      · exact ⟨.inr v, hmark, by simp [edgeSystem, hv]⟩
      · exact ⟨.inr v', hmark, by simp [edgeSystem, hv.symm]⟩
    · rcases marked_of_missing_unique_left S h hu with hmark | hmark
      · exact ⟨.inl u, hmark, by simp [edgeSystem, hu]⟩
      · exact ⟨.inl u', hmark, by simp [edgeSystem, Ne.symm hu]⟩

omit [Fintype A] [Fintype B] in
theorem edge_resolving_bipartite_iff_vertex [Nontrivial A] [Nontrivial B]
    (S : Finset (A ⊕ B)) :
    (edgeSystem K).Resolving S ↔ (vertexSystem K).Resolving S := by
  rw [edge_resolving_bipartite_iff, vertex_resolving_bipartite_iff]

private theorem exists_marked_left_ne (ha : 3 ≤ Fintype.card A)
    (S : Finset (A ⊕ B)) (h : BipartitePartCondition S) (a : A) :
    ∃ s : A, .inl s ∈ S ∧ s ≠ a := by
  have hc := (bipartitePartCondition_iff_card S).mp h
  have hlt : ({a} : Finset A).card < S.toLeft.card := by simp only [Finset.card_singleton]; omega
  obtain ⟨s, hs, hsa⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨s, Finset.mem_toLeft.mp hs, by simpa using hsa⟩

private theorem exists_marked_right_ne (hb : 3 ≤ Fintype.card B)
    (S : Finset (A ⊕ B)) (h : BipartitePartCondition S) (a : B) :
    ∃ s : B, .inr s ∈ S ∧ s ≠ a := by
  have hc := (bipartitePartCondition_iff_card S).mp h
  have hlt : ({a} : Finset B).card < S.toRight.card := by simp only [Finset.card_singleton]; omega
  obtain ⟨s, hs, hsa⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨s, Finset.mem_toRight.mp hs, by simpa using hsa⟩

private theorem bipartite_vertex_edge_separates [Nonempty A] [Nonempty B]
    (ha : 3 ≤ Fintype.card A) (hb : 3 ≤ Fintype.card B)
    (S : Finset (A ⊕ B)) (h : BipartitePartCondition S) (x : A ⊕ B) (e : (K).edgeSet) :
    ∃ s ∈ S, (K).dist s x ≠ edgeDist K s e := by
  obtain ⟨u, v, rfl⟩ := exists_bipartiteEdge e
  cases x with
  | inl x =>
    by_cases hxu : x = u
    · subst x
      obtain ⟨s, hs, hsu⟩ := exists_marked_left_ne ha S h u
      exact ⟨.inl s, hs, by simp [bipartite_dist_inl hsu, hsu]⟩
    · rcases marked_of_missing_unique_left S h hxu with hx | hu
      · exact ⟨.inl x, hx, by simp [hxu]⟩
      · exact ⟨.inl u, hu, by simp [bipartite_dist_inl (Ne.symm hxu)]⟩
  | inr x =>
    by_cases hxv : x = v
    · subst x
      obtain ⟨s, hs, hsv⟩ := exists_marked_right_ne hb S h v
      exact ⟨.inr s, hs, by simp [bipartite_dist_inr hsv, hsv]⟩
    · rcases marked_of_missing_unique_right S h hxv with hx | hv
      · exact ⟨.inr x, hx, by simp [hxv]⟩
      · exact ⟨.inr v, hv, by simp [bipartite_dist_inr (Ne.symm hxv)]⟩

/-- For parts of size at least three, mixed and standard resolving families coincide. -/
theorem mixed_resolving_bipartite_iff
    (ha : 3 ≤ Fintype.card A) (hb : 3 ≤ Fintype.card B) (S : Finset (A ⊕ B)) :
    MixedResolving K S ↔ BipartitePartCondition S := by
  haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  haveI : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro h
    apply (vertex_resolving_bipartite_iff S).mp
    intro x y hxy
    exact h (.vertex x) (.vertex y) (fun he => hxy (ResolverSystem.MixedObj.vertex.inj he))
  · intro h X Y hXY
    cases X with
    | vertex x =>
      cases Y with
      | vertex y =>
        exact (vertex_resolving_bipartite_iff S).mpr h x y
          (fun he => hXY (congrArg ResolverSystem.MixedObj.vertex he))
      | edge e => exact bipartite_vertex_edge_separates ha hb S h x e
    | edge e =>
      cases Y with
      | vertex x =>
        obtain ⟨s, hs, hne⟩ := bipartite_vertex_edge_separates ha hb S h x e
        exact ⟨s, hs, hne.symm⟩
      | edge f =>
        exact (edge_resolving_bipartite_iff S).mpr h e f
          (fun he => hXY (congrArg ResolverSystem.MixedObj.edge he))

theorem mixed_resolving_bipartite_iff_vertex
    (ha : 3 ≤ Fintype.card A) (hb : 3 ≤ Fintype.card B) (S : Finset (A ⊕ B)) :
    MixedResolving K S ↔ (vertexSystem K).Resolving S := by
  haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  haveI : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [mixed_resolving_bipartite_iff ha hb, vertex_resolving_bipartite_iff]

omit [Fintype A] [Fintype B] in
/-- A complete bipartite graph with nonempty parts is connected. -/
theorem connected_bipartite [Nonempty A] [Nonempty B] : (K).Connected := by
  refine ⟨?_⟩
  intro x y
  by_cases h : x = y
  · subst y; exact .rfl
  · apply SimpleGraph.Reachable.of_dist_ne_zero
    cases x with
    | inl x =>
      cases y with
      | inl y => simp [bipartite_dist_inl (by simpa using h)]
      | inr y => simp
    | inr x =>
      cases y with
      | inl y => simp
      | inr y => simp [bipartite_dist_inr (by simpa using h)]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- In these graphs no vertex has a maximal neighbor. -/
theorem bipartite_no_maximalNeighbor [Nontrivial A] [Nontrivial B] (w : A ⊕ B) :
    ¬ ∃ v, IsMaximalNeighbor K w v := by
  rintro ⟨v, hv, hmax⟩
  cases w with
  | inl w =>
    cases v with
    | inl v => simp [completeBipartiteGraph_adj] at hv
    | inr v =>
      obtain ⟨u, huv⟩ := exists_ne v
      have hm := hmax (.inr u) (by simp [completeBipartiteGraph_adj])
      simp [completeBipartiteGraph_adj, huv] at hm
  | inr w =>
    cases v with
    | inr v => simp [completeBipartiteGraph_adj] at hv
    | inl v =>
      obtain ⟨u, huv⟩ := exists_ne v
      have hm := hmax (.inl u) (by simp [completeBipartiteGraph_adj])
      simp [completeBipartiteGraph_adj, huv] at hm

private theorem mixed_resolving_bipartite_of_card_pred_le [Nontrivial A] [Nontrivial B]
    (S : Finset (A ⊕ B)) (hc : Fintype.card (A ⊕ B) - 1 ≤ S.card) : MixedResolving K S := by
  by_cases hall : S = Finset.univ
  · rw [hall]
    exact full_mixed_resolving _ connected_bipartite
  · obtain ⟨w, hw⟩ := not_forall.mp (fun h => hall (Finset.eq_univ_iff_forall.mpr h))
    have huniq := (card_pred_le_iff_missing_unique S).mp hc
    have hsub : (Finset.univ : Finset (A ⊕ B)).erase w ⊆ S := by
      intro s hs
      by_contra hnot
      exact (Finset.mem_erase.mp hs).1 (huniq s w hnot hw)
    exact ResolverSystem.resolving_mono _ hsub
      ((coSingleton_mixed_resolving_iff _ connected_bipartite w).mpr (bipartite_no_maximalNeighbor w))

omit [Fintype B] in
private theorem not_mixed_bipartite_two_missing_cross [Nontrivial A] [Nontrivial B]
    (ha : Fintype.card A = 2) (S : Finset (A ⊕ B)) (u : A) (v : B)
    (hu : .inl u ∉ S) (hv : .inr v ∉ S) : ¬ MixedResolving K S := by
  obtain ⟨y, hyu⟩ := exists_ne u
  have hall : (Finset.univ : Finset A) = {u, y} := by
    apply (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    simp [ha, Finset.card_pair (Ne.symm hyu)]
  have hy (s : A) (hs : .inl s ∈ S) : s = y := by
    have hmem : s ∈ ({u, y} : Finset A) := by rw [← hall]; simp
    rcases (show s = u ∨ s = y by simpa using hmem) with hsu | hsy
    · exact False.elim (hu (hsu ▸ hs))
    · exact hsy
  intro hres
  have hne : (ResolverSystem.MixedObj.vertex (.inl y) : MixedObject K) ≠
      .edge (bipartiteEdge y v) := by intro he; cases he
  obtain ⟨s, hs, hdist⟩ := hres _ _ hne
  cases s with
  | inl s => exact hdist (by simp [hy s hs])
  | inr s =>
    have hsv : s ≠ v := fun heq => hv (heq ▸ hs)
    exact hdist (by simp [hsv])

/-- For `K_{2,b}`, the mixed resolving sets omit at most one vertex in total. -/
theorem mixed_resolving_bipartite_two_iff [Nontrivial A] [Nontrivial B]
    (ha : Fintype.card A = 2) (S : Finset (A ⊕ B)) :
    MixedResolving K S ↔ Fintype.card (A ⊕ B) - 1 ≤ S.card := by
  constructor
  · intro hres
    have hpart : BipartitePartCondition S := by
      apply (vertex_resolving_bipartite_iff S).mp
      intro x y hxy
      exact hres (.vertex x) (.vertex y) (fun he => hxy (ResolverSystem.MixedObj.vertex.inj he))
    rw [card_pred_le_iff_missing_unique]
    intro x y hx hy
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (hpart.1 x y hx hy)
      | inr y => exact False.elim (not_mixed_bipartite_two_missing_cross ha S x y hx hy hres)
    | inr x =>
      cases y with
      | inl y => exact False.elim (not_mixed_bipartite_two_missing_cross ha S y x hy hx hres)
      | inr y => exact congrArg Sum.inr (hpart.2 x y hx hy)
  · exact mixed_resolving_bipartite_of_card_pred_le S

/-- The mixed `K_{2,b}` formula is the complete-graph standard formula. -/
theorem mixedPDimClosedForm_bipartite_two [Nontrivial A] [Nontrivial B] (ha : Fintype.card A = 2) :
    mixedPDimClosedForm K = (Fintype.card (A ⊕ B) : Rat) * (harmonic (Fintype.card (A ⊕ B)) - 1) := by
  unfold mixedPDimClosedForm
  rw [pdimClosedForm_congr (fun S => (mixed_resolving_bipartite_two_iff ha S).trans
    (vertex_resolving_completeGraph_iff S).symm)]
  exact pdimClosedForm_completeGraph_vertex Fintype.card_pos

open Polynomial

private theorem resolvingPolynomial_disjSum
    (P : Finset A → Prop) (Q : Finset B → Prop) :
    resolvingPolynomial (A ⊕ B) (fun S => P S.toLeft ∧ Q S.toRight) =
      resolvingPolynomial A P * resolvingPolynomial B Q := by
  unfold resolvingPolynomial
  symm
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij'
    (fun p _ => p.1.disjSum p.2) (fun S _ => (S.toLeft, S.toRight)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hp
    simpa using And.intro (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  · intro S hS
    obtain ⟨_, hp, hq⟩ := Finset.mem_filter.mp hS
    simp [hp, hq]
  · intro p hp
    simp
  · intro S hS
    exact Finset.toLeft_disjSum_toRight
  · intro p hp
    simp [pow_add]

private theorem resolvingCount_card_threshold {C : Type*} [Fintype C] [DecidableEq C]
    (m k : Nat) :
    resolvingCount C (fun S => m ≤ S.card) k =
      if m ≤ k then Nat.choose (Fintype.card C) k else 0 := by
  unfold resolvingCount
  by_cases hk : m ≤ k
  · rw [if_pos hk]
    have hf : ((Finset.univ : Finset C).powersetCard k).filter (fun S => m ≤ S.card) =
        (Finset.univ : Finset C).powersetCard k := by
      apply Finset.filter_eq_self.mpr
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
      exact hk
    simp [hf]
  · rw [if_neg hk]
    have hf : ((Finset.univ : Finset C).powersetCard k).filter (fun S => m ≤ S.card) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hS, hcard⟩ := Finset.mem_filter.mp hS
      rw [(Finset.mem_powersetCard.mp hS).2] at hcard
      exact hk hcard
    simp [hf]

private theorem resolvingPolynomial_card_pred {D : Type*} [Fintype D] [DecidableEq D]
    (hn : 0 < Fintype.card D) :
    resolvingPolynomial D (fun S => Fintype.card D - 1 ≤ S.card) =
      C (Fintype.card D : Int) * X ^ (Fintype.card D - 1) + X ^ Fintype.card D := by
  ext k
  rw [coeff_resolvingPolynomial, resolvingCount_card_threshold, coeff_add,
    coeff_C_mul_X_pow, coeff_X_pow]
  by_cases hk : k = Fintype.card D - 1
  · subst k
    have hne : Fintype.card D - 1 ≠ Fintype.card D := by omega
    rw [if_pos le_rfl, if_pos rfl, if_neg hne]
    rw [← Nat.choose_symm (by omega : Fintype.card D - 1 ≤ Fintype.card D)]
    have hd : Fintype.card D - (Fintype.card D - 1) = 1 := by omega
    simp [hd]
  · by_cases hk' : k = Fintype.card D
    · subst k
      simp [hk]
    · have heq : (if Fintype.card D - 1 ≤ k then Nat.choose (Fintype.card D) k else 0) = 0 := by
        split_ifs with h
        · exact Nat.choose_eq_zero_of_lt (by omega)
        · rfl
      rw [heq]
      simp only [hk, hk', if_false, Nat.cast_zero, add_zero]

/-- The bipartite standard resolving polynomial is the product of its two part factors. -/
theorem resolvingPolynomial_bipartite [Nontrivial A] [Nontrivial B] :
    resolvingPolynomial (A ⊕ B) (vertexSystem K).Resolving =
      (C (Fintype.card A : Int) * X ^ (Fintype.card A - 1) + X ^ Fintype.card A) *
      (C (Fintype.card B : Int) * X ^ (Fintype.card B - 1) + X ^ Fintype.card B) := by
  calc
    _ = resolvingPolynomial (A ⊕ B) (fun S =>
        (Fintype.card A - 1 ≤ S.toLeft.card) ∧ (Fintype.card B - 1 ≤ S.toRight.card)) :=
      resolvingPolynomial_congr (fun S => (vertex_resolving_bipartite_iff S).trans
        (bipartitePartCondition_iff_card S))
    _ = resolvingPolynomial A (fun S => Fintype.card A - 1 ≤ S.card) *
        resolvingPolynomial B (fun S => Fintype.card B - 1 ≤ S.card) := by
      convert resolvingPolynomial_disjSum (fun S : Finset A => Fintype.card A - 1 ≤ S.card)
        (fun S : Finset B => Fintype.card B - 1 ≤ S.card) using 1
      all_goals congr 1
      all_goals
        unfold resolvingPolynomial
        congr 1
        ext S
        simp
    _ = _ := by rw [resolvingPolynomial_card_pred Fintype.card_pos,
      resolvingPolynomial_card_pred Fintype.card_pos]

/-- Consequently the edge resolving polynomial is the same product. -/
theorem edge_resolvingPolynomial_bipartite [Nontrivial A] [Nontrivial B] :
    resolvingPolynomial (A ⊕ B) (edgeSystem K).Resolving =
      (C (Fintype.card A : Int) * X ^ (Fintype.card A - 1) + X ^ Fintype.card A) *
      (C (Fintype.card B : Int) * X ^ (Fintype.card B - 1) + X ^ Fintype.card B) := by
  rw [resolvingPolynomial_congr edge_resolving_bipartite_iff_vertex, resolvingPolynomial_bipartite]

/-- For parts of size at least three, the mixed resolving polynomial is the same product. -/
theorem mixed_resolvingPolynomial_bipartite
    (ha : 3 ≤ Fintype.card A) (hb : 3 ≤ Fintype.card B) :
    mixedResolvingPolynomial K =
      (C (Fintype.card A : Int) * X ^ (Fintype.card A - 1) + X ^ Fintype.card A) *
      (C (Fintype.card B : Int) * X ^ (Fintype.card B - 1) + X ^ Fintype.card B) := by
  haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  haveI : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  unfold mixedResolvingPolynomial
  rw [resolvingPolynomial_congr (mixed_resolving_bipartite_iff_vertex ha hb), resolvingPolynomial_bipartite]

private theorem two_part_polynomial_expand (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (C (a : Int) * X ^ (a - 1) + X ^ a) *
      (C (b : Int) * X ^ (b - 1) + X ^ b) =
    C ((a : Int) * b) * X ^ (a + b - 2) +
      C ((a : Int) + b) * X ^ (a + b - 1) + (X : Polynomial Int) ^ (a + b) := by
  calc
    _ = (C (a : Int) * C (b : Int)) * (X ^ (a - 1) * X ^ (b - 1)) +
        C (a : Int) * (X ^ (a - 1) * X ^ b) +
        C (b : Int) * (X ^ a * X ^ (b - 1)) + X ^ a * X ^ b := by ring
    _ = _ := by
      simp only [← C_mul, ← pow_add]
      have h0 : a - 1 + (b - 1) = a + b - 2 := by omega
      have h1 : a - 1 + b = a + b - 1 := by omega
      have h2 : a + (b - 1) = a + b - 1 := by omega
      rw [h0, h1, h2, C_add]
      ring

/-- Expanded bipartite standard profile: coefficients are `ab`, `N`, `1` in
    degrees `N-2`, `N-1`, `N`, respectively. -/
theorem resolvingPolynomial_bipartite_expanded [Nontrivial A] [Nontrivial B] :
    resolvingPolynomial (A ⊕ B) (vertexSystem K).Resolving =
      C ((Fintype.card A : Int) * Fintype.card B) * X ^ (Fintype.card (A ⊕ B) - 2) +
      C (Fintype.card (A ⊕ B) : Int) * X ^ (Fintype.card (A ⊕ B) - 1) +
      X ^ Fintype.card (A ⊕ B) := by
  rw [resolvingPolynomial_bipartite]
  simpa using two_part_polynomial_expand (Fintype.card A) (Fintype.card B)
    Fintype.card_pos Fintype.card_pos

private theorem couponPolynomialFunctional_monomial (n k : Nat) (c : Int) (hn : 0 < n)
    (hk : k < n) :
    couponPolynomialFunctional n (C c * (X : Polynomial Int) ^ k) =
      (c : Rat) / (Nat.choose (n - 1) k : Rat) := by
  unfold couponPolynomialFunctional
  rw [couponSum_eq_sum_div_choose_pred hn]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
  · simp
  · intro j hj hjk
    simp [hjk]

private theorem couponPolynomialFunctional_X_pow_self (n : Nat) :
    couponPolynomialFunctional n ((X : Polynomial Int) ^ n) = 0 := by
  unfold couponPolynomialFunctional couponSum
  apply Finset.sum_eq_zero
  intro k hk
  have hne : k ≠ n := by have := Finset.mem_range.mp hk; omega
  simp [coeff_X_pow, hne]

/-- The standard complete-bipartite expectation is `N (H_N - 1) - ab/(N-1)`. -/
theorem pdimClosedForm_bipartite_vertex [Nontrivial A] [Nontrivial B] :
    pdimClosedForm (A ⊕ B) (vertexSystem K).Resolving =
      (Fintype.card (A ⊕ B) : Rat) * (harmonic (Fintype.card (A ⊕ B)) - 1) -
      (Fintype.card A : Rat) * Fintype.card B / (Fintype.card (A ⊕ B) - 1 : Nat) := by
  let n := Fintype.card (A ⊕ B)
  have ha : 2 ≤ Fintype.card A := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hb : 2 ≤ Fintype.card B := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hn : 4 ≤ n := by dsimp [n]; rw [Fintype.card_sum]; omega
  rw [pdimClosedForm_eq_harmonic_sub_functional, resolvingPolynomial_bipartite_expanded,
    couponPolynomialFunctional_add, couponPolynomialFunctional_add,
    couponPolynomialFunctional_X_pow_self,
    couponPolynomialFunctional_monomial _ _ _ (by omega : 0 < n) (by omega : n - 2 < n),
    couponPolynomialFunctional_monomial _ _ _ (by omega : 0 < n) (by omega : n - 1 < n)]
  change (n : Rat) * harmonic n -
    (((Fintype.card A : Int) * Fintype.card B : Int) / (Nat.choose (n - 1) (n - 2) : Rat) +
      (n : Rat) / (Nat.choose (n - 1) (n - 1) : Rat) + 0) = _
  have hchoose : Nat.choose (n - 1) (n - 2) = n - 1 := by
    rw [← Nat.choose_symm (by omega : n - 2 ≤ n - 1)]
    have heq : n - 1 - (n - 2) = 1 := by omega
    simp [heq]
  rw [hchoose]
  simp only [Nat.choose_self, Nat.cast_one, div_one, add_zero, Int.cast_mul, Int.cast_natCast]
  ring

/-- Edge and standard expectations coincide on complete bipartite graphs. -/
theorem pdimClosedForm_bipartite_edge [Nontrivial A] [Nontrivial B] :
    pdimClosedForm (A ⊕ B) (edgeSystem K).Resolving =
      (Fintype.card (A ⊕ B) : Rat) * (harmonic (Fintype.card (A ⊕ B)) - 1) -
      (Fintype.card A : Rat) * Fintype.card B / (Fintype.card (A ⊕ B) - 1 : Nat) := by
  rw [pdimClosedForm_congr edge_resolving_bipartite_iff_vertex]
  exact pdimClosedForm_bipartite_vertex

/-- For both part sizes at least three, the mixed expectation has the same formula. -/
theorem mixedPDimClosedForm_bipartite (ha : 3 ≤ Fintype.card A) (hb : 3 ≤ Fintype.card B) :
    mixedPDimClosedForm K =
      (Fintype.card (A ⊕ B) : Rat) * (harmonic (Fintype.card (A ⊕ B)) - 1) -
      (Fintype.card A : Rat) * Fintype.card B / (Fintype.card (A ⊕ B) - 1 : Nat) := by
  haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  haveI : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  unfold mixedPDimClosedForm
  rw [pdimClosedForm_congr (mixed_resolving_bipartite_iff_vertex ha hb)]
  exact pdimClosedForm_bipartite_vertex

/-- The standard resolving profile, read from the three nonzero coefficients. -/
theorem resolvingCount_bipartite [Nontrivial A] [Nontrivial B] (k : Nat) :
    (resolvingCount (A ⊕ B) (vertexSystem K).Resolving k : Int) =
      (if k = Fintype.card (A ⊕ B) - 2 then (Fintype.card A : Int) * Fintype.card B else 0) +
      (if k = Fintype.card (A ⊕ B) - 1 then (Fintype.card (A ⊕ B) : Int) else 0) +
      (if k = Fintype.card (A ⊕ B) then 1 else 0) := by
  rw [← coeff_resolvingPolynomial, resolvingPolynomial_bipartite_expanded]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow]

/-- The edge profile is identical to the standard profile. -/
theorem resolvingCount_bipartite_edge_eq [Nontrivial A] [Nontrivial B] (k : Nat) :
    resolvingCount (A ⊕ B) (edgeSystem K).Resolving k =
      resolvingCount (A ⊕ B) (vertexSystem K).Resolving k :=
  resolvingCount_congr edge_resolving_bipartite_iff_vertex k

variable [MeasurableSpace (A ⊕ B)] [MeasurableSingletonClass (A ⊕ B)]
open MeasureTheory

/-- The standard formula as an integral of the actual first hitting time. -/
theorem expected_bipartite_vertex [Nontrivial A] [Nontrivial B] :
    (∫ ω, (unboundedHittingTime (vertexSystem K).Resolving ∅ ω).toReal ∂iidDrawMeasure (A ⊕ B)) =
      ((Fintype.card (A ⊕ B) : Rat) * (harmonic (Fintype.card (A ⊕ B)) - 1) -
        (Fintype.card A : Rat) * Fintype.card B / (Fintype.card (A ⊕ B) - 1 : Nat) : Rat) := by
  rw [integral_hittingTime_eq_pdimClosedForm _ (ResolverSystem.resolving_upwardClosed _)
    (full_vertex_resolving _ connected_bipartite), pdimClosedForm_bipartite_vertex]

/-- The edge formula as an integral of the actual first hitting time. -/
theorem expected_bipartite_edge [Nontrivial A] [Nontrivial B] :
    (∫ ω, (unboundedHittingTime (edgeSystem K).Resolving ∅ ω).toReal ∂iidDrawMeasure (A ⊕ B)) =
      ((Fintype.card (A ⊕ B) : Rat) * (harmonic (Fintype.card (A ⊕ B)) - 1) -
        (Fintype.card A : Rat) * Fintype.card B / (Fintype.card (A ⊕ B) - 1 : Nat) : Rat) := by
  rw [integral_hittingTime_eq_pdimClosedForm _ (ResolverSystem.resolving_upwardClosed _)
    (full_edge_resolving _ connected_bipartite), pdimClosedForm_bipartite_edge]

/-- The mixed formula for parts of size at least three, as an actual expectation. -/
theorem expected_bipartite_mixed [Nonempty A] [Nonempty B] (ha : 3 ≤ Fintype.card A) (hb : 3 ≤ Fintype.card B) :
    (∫ ω, (unboundedHittingTime (MixedResolving K) ∅ ω).toReal ∂iidDrawMeasure (A ⊕ B)) =
      ((Fintype.card (A ⊕ B) : Rat) * (harmonic (Fintype.card (A ⊕ B)) - 1) -
        (Fintype.card A : Rat) * Fintype.card B / (Fintype.card (A ⊕ B) - 1 : Nat) : Rat) := by
  haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  haveI : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [integral_hittingTime_eq_pdimClosedForm (MixedResolving K) (ResolverSystem.resolving_upwardClosed _)
    (full_mixed_resolving _ connected_bipartite)]
  exact congrArg (fun q : Rat => (q : Real)) (mixedPDimClosedForm_bipartite ha hb)

/-- The mixed `K_{2,b}` formula as an actual expectation. -/
theorem expected_bipartite_two_mixed [Nontrivial A] [Nontrivial B] (ha : Fintype.card A = 2) :
    (∫ ω, (unboundedHittingTime (MixedResolving K) ∅ ω).toReal ∂iidDrawMeasure (A ⊕ B)) =
      ((Fintype.card (A ⊕ B) : Rat) * (harmonic (Fintype.card (A ⊕ B)) - 1) : Rat) := by
  rw [integral_hittingTime_eq_pdimClosedForm (MixedResolving K) (ResolverSystem.resolving_upwardClosed _)
    (full_mixed_resolving _ connected_bipartite)]
  exact congrArg (fun q : Rat => (q : Real)) (mixedPDimClosedForm_bipartite_two ha)

end ProbMetricDimProof.Graph
