import ProbMetricDimProof.Tree.SpiderOrderedExpectation
import ProbMetricDimProof.Tree.MixedResolving
import ProbMetricDimProof.Graph.DisjointUnion

/-!
# The spider `S_{k_1,...,k_ℓ}` built from its leg lengths

The vertex type is `SpiderVertex k`: a centre and, for each leg `i`, the
vertices `0, ..., k i - 1` ordered away from the centre. Distances are read off
an explicit table certified by `disjointUnion_edist_eq_table`, so the formulas of
Corollary 4.16 hold for the literal leg lengths `k`.
-/

namespace ProbMetricDimProof.Tree

open SimpleGraph
open scoped BigOperators

variable {I : Type*} (k : I → Nat)

namespace Spider

/-- Distance from the centre. -/
def height : SpiderVertex k → Nat
  | .inl _ => 0
  | .inr x => x.2.val + 1

/-- The leg containing a vertex; the centre lies on no leg. -/
def legOf : SpiderVertex k → Option I
  | .inl _ => none
  | .inr x => some x.1

/-- The centre of the spider. -/
def center : SpiderVertex k := .inl ()

variable {k}

theorem legOf_eq_none_iff (u : SpiderVertex k) : legOf k u = none ↔ height k u = 0 := by
  rcases u with ⟨⟩ | ⟨i, j⟩ <;> simp [legOf, height]

theorem eq_of_legOf_height {u v : SpiderVertex k} (hl : legOf k u = legOf k v)
    (hh : height k u = height k v) : u = v := by
  rcases u with ⟨⟩ | ⟨i, j⟩ <;> rcases v with ⟨⟩ | ⟨i', j'⟩
  · rfl
  · simp [legOf] at hl
  · simp [legOf] at hl
  · simp only [legOf, Option.some.injEq] at hl
    subst hl
    simp only [height, Nat.add_right_cancel_iff] at hh
    rw [Fin.ext hh]

theorem exists_of_legOf_eq_some {u : SpiderVertex k} {i : I} (h : legOf k u = some i) :
    ∃ j : Fin (k i), u = .inr ⟨i, j⟩ := by
  rcases u with ⟨⟩ | ⟨i', j⟩
  · simp [legOf] at h
  · simp only [legOf, Option.some.injEq] at h
    subst h
    exact ⟨j, rfl⟩

variable (k) [DecidableEq I]

/-- Height of the deepest common ancestor of two vertices. -/
def meet (u v : SpiderVertex k) : Nat :=
  if legOf k u = legOf k v then min (height k u) (height k v) else 0

/-- The proposed distance table. -/
def dist (u v : SpiderVertex k) : Nat := height k u + height k v - 2 * meet k u v

/-- Adjacent vertices lie on a common ray from the centre and differ in height by one. -/
def Adj (u v : SpiderVertex k) : Prop :=
  (legOf k u = legOf k v ∨ legOf k u = none ∨ legOf k v = none) ∧
    (height k u + 1 = height k v ∨ height k v + 1 = height k u)

instance Adj.decidable : DecidableRel (Adj k) := fun u v => by
  unfold Adj
  infer_instance

end Spider

open Spider

variable [DecidableEq I]

/-- The spider with legs of `k i` vertices. -/
def spiderGraph : SimpleGraph (SpiderVertex k) where
  Adj := Spider.Adj k
  symm := ⟨fun u v h => by
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, by omega⟩
    rcases h1 with h1 | h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h1)⟩
  loopless := ⟨fun u h => by
    obtain ⟨-, h⟩ := h
    omega⟩

instance spiderGraph_decidableAdj : DecidableRel (spiderGraph k).Adj := fun u v =>
  inferInstanceAs (Decidable (Spider.Adj k u v))

namespace Spider

variable {k}

private theorem zero_aux {a c : Option I} {x z : Nat} (ha : a = none ↔ x = 0)
    (hc : c = none ↔ z = 0) :
    x + z - 2 * (if a = c then min x z else 0) = 0 ↔ a = c ∧ x = z := by
  by_cases hac : a = c
  · subst hac
    simp only [if_true, true_and]
    omega
  · simp only [hac, if_false, false_and, iff_false]
    intro h
    have hx : x = 0 := by omega
    have hz : z = 0 := by omega
    exact hac ((ha.mpr hx).trans (hc.mpr hz).symm)

private theorem lip_aux {a b c : Option I} {x y z : Nat} (ha : a = none ↔ x = 0)
    (hb : b = none ↔ y = 0) (hab : a = b ∨ a = none ∨ b = none) (hxy : x + 1 = y ∨ y + 1 = x) :
    x + z - 2 * (if a = c then min x z else 0) ≤
      y + z - 2 * (if b = c then min y z else 0) + 1 := by
  rcases hab with hab | hab | hab
  · subst hab
    split_ifs <;> omega
  · have hx := ha.mp hab
    subst hab
    split_ifs <;> omega
  · have hy := hb.mp hab
    subst hab
    split_ifs <;> omega

omit [DecidableEq I] in
theorem height_center : height k (center k) = 0 := rfl

omit [DecidableEq I] in
theorem legOf_center : legOf k (center k) = none := rfl

omit [DecidableEq I] in
theorem height_pos_of_ne_center {u : SpiderVertex k} (hu : u ≠ center k) : 0 < height k u := by
  rcases u with ⟨⟩ | ⟨i, j⟩
  · exact absurd rfl hu
  · simp [height]

/-- The neighbour one step closer to the centre. -/
def parent : SpiderVertex k → SpiderVertex k
  | .inl _ => .inl ()
  | .inr x => if h : x.2.val = 0 then .inl () else .inr ⟨x.1, ⟨x.2.val - 1, by omega⟩⟩

omit [DecidableEq I] in
theorem height_parent (u : SpiderVertex k) : height k (parent u) = height k u - 1 := by
  rcases u with ⟨⟩ | ⟨i, j⟩
  · rfl
  · simp only [parent]
    split_ifs with h <;> simp [height] <;> omega

omit [DecidableEq I] in
theorem legOf_parent (u : SpiderVertex k) (hu : 1 < height k u) :
    legOf k (parent u) = legOf k u := by
  rcases u with ⟨⟩ | ⟨i, j⟩
  · rfl
  · simp only [height] at hu
    simp only [parent]
    rw [dif_neg (by omega)]
    rfl

omit [DecidableEq I] in
theorem parent_adj {u : SpiderVertex k} (hu : 0 < height k u) : (spiderGraph k).Adj u (parent u) := by
  refine ⟨?_, Or.inr (by rw [height_parent]; omega)⟩
  by_cases h1 : height k u = 1
  · right; right
    rw [legOf_eq_none_iff, height_parent]
    omega
  · left
    exact (legOf_parent u (by omega)).symm

omit [DecidableEq I] in
/-- The neighbour one step further from the centre, along the leg of `v`. -/
theorem exists_child_toward {u v : SpiderVertex k} (hlt : height k u < height k v)
    (hl : legOf k u = none ∨ legOf k u = legOf k v) :
    ∃ w, (spiderGraph k).Adj u w ∧ legOf k w = legOf k v ∧ height k w = height k u + 1 := by
  rcases v with ⟨⟩ | ⟨i, j⟩
  · simp [height] at hlt
  · change height k u < j.val + 1 at hlt
    refine ⟨.inr ⟨i, ⟨height k u, by have := j.isLt; omega⟩⟩, ⟨?_, Or.inl rfl⟩, rfl, rfl⟩
    rcases hl with hl | hl
    · exact Or.inr (Or.inl hl)
    · exact Or.inl hl

theorem dist_eq_zero_iff (u v : SpiderVertex k) : dist k u v = 0 ↔ u = v := by
  unfold dist meet
  rw [zero_aux (legOf_eq_none_iff u) (legOf_eq_none_iff v)]
  exact ⟨fun h => eq_of_legOf_height h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

theorem dist_lip (u w v : SpiderVertex k) (h : (spiderGraph k).Adj u w) :
    dist k u v ≤ dist k w v + 1 := by
  unfold dist meet
  exact lip_aux (legOf_eq_none_iff u) (legOf_eq_none_iff w) h.1 h.2

theorem dist_step (u v : SpiderVertex k) (huv : u ≠ v) :
    ∃ w, (spiderGraph k).Adj u w ∧ dist k w v + 1 = dist k u v := by
  have hu0 := legOf_eq_none_iff u
  have hv0 := legOf_eq_none_iff v
  have hne : ¬ (legOf k u = legOf k v ∧ height k u = height k v) :=
    fun h => huv (eq_of_legOf_height h.1 h.2)
  by_cases hA : height k u < height k v ∧ (legOf k u = none ∨ legOf k u = legOf k v)
  · obtain ⟨w, hw, hwl, hwh⟩ := exists_child_toward hA.1 hA.2
    refine ⟨w, hw, ?_⟩
    unfold dist meet
    rw [if_pos hwl, hwh]
    by_cases huv' : legOf k u = legOf k v
    · rw [if_pos huv']
      omega
    · rw [if_neg huv']
      have : height k u = 0 := hu0.mp (hA.2.resolve_right huv')
      omega
  · have hpos : 0 < height k u := by
      by_contra h0
      have hc : legOf k u = none := hu0.mpr (by omega)
      have hv : height k v = 0 := by
        by_contra hv
        exact hA ⟨by omega, Or.inl hc⟩
      exact hne ⟨hc.trans (hv0.mpr hv).symm, by omega⟩
    have hunone : legOf k u ≠ none := fun h => by have := hu0.mp h; omega
    refine ⟨parent u, parent_adj hpos, ?_⟩
    unfold dist meet
    rw [height_parent]
    by_cases hl : legOf k u = legOf k v
    · rw [if_pos hl]
      have hgt : height k v < height k u := by
        have : ¬ height k u < height k v := fun h => hA ⟨h, Or.inr hl⟩
        have : height k u ≠ height k v := fun h => hne ⟨hl, h⟩
        omega
      have h1 : 1 < height k u := by
        by_contra h1
        have : height k v = 0 := by omega
        exact hunone (hl.trans (hv0.mpr this))
      rw [legOf_parent u h1, if_pos hl]
      omega
    · rw [if_neg hl]
      by_cases h1 : height k u = 1
      · have hp : legOf k (parent u) = none := by
          rw [legOf_eq_none_iff, height_parent]; omega
        rw [hp]
        split_ifs <;> omega
      · rw [legOf_parent u (by omega), if_neg hl]
        omega

theorem spiderGraph_edist (u v : SpiderVertex k) :
    (spiderGraph k).edist u v = (dist k u v : ℕ∞) :=
  Graph.disjointUnion_edist_eq_table (spiderGraph k) (dist k) dist_eq_zero_iff dist_step
    dist_lip u v

theorem spiderGraph_dist (u v : SpiderVertex k) : (spiderGraph k).dist u v = dist k u v := by
  simp [SimpleGraph.dist, spiderGraph_edist]

end Spider

open Spider

theorem spiderGraph_connected : (spiderGraph k).Connected where
  preconnected u v := edist_ne_top_iff_reachable.mp (by rw [spiderGraph_edist]; simp)
  nonempty := ⟨center k⟩

variable [Fintype I]

/-- Every edge joins a non-centre vertex to its parent. -/
private noncomputable def parentEdge : {u : SpiderVertex k // u ≠ center k} → (spiderGraph k).edgeSet :=
  fun u => ⟨s(u.val, parent u.val), parent_adj (height_pos_of_ne_center u.2)⟩

omit [Fintype I] in
private theorem parentEdge_bijective : Function.Bijective (parentEdge k) := by
  constructor
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    have hval := congrArg Subtype.val h
    simp only [parentEdge, Sym2.eq_iff] at hval
    rcases hval with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · have a := congrArg (height k) h1
      have b := congrArg (height k) h2
      rw [height_parent] at a b
      have hu0 := height_pos_of_ne_center hu
      omega
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf u w =>
      obtain ⟨hl, hh⟩ := he
      have key : ∀ a b : SpiderVertex k, Spider.Adj k a b → height k a + 1 = height k b →
          b ≠ center k ∧ parent b = a := by
        intro a b hab habh
        have hb0 : height k b ≠ 0 := by omega
        refine ⟨fun h => hb0 (h ▸ height_center), ?_⟩
        apply eq_of_legOf_height _ (by rw [height_parent]; omega)
        by_cases h1 : height k b = 1
        · rw [(legOf_eq_none_iff _).mpr (by rw [height_parent]; omega),
            (legOf_eq_none_iff a).mpr (by omega)]
        · rw [legOf_parent b (by omega)]
          rcases hab.1 with h | h | h
          · exact h.symm
          · exact absurd ((legOf_eq_none_iff a).mp h) (by omega)
          · exact absurd ((legOf_eq_none_iff b).mp h) hb0
      rcases hh with hh | hh
      · obtain ⟨hw, hpw⟩ := key u w ⟨hl, Or.inl hh⟩ hh
        refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
        simp only [parentEdge, hpw, Sym2.eq_swap]
      · have hl' : Spider.Adj k w u := (show (spiderGraph k).Adj u w from ⟨hl, Or.inr hh⟩).symm
        obtain ⟨hu, hpu⟩ := key w u hl' hh
        exact ⟨⟨u, hu⟩, Subtype.ext (by simp only [parentEdge, hpu])⟩

theorem spiderGraph_isTree : (spiderGraph k).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨spiderGraph_connected k, ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ (parentEdge_bijective k))]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Nat.card_eq_fintype_card]
  have : 0 < Fintype.card (SpiderVertex k) := Fintype.card_pos_iff.mpr ⟨center k⟩
  omega

omit [DecidableEq I] in
theorem card_spiderVertex : Fintype.card (SpiderVertex k) = 1 + ∑ i, k i := by
  simp [Fintype.card_sum, Fintype.card_sigma]

namespace Spider

variable {k}

omit [Fintype I] in
/-- Distance from a vertex `t` steps out along leg `a`. -/
theorem dist_leg (a : I) (j : Fin (k a)) (z : SpiderVertex k) :
    dist k (.inr ⟨a, j⟩) z =
      if legOf k z = some a then (j.val + 1 - height k z) + (height k z - (j.val + 1))
      else j.val + 1 + height k z := by
  have he : height k (.inr ⟨a, j⟩ : SpiderVertex k) = j.val + 1 := rfl
  unfold dist meet
  change height k (.inr ⟨a, j⟩) + height k z - 2 * (if some a = legOf k z then _ else 0) = _
  by_cases h : legOf k z = some a
  · rw [if_pos h.symm, if_pos h]
    omega
  · rw [if_neg (Ne.symm h), if_neg h]
    omega

omit [Fintype I] [DecidableEq I] in
theorem height_pos_of_legOf_eq_some {z : SpiderVertex k} {a : I} (h : legOf k z = some a) :
    0 < height k z := by
  have := (legOf_eq_none_iff z).not.mp (by rw [h]; simp)
  omega

theorem mem_missingLegs (S : Finset (SpiderVertex k)) (a : I) :
    a ∈ missingLegs k S ↔ ∀ j : Fin (k a), (.inr ⟨a, j⟩ : SpiderVertex k) ∉ S := by
  simp [missingLegs]

private theorem two_hit_legs (M : Finset I) (hM : M.card ≤ 1) (hI : 3 ≤ Fintype.card I)
    (p q : Option I) (h : ∀ l, l ∉ M → some l = p ∨ some l = q) :
    ∃ a b, p = some a ∧ q = some b ∧ a ≠ b ∧ a ∉ M ∧ b ∉ M := by
  classical
  have hc : 1 < Mᶜ.card := by rw [Finset.card_compl]; omega
  obtain ⟨l₁, h₁, l₂, h₂, hne⟩ := Finset.one_lt_card.mp hc
  rw [Finset.mem_compl] at h₁ h₂
  rcases h l₁ h₁ with e₁ | e₁ <;> rcases h l₂ h₂ with e₂ | e₂
  · exact absurd (Option.some.inj (e₁.trans e₂.symm)) hne
  · exact ⟨l₁, l₂, e₁.symm, e₂.symm, hne, h₁, h₂⟩
  · exact ⟨l₂, l₁, e₂.symm, e₁.symm, Ne.symm hne, h₂, h₁⟩
  · exact absurd (Option.some.inj (e₁.trans e₂.symm)) hne

end Spider

open Spider

/-- Corollary 4.16: a landmark set resolves the spider exactly when it misses at most one leg. -/
theorem spiderGraph_resolving_iff (hk : ∀ i, 0 < k i) (hI : 3 ≤ Fintype.card I)
    (S : Finset (SpiderVertex k)) :
    Graph.Resolving (spiderGraph k) S ↔ SpiderResolving k S := by
  unfold Graph.Resolving ResolverSystem.Resolving ResolverSystem.Separates SpiderResolving
  simp only [Graph.resolverSystem, spiderGraph_dist]
  constructor
  · intro hres
    by_contra hcard
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (missingLegs k S).card)
    have hxy : (.inr ⟨i, ⟨0, hk i⟩⟩ : SpiderVertex k) ≠ .inr ⟨j, ⟨0, hk j⟩⟩ :=
      fun h => hij (Option.some.inj (congrArg (legOf k) h))
    obtain ⟨s, hs, hd⟩ := hres _ _ hxy
    have hsi : legOf k s ≠ some i := fun h => by
      obtain ⟨j', rfl⟩ := exists_of_legOf_eq_some h
      exact (mem_missingLegs S i).mp hi j' hs
    have hsj : legOf k s ≠ some j := fun h => by
      obtain ⟨j', rfl⟩ := exists_of_legOf_eq_some h
      exact (mem_missingLegs S j).mp hj j' hs
    apply hd
    have e₁ : legOf k (.inr ⟨i, ⟨0, hk i⟩⟩ : SpiderVertex k) = some i := rfl
    have e₂ : legOf k (.inr ⟨j, ⟨0, hk j⟩⟩ : SpiderVertex k) = some j := rfl
    have h₁ : height k (.inr ⟨i, ⟨0, hk i⟩⟩ : SpiderVertex k) = 1 := rfl
    have h₂ : height k (.inr ⟨j, ⟨0, hk j⟩⟩ : SpiderVertex k) = 1 := rfl
    unfold Spider.dist Spider.meet
    rw [e₁, e₂, h₁, h₂, if_neg hsi, if_neg hsj]
  · intro hmiss x y hxy
    by_contra hall
    push Not at hall
    have hne : ¬ (legOf k x = legOf k y ∧ height k x = height k y) :=
      fun h => hxy (eq_of_legOf_height h.1 h.2)
    have hit : ∀ a, a ∉ missingLegs k S → ∃ j : Fin (k a), (.inr ⟨a, j⟩ : SpiderVertex k) ∈ S := by
      intro a ha
      rw [mem_missingLegs] at ha
      push Not at ha
      exact ha
    by_cases hh : height k x = height k y
    · have hl : legOf k x ≠ legOf k y := fun h => hne ⟨h, hh⟩
      obtain ⟨a, ha⟩ : ∃ a, legOf k x = some a := by
        cases h : legOf k x with
        | none =>
          have := (legOf_eq_none_iff x).mp h
          exact absurd (h.trans ((legOf_eq_none_iff y).mpr (by omega)).symm) hl
        | some a => exact ⟨a, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, legOf k y = some b := by
        cases h : legOf k y with
        | none =>
          have := (legOf_eq_none_iff y).mp h
          exact absurd (((legOf_eq_none_iff x).mpr (by omega)).trans h.symm) hl
        | some b => exact ⟨b, rfl⟩
      have hab : a ≠ b := fun h => hl (by rw [ha, hb, h])
      have hpos := height_pos_of_legOf_eq_some ha
      by_cases hma : a ∈ missingLegs k S
      · have hmb : b ∉ missingLegs k S := by
          intro hmb
          have : ({a, b} : Finset I) ⊆ missingLegs k S := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hma
            · rw [Finset.mem_singleton.mp hz]; exact hmb
          have := Finset.card_le_card this
          rw [Finset.card_pair hab] at this
          omega
        obtain ⟨j, hj⟩ := hit b hmb
        have h := hall _ hj
        rw [dist_leg, dist_leg, if_neg (by rw [ha]; exact fun h => hab (Option.some.inj h)),
          if_pos hb] at h
        omega
      · obtain ⟨j, hj⟩ := hit a hma
        have h := hall _ hj
        rw [dist_leg, dist_leg, if_pos ha,
          if_neg (by rw [hb]; exact fun h => hab (Option.some.inj h).symm)] at h
        omega
    · by_cases hfree : ∃ l, l ∉ missingLegs k S ∧ legOf k x ≠ some l ∧ legOf k y ≠ some l
      · obtain ⟨l, hl, hlx, hly⟩ := hfree
        obtain ⟨j, hj⟩ := hit l hl
        have h := hall _ hj
        rw [dist_leg, dist_leg, if_neg hlx, if_neg hly] at h
        omega
      · push Not at hfree
        obtain ⟨a, b, ha, hb, hab, hma, hmb⟩ := two_hit_legs _ hmiss hI (legOf k x) (legOf k y)
          (fun l hl => by
            by_cases hlx : legOf k x = some l
            · exact Or.inl hlx.symm
            · exact Or.inr (hfree l hl hlx).symm)
        obtain ⟨j, hj⟩ := hit a hma
        obtain ⟨j', hj'⟩ := hit b hmb
        have h₁ := hall _ hj
        have h₂ := hall _ hj'
        have hx := height_pos_of_legOf_eq_some ha
        have hy := height_pos_of_legOf_eq_some hb
        rw [dist_leg, dist_leg, if_pos ha,
          if_neg (by rw [hb]; exact fun h => hab (Option.some.inj h).symm)] at h₁
        rw [dist_leg, dist_leg, if_neg (by rw [ha]; exact fun h => hab (Option.some.inj h)),
          if_pos hb] at h₂
        omega

namespace Spider

variable {k}

/-- The far end of leg `i`. -/
def tip (hk : ∀ i, 0 < k i) (i : I) : SpiderVertex k := .inr ⟨i, ⟨k i - 1, by have := hk i; omega⟩⟩

omit [Fintype I] [DecidableEq I] in
private theorem adj_inr_iff (i : I) (j : Fin (k i)) (w : SpiderVertex k) :
    (spiderGraph k).Adj (.inr ⟨i, j⟩) w ↔
      w = parent (.inr ⟨i, j⟩) ∨ ∃ h : j.val + 1 < k i, w = .inr ⟨i, ⟨j.val + 1, h⟩⟩ := by
  constructor
  · rintro ⟨hl, hh⟩
    change j.val + 1 + 1 = height k w ∨ height k w + 1 = j.val + 1 at hh
    rcases hh with hh | hh
    · right
      have hw : legOf k w = some i := by
        rcases hl with hl | hl | hl
        · exact hl.symm
        · simp [legOf] at hl
        · exact absurd ((legOf_eq_none_iff w).mp hl) (by omega)
      obtain ⟨j', rfl⟩ := exists_of_legOf_eq_some hw
      change j.val + 1 + 1 = j'.val + 1 at hh
      exact ⟨by have := j'.isLt; omega, by congr; ext; simp only; omega⟩
    · left
      apply eq_of_legOf_height _ (by rw [height_parent]; change height k w = j.val + 1 - 1; omega)
      by_cases h1 : j.val = 0
      · rw [(legOf_eq_none_iff w).mpr (by omega),
          (legOf_eq_none_iff _).mpr (by rw [height_parent]; change j.val + 1 - 1 = 0; omega)]
      · rw [legOf_parent _ (by change 1 < j.val + 1; omega)]
        rcases hl with hl | hl | hl
        · exact hl.symm
        · simp [legOf] at hl
        · exact absurd ((legOf_eq_none_iff w).mp hl) (by omega)
  · rintro (rfl | ⟨h, rfl⟩)
    · exact parent_adj (by change 0 < j.val + 1; omega)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩

theorem isLeaf_iff (hk : ∀ i, 0 < k i) (hI : 2 ≤ Fintype.card I) (v : SpiderVertex k) :
    Graph.IsLeaf (spiderGraph k) v ↔ ∃ i, v = tip hk i := by
  unfold Graph.IsLeaf
  rw [degree_eq_one_iff_existsUnique_adj]
  constructor
  · rintro ⟨w, hw, huniq⟩
    rcases v with ⟨⟩ | ⟨i, j⟩
    · obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card I)
      have ha : (spiderGraph k).Adj (.inl ()) (.inr ⟨a, ⟨0, hk a⟩⟩) :=
        ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
      have hb : (spiderGraph k).Adj (.inl ()) (.inr ⟨b, ⟨0, hk b⟩⟩) :=
        ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
      have := (huniq _ ha).trans (huniq _ hb).symm
      exact absurd (Option.some.inj (congrArg (legOf k) this)) hab
    · refine ⟨i, ?_⟩
      by_cases hj : j.val + 1 < k i
      · have h1 := huniq _ ((adj_inr_iff i j _).mpr (Or.inl rfl))
        have h2 := huniq _ ((adj_inr_iff i j _).mpr (Or.inr ⟨hj, rfl⟩))
        have := congrArg (height k) (h1.trans h2.symm)
        rw [height_parent] at this
        change j.val + 1 - 1 = j.val + 1 + 1 at this
        omega
      · unfold tip
        congr
        ext
        simp only
        have := j.isLt
        omega
  · rintro ⟨i, rfl⟩
    refine ⟨parent (tip hk i), parent_adj (by unfold tip; change 0 < _ + 1; omega), ?_⟩
    intro w hw
    rcases (adj_inr_iff i _ w).mp hw with h | ⟨h, -⟩
    · exact h
    · simp only at h
      have := hk i
      omega

end Spider

open Spider

theorem spiderGraph_card_leaves (hk : ∀ i, 0 < k i) (hI : 2 ≤ Fintype.card I) :
    (Graph.treeLeavesFor (spiderGraph k)).card = Fintype.card I := by
  have hset : Graph.treeLeavesFor (spiderGraph k) = Finset.univ.image (tip hk) := by
    ext v
    simp [Graph.treeLeavesFor, isLeaf_iff hk hI, eq_comm]
  rw [hset, Finset.card_image_of_injective _ (fun a b h => by
    simpa [tip, legOf] using congrArg (legOf k) h), Finset.card_univ]

namespace Graph

attribute [local instance] Classical.propDecidable

/-- Corollary 4.16(i) for the spider with legs of `k i` vertices: the ordered-leg formula for
standard and edge resolution, and `pdim_m = n H_ℓ`. -/
theorem spiderGraph_pdim (hk : ∀ i, 0 < k i) (hI : 3 ≤ Fintype.card I) :
    pdimClosedForm (SpiderVertex k) (Resolving (spiderGraph k)) =
        ∑ t ∈ Finset.range (Fintype.card I - 1),
          ∑ xs ∈ orderedLegTuples t Finset.univ,
            (∏ s : Fin xs.length, (k (xs.get s) : Rat) /
              (legWeight k Finset.univ - ∑ i ∈ (xs.take s.val).toFinset, (k i : Rat))) *
            ((1 + ∑ i, k i : Nat) : Rat) /
              (legWeight k Finset.univ - ∑ i ∈ xs.toFinset, (k i : Rat)) ∧
      pdimClosedForm (SpiderVertex k) (EdgeResolving (spiderGraph k)) =
        pdimClosedForm (SpiderVertex k) (Resolving (spiderGraph k)) ∧
      ProbMetricDimProof.Graph.mixedPDimClosedForm (spiderGraph k) =
        ((1 + ∑ i, k i : Nat) : Rat) * harmonic (Fintype.card I) := by
  have hn : 3 ≤ Fintype.card (SpiderVertex k) := by
    rw [card_spiderVertex]
    have : Fintype.card I ≤ ∑ i, k i := by
      simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => Nat.succ_le_of_lt (hk i))
    omega
  haveI : Nontrivial (SpiderVertex k) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨?_, edge_pdimClosedForm_eq _ (spiderGraph_isTree k) hn, ?_⟩
  · rw [← card_spiderVertex, ← pdimClosedForm_spider_ordered_product k hk]
    exact pdimClosedForm_congr (spiderGraph_resolving_iff k hk hI)
  · rw [mixedPDimClosedForm_eq_card_mul_harmonic_leaves _ (spiderGraph_isTree k),
      spiderGraph_card_leaves k hk (by omega), card_spiderVertex]

/-- Corollary 4.16(ii): the balanced spider with `ℓ` legs of `b` vertices. -/
theorem balanced_spiderGraph_pdim (b : Nat) (hb : 0 < b) (hk : ∀ i, k i = b)
    (hI : 3 ≤ Fintype.card I) :
    pdimClosedForm (SpiderVertex k) (Resolving (spiderGraph k)) =
        ((Fintype.card I * b + 1 : Nat) : Rat) / b * (harmonic (Fintype.card I) - 1) ∧
      pdimClosedForm (SpiderVertex k) (EdgeResolving (spiderGraph k)) =
        ((Fintype.card I * b + 1 : Nat) : Rat) / b * (harmonic (Fintype.card I) - 1) ∧
      ProbMetricDimProof.Graph.mixedPDimClosedForm (spiderGraph k) =
        ((Fintype.card I * b + 1 : Nat) : Rat) * harmonic (Fintype.card I) := by
  have hk' : ∀ i, 0 < k i := fun i => hk i ▸ hb
  have hcard : 1 + ∑ i, k i = Fintype.card I * b + 1 := by
    simp only [hk, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  have hstd : pdimClosedForm (SpiderVertex k) (Resolving (spiderGraph k)) =
      ((Fintype.card I * b + 1 : Nat) : Rat) / b * (harmonic (Fintype.card I) - 1) := by
    rw [pdimClosedForm_congr (spiderGraph_resolving_iff k hk' hI),
      pdimClosedForm_balanced_spider k b hb hk (by omega), card_spiderVertex, hcard]
  obtain ⟨-, hedge, hmixed⟩ := spiderGraph_pdim k hk' hI
  rw [hcard] at hmixed
  exact ⟨hstd, hedge.trans hstd, hmixed⟩

/-- Corollary 4.16(iii): the star `K_{1,ℓ}` is the spider with all legs of one vertex. -/
theorem star_spiderGraph_pdim (hk : ∀ i, k i = 1) (hI : 3 ≤ Fintype.card I) :
    pdimClosedForm (SpiderVertex k) (Resolving (spiderGraph k)) =
        ((Fintype.card I + 1 : Nat) : Rat) * (harmonic (Fintype.card I) - 1) ∧
      pdimClosedForm (SpiderVertex k) (EdgeResolving (spiderGraph k)) =
        ((Fintype.card I + 1 : Nat) : Rat) * (harmonic (Fintype.card I) - 1) ∧
      ProbMetricDimProof.Graph.mixedPDimClosedForm (spiderGraph k) =
        ((Fintype.card I + 1 : Nat) : Rat) * harmonic (Fintype.card I) := by
  have h := balanced_spiderGraph_pdim k 1 one_pos hk hI
  simpa only [mul_one, Nat.cast_one, div_one] using h

end Graph

end ProbMetricDimProof.Tree
