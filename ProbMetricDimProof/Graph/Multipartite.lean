import ProbMetricDimProof.Graph.Complete
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Complete multipartite graphs

Vertices are dependent pairs consisting of a part index and a vertex in that
part. Distinct parts are completely joined. Standard resolving sets omit at
most one vertex per part. With at least three parts, edge and mixed resolving
sets omit at most one vertex in total.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {I : Type*} (A : I → Type*)

/-- The actual complete multipartite graph on the given vertex parts. -/
def multipartiteGraph : SimpleGraph (Sigma A) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

variable {A}
local notation "G" => multipartiteGraph A

private theorem multipartiteVertex_nonempty [Nonempty I] [∀ i, Nonempty (A i)] :
    Nonempty (Sigma A) := by
  let i : I := Classical.choice inferInstance
  exact ⟨⟨i, Classical.choice inferInstance⟩⟩

attribute [local instance] multipartiteVertex_nonempty

/-- Vertices in distinct parts are adjacent and have distance one. -/
theorem multipartite_dist_of_ne_part {x y : Sigma A} (h : x.1 ≠ y.1) :
    (G).dist x y = 1 := dist_eq_one_iff_adj.mpr h

section Geometry

variable [Nontrivial I] [∀ i, Nonempty (A i)]

/-- Distinct vertices in the same part have distance two. -/
theorem multipartite_dist_of_same_part {x y : Sigma A} (hpart : x.1 = y.1) (hne : x ≠ y) :
    (G).dist x y = 2 := by
  obtain ⟨j, hj⟩ := exists_ne x.1
  let w : Sigma A := ⟨j, Classical.choice inferInstance⟩
  let p : (G).Walk x y := .cons (Ne.symm hj : (G).Adj x w)
    (.cons (by simpa only [multipartiteGraph, hpart] using hj : (G).Adj w y) .nil)
  have hle := SimpleGraph.dist_le p
  have hlt := p.reachable.one_lt_dist_of_ne_of_not_adj hne (by simpa [multipartiteGraph] using hpart)
  have hp : p.length = 2 := rfl
  omega

/-- A complete multipartite graph with at least two nonempty parts is connected. -/
theorem connected_multipartite : (G).Connected := by
  refine ⟨?_⟩
  intro x y
  by_cases h : x = y
  · subst y; exact .rfl
  · apply SimpleGraph.Reachable.of_dist_ne_zero
    by_cases hp : x.1 = y.1
    · simp [multipartite_dist_of_same_part hp h]
    · simp [multipartite_dist_of_ne_part hp]

/-- The distance to an edge is zero at its endpoints and one everywhere else. -/
theorem multipartite_edgeDist (s : Sigma A) (e : (G).edgeSet) :
    edgeDist G s e = if s ∈ e.val then 0 else 1 := by
  by_cases hend : s ∈ e.val
  · rw [if_pos hend]
    exact (edgeDist_eq_zero_iff G connected_multipartite s e).mpr hend
  · rw [if_neg hend]
    have hpos : edgeDist G s e ≠ 0 :=
      fun h => hend ((edgeDist_eq_zero_iff G connected_multipartite s e).mp h)
    obtain ⟨x, y, hxy, rfl⟩ := exists_edge_endpoints G e
    have hle : edgeDist G s (edgeOfAdj G hxy) ≤ 1 := by
      rw [edgeDist_edgeOfAdj]
      by_cases hx : s.1 = x.1
      · have hy : s.1 ≠ y.1 := fun heq => hxy (hx.symm.trans heq)
        rw [multipartite_dist_of_ne_part hy]
        exact min_le_right _ _
      · rw [multipartite_dist_of_ne_part hx]
        exact min_le_left _ _
    omega

end Geometry

section NontrivialParts

variable [Nontrivial I] [∀ i, Nontrivial (A i)]

omit [Nontrivial I] in
/-- No vertex in a complete multipartite graph with nontrivial parts has a maximal neighbor. -/
theorem multipartite_no_maximalNeighbor (w : Sigma A) : ¬ ∃ v, IsMaximalNeighbor G w v := by
  rintro ⟨v, hwv, hmax⟩
  obtain ⟨z, hz⟩ := exists_ne v.2
  let u : Sigma A := ⟨v.1, z⟩
  have hu : u ≠ v := by intro h; exact hz (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have hwu : (G).Adj w u := hwv
  rcases hmax u hwu with h | h
  · exact hu h
  · exact h rfl

/-- A resolving family may leave at most one vertex unmarked in any given part. -/
def MultipartitePartCondition [DecidableEq (Sigma A)] (S : Finset (Sigma A)) : Prop :=
  ∀ x y : Sigma A, x.1 = y.1 → x ∉ S → y ∉ S → x = y

variable [DecidableEq (Sigma A)]

/-- The standard resolving criterion for actual complete multipartite graphs. -/
theorem vertex_resolving_multipartite_iff (S : Finset (Sigma A)) :
    (vertexSystem G).Resolving S ↔ MultipartitePartCondition S := by
  constructor
  · intro hres x y hp hx hy
    by_contra hxy
    obtain ⟨s, hs, hdist⟩ := hres x y hxy
    have hsx : s ≠ x := fun h => hx (h ▸ hs)
    have hsy : s ≠ y := fun h => hy (h ▸ hs)
    by_cases hsp : s.1 = x.1
    · have hspy : s.1 = y.1 := hsp.trans hp
      exact hdist (by simp [vertexSystem, multipartite_dist_of_same_part hsp hsx,
        multipartite_dist_of_same_part hspy hsy])
    · have hspy : s.1 ≠ y.1 := fun h => hsp (h.trans hp.symm)
      exact hdist (by simp [vertexSystem, multipartite_dist_of_ne_part hsp,
        multipartite_dist_of_ne_part hspy])
  · intro h x y hxy
    by_cases hx : x ∈ S
    · exact ⟨x, hx, by
        change (G).dist x x ≠ (G).dist x y
        rw [dist_self]
        exact Ne.symm (ne_of_gt (connected_multipartite.pos_dist_of_ne hxy))⟩
    by_cases hy : y ∈ S
    · exact ⟨y, hy, by
        change (G).dist y x ≠ (G).dist y y
        rw [dist_self]
        exact ne_of_gt (connected_multipartite.pos_dist_of_ne hxy.symm)⟩
    have hparts : x.1 ≠ y.1 := fun hp => hxy (h x y hp hx hy)
    obtain ⟨z, hzx⟩ := exists_ne x.2
    let s : Sigma A := ⟨x.1, z⟩
    have hsx : s ≠ x := by intro he; exact hzx (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
    have hs : s ∈ S := by
      by_contra hnot
      exact hsx (h s x rfl hnot hx)
    exact ⟨s, hs, by simp [vertexSystem, multipartite_dist_of_same_part (x := s) (y := x) rfl hsx,
      multipartite_dist_of_ne_part (x := s) (y := y) hparts]⟩

end NontrivialParts

section Finite

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [Nontrivial I] [∀ i, Nontrivial (A i)]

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

private theorem mixed_resolving_multipartite_of_card_pred_le
    (S : Finset (Sigma A)) (hc : Fintype.card (Sigma A) - 1 ≤ S.card) :
    MixedResolving G S := by
  by_cases hall : S = Finset.univ
  · rw [hall]
    exact full_mixed_resolving _ connected_multipartite
  · obtain ⟨w, hw⟩ := not_forall.mp (fun h => hall (Finset.eq_univ_iff_forall.mpr h))
    have huniq := (card_pred_le_iff_missing_unique S).mp hc
    have hsub : (Finset.univ : Finset (Sigma A)).erase w ⊆ S := by
      intro s hs
      by_contra hnot
      exact (Finset.mem_erase.mp hs).1 (huniq s w hnot hw)
    exact ResolverSystem.resolving_mono _ hsub
      ((coSingleton_mixed_resolving_iff _ connected_multipartite w).mpr
        (multipartite_no_maximalNeighbor w))

omit [∀ i, Fintype (A i)] in
private theorem not_edgeResolving_multipartite_of_two_missing
    (hI : 3 ≤ Fintype.card I) (S : Finset (Sigma A)) {u v : Sigma A}
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) : ¬ (edgeSystem G).Resolving S := by
  have hpair : ({u.1, v.1} : Finset I).card < (Finset.univ : Finset I).card := by
    have hle : ({u.1, v.1} : Finset I).card ≤ 2 := Finset.card_le_two
    simp only [Finset.card_univ]
    omega
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair
  have hju : j ≠ u.1 := fun h => hj (by simp [h])
  have hjv : j ≠ v.1 := fun h => hj (by simp [h])
  let w : Sigma A := ⟨j, Classical.choice inferInstance⟩
  let e := edgeOfAdj G (u := w) (v := u) hju
  let f := edgeOfAdj G (u := w) (v := v) hjv
  have hef : e ≠ f := by
    intro h
    have he := Sym2.eq_iff.mp (congrArg Subtype.val h)
    rcases he with ⟨_, he⟩ | ⟨hwu, _⟩
    · exact huv he
    · exact hjv (congrArg Sigma.fst hwu)
  intro hres
  obtain ⟨s, hs, hdist⟩ := hres e f hef
  have hsu : s ≠ u := fun h => hu (h ▸ hs)
  have hsv : s ≠ v := fun h => hv (h ▸ hs)
  exact hdist (by simp [edgeSystem, multipartite_edgeDist, e, f, edgeOfAdj, hsu, hsv])

/-- With at least three parts, an edge resolving set omits at most one vertex in total. -/
theorem edge_resolving_multipartite_iff (hI : 3 ≤ Fintype.card I) (S : Finset (Sigma A)) :
    (edgeSystem G).Resolving S ↔ Fintype.card (Sigma A) - 1 ≤ S.card := by
  constructor
  · intro hres
    rw [card_pred_le_iff_missing_unique]
    intro u v hu hv
    by_contra huv
    exact not_edgeResolving_multipartite_of_two_missing hI S hu hv huv hres
  · intro hc e f hef
    exact mixed_resolving_multipartite_of_card_pred_le S hc (.edge e) (.edge f)
      (fun h => hef (ResolverSystem.MixedObj.edge.inj h))

/-- The mixed resolving sets have the same global threshold. -/
theorem mixed_resolving_multipartite_iff (hI : 3 ≤ Fintype.card I) (S : Finset (Sigma A)) :
    MixedResolving G S ↔ Fintype.card (Sigma A) - 1 ≤ S.card := by
  constructor
  · intro hres
    apply (edge_resolving_multipartite_iff hI S).mp
    intro e f hef
    exact hres (.edge e) (.edge f) (fun h => hef (ResolverSystem.MixedObj.edge.inj h))
  · exact mixed_resolving_multipartite_of_card_pred_le S

/-- The edge expectation is `N (H_N - 1)`. -/
theorem pdimClosedForm_multipartite_edge (hI : 3 ≤ Fintype.card I) :
    pdimClosedForm (Sigma A) (edgeSystem G).Resolving =
      (Fintype.card (Sigma A) : Rat) * (harmonic (Fintype.card (Sigma A)) - 1) := by
  rw [pdimClosedForm_congr (fun S => (edge_resolving_multipartite_iff hI S).trans
    (vertex_resolving_completeGraph_iff S).symm)]
  exact pdimClosedForm_completeGraph_vertex Fintype.card_pos

/-- The mixed expectation is the same `N (H_N - 1)`. -/
theorem mixedPDimClosedForm_multipartite (hI : 3 ≤ Fintype.card I) :
    mixedPDimClosedForm G = (Fintype.card (Sigma A) : Rat) * (harmonic (Fintype.card (Sigma A)) - 1) := by
  unfold mixedPDimClosedForm
  rw [pdimClosedForm_congr (fun S => (mixed_resolving_multipartite_iff hI S).trans
    (vertex_resolving_completeGraph_iff S).symm)]
  exact pdimClosedForm_completeGraph_vertex Fintype.card_pos

/-- The landmarks lying in one particular part. -/
noncomputable def multipartiteFiber (S : Finset (Sigma A)) (i : I) : Finset (A i) :=
  Finset.univ.filter (fun v => (⟨i, v⟩ : Sigma A) ∈ S)

omit [Fintype I] [Nontrivial I] [∀ i, Nontrivial (A i)] in
@[simp] theorem mem_multipartiteFiber (S : Finset (Sigma A)) (i : I) (v : A i) :
    v ∈ multipartiteFiber S i ↔ (⟨i, v⟩ : Sigma A) ∈ S := by
  simp [multipartiteFiber]

omit [Fintype I] [Nontrivial I] [∀ i, Nontrivial (A i)] in
/-- Cardinality form of the all-but-one-per-part criterion. -/
theorem multipartitePartCondition_iff_card (S : Finset (Sigma A)) :
    MultipartitePartCondition S ↔
      ∀ i, Fintype.card (A i) - 1 ≤ (multipartiteFiber S i).card := by
  constructor
  · intro h i
    rw [card_pred_le_iff_missing_unique]
    intro u v hu hv
    have he := h ⟨i, u⟩ ⟨i, v⟩ rfl (by simpa using hu) (by simpa using hv)
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  · intro h ⟨i, u⟩ ⟨j, v⟩ hp hu hv
    dsimp at hp
    subst j
    have he := (card_pred_le_iff_missing_unique (multipartiteFiber S i)).mp (h i) u v
      (by simpa using hu) (by simpa using hv)
    exact congrArg (Sigma.mk i) he

omit [Fintype I] in
/-- The graph-facing cardinal resolving criterion from Theorem 4.8. -/
theorem vertex_resolving_multipartite_iff_card (S : Finset (Sigma A)) :
    (vertexSystem G).Resolving S ↔
      ∀ i, Fintype.card (A i) - 1 ≤ (multipartiteFiber S i).card :=
  (vertex_resolving_multipartite_iff S).trans (multipartitePartCondition_iff_card S)

private noncomputable def multipartiteSubset (T : ∀ i, Finset (A i)) : Finset (Sigma A) :=
  Finset.univ.sigma T

omit [Nontrivial I] [∀ i, Nontrivial (A i)] in
@[simp] private theorem multipartiteFiber_subset (T : ∀ i, Finset (A i)) (i : I) :
    multipartiteFiber (multipartiteSubset T) i = T i := by
  ext v
  simp [multipartiteSubset]

omit [Nontrivial I] [∀ i, Nontrivial (A i)] in
@[simp] private theorem multipartiteSubset_fiber (S : Finset (Sigma A)) :
    multipartiteSubset (multipartiteFiber S) = S := by
  ext v
  cases v with
  | mk i v => simp [multipartiteSubset]

open Polynomial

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

/-- The standard resolving polynomial is the product of the part factors. -/
theorem resolvingPolynomial_multipartite_vertex :
    resolvingPolynomial (Sigma A) (vertexSystem G).Resolving =
      ∏ i, (C (Fintype.card (A i) : Int) * X ^ (Fintype.card (A i) - 1) +
        (X : Polynomial Int) ^ Fintype.card (A i)) := by
  calc
    _ = ∏ i, resolvingPolynomial (A i) (fun S => Fintype.card (A i) - 1 ≤ S.card) := by
      unfold resolvingPolynomial
      rw [Finset.prod_univ_sum]
      symm
      refine Finset.sum_bij'
        (fun T _ => multipartiteSubset T) (fun S _ => multipartiteFiber S) ?_ ?_ ?_ ?_ ?_
      · intro T hT
        apply Finset.mem_filter.mpr
        refine ⟨by simp, (vertex_resolving_multipartite_iff_card _).mpr ?_⟩
        intro i
        have hi := Fintype.mem_piFinset.mp hT i
        simpa using (Finset.mem_filter.mp hi).2
      · intro S hS
        apply Fintype.mem_piFinset.mpr
        intro i
        apply Finset.mem_filter.mpr
        refine ⟨by simp, ?_⟩
        exact (vertex_resolving_multipartite_iff_card S).mp (Finset.mem_filter.mp hS).2 i
      · intro T hT
        funext i
        simp
      · intro S hS
        simp
      · intro T hT
        simp only [multipartiteSubset, Finset.card_sigma, Finset.prod_pow_eq_pow_sum]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      exact resolvingPolynomial_card_pred Fintype.card_pos

/-- The standard resolving profile is given by coefficients of that product. -/
theorem resolvingCount_multipartite_vertex (k : Nat) :
    (resolvingCount (Sigma A) (vertexSystem G).Resolving k : Int) =
      (∏ i, (C (Fintype.card (A i) : Int) * X ^ (Fintype.card (A i) - 1) +
        (X : Polynomial Int) ^ Fintype.card (A i))).coeff k := by
  rw [← coeff_resolvingPolynomial, resolvingPolynomial_multipartite_vertex]

/-- The standard expectation, evaluated by the finite coefficient functional. -/
theorem pdimClosedForm_multipartite_vertex :
    pdimClosedForm (Sigma A) (vertexSystem G).Resolving =
      (Fintype.card (Sigma A) : Rat) * harmonic (Fintype.card (Sigma A)) -
      couponPolynomialFunctional (Fintype.card (Sigma A))
        (∏ i, (C (Fintype.card (A i) : Int) * X ^ (Fintype.card (A i) - 1) +
          (X : Polynomial Int) ^ Fintype.card (A i))) := by
  rw [pdimClosedForm_eq_harmonic_sub_functional, resolvingPolynomial_multipartite_vertex]

/-- The `j`th elementary symmetric polynomial in the part sizes. -/
noncomputable def multipartiteElementary (j : Nat) : Int :=
  ∑ T ∈ (Finset.univ : Finset I).powersetCard j, ∏ i ∈ T, (Fintype.card (A i) : Int)

omit [DecidableEq I] [∀ i, DecidableEq (A i)] [Nontrivial I] [∀ i, Nontrivial (A i)] in
@[simp] theorem multipartiteElementary_zero : multipartiteElementary (A := A) 0 = 1 := by
  simp [multipartiteElementary]

omit [DecidableEq I] [∀ i, DecidableEq (A i)] [Nontrivial I] in
private theorem multipartite_card_parts_le : Fintype.card I ≤ Fintype.card (Sigma A) := by
  have hsum : (∑ i : I, 1) ≤ ∑ i : I, Fintype.card (A i) :=
    Finset.sum_le_sum (fun i _ => Fintype.card_pos)
  simpa [Fintype.card_sigma] using hsum

/-- Factored form `X^(N-r) ∏ (a_i+X)` of the standard resolving polynomial. -/
theorem resolvingPolynomial_multipartite_factored :
    resolvingPolynomial (Sigma A) (vertexSystem G).Resolving =
      X ^ (Fintype.card (Sigma A) - Fintype.card I) *
        ∏ i, (X + C (Fintype.card (A i) : Int)) := by
  rw [resolvingPolynomial_multipartite_vertex]
  calc
    _ = ∏ i, (X : Polynomial Int) ^ (Fintype.card (A i) - 1) *
        (X + C (Fintype.card (A i) : Int)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [mul_add, ← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
      ring
    _ = (∏ i, (X : Polynomial Int) ^ (Fintype.card (A i) - 1)) *
        ∏ i, (X + C (Fintype.card (A i) : Int)) := Finset.prod_mul_distrib
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 2
      rw [Finset.sum_tsub_distrib _ (fun i _ => Fintype.card_pos)]
      simp [Fintype.card_sigma]

/-- Elementary-symmetric expansion, with the coefficient of `X^(N-j)` equal to `e_j`. -/
theorem resolvingPolynomial_multipartite_esymm :
    resolvingPolynomial (Sigma A) (vertexSystem G).Resolving =
      ∑ j ∈ Finset.range (Fintype.card I + 1),
        C (multipartiteElementary (A := A) j) * X ^ (Fintype.card (Sigma A) - j) := by
  have hv : (∏ i, (X + C (Fintype.card (A i) : Int))) =
      ∑ j ∈ Finset.range (Fintype.card I + 1),
        C (multipartiteElementary (A := A) j) * (X : Polynomial Int) ^ (Fintype.card I - j) := by
    have hV := Multiset.prod_X_add_C_eq_sum_esymm
      ((Finset.univ : Finset I).val.map (fun i => (Fintype.card (A i) : Int)))
    simpa only [Multiset.map_map, Function.comp_def, Multiset.card_map, Finset.card_val,
      Finset.card_univ, Finset.prod_map_val,
      Finset.esymm_map_val, multipartiteElementary] using hV
  rw [resolvingPolynomial_multipartite_factored, hv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ Fintype.card I := by have := Finset.mem_range.mp hj; omega
  have hle := multipartite_card_parts_le (A := A)
  have hexp : Fintype.card (Sigma A) - Fintype.card I + (Fintype.card I - j) =
      Fintype.card (Sigma A) - j := by omega
  rw [mul_left_comm, ← pow_add, hexp]

private theorem couponPolynomialFunctional_sum {J : Type*} [DecidableEq J]
    (n : Nat) (s : Finset J) (P : J → Polynomial Int) :
    couponPolynomialFunctional n (∑ j ∈ s, P j) = ∑ j ∈ s, couponPolynomialFunctional n (P j) := by
  induction s using Finset.induction_on with
  | empty => simp [couponPolynomialFunctional, couponSum]
  | @insert j s hj ih => simp only [Finset.sum_insert hj, couponPolynomialFunctional_add, ih]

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

/-- The full standard multipartite expectation from Theorem 4.8.
The sum uses `j=0,...,r-1`, so its numerator is `e_(j+1)`. -/
theorem pdimClosedForm_multipartite_vertex_esymm :
    pdimClosedForm (Sigma A) (vertexSystem G).Resolving =
      (Fintype.card (Sigma A) : Rat) * harmonic (Fintype.card (Sigma A)) -
        ∑ j ∈ Finset.range (Fintype.card I),
          (multipartiteElementary (A := A) (j + 1) : Rat) /
            (Nat.choose (Fintype.card (Sigma A) - 1) j : Rat) := by
  rw [pdimClosedForm_eq_harmonic_sub_functional, resolvingPolynomial_multipartite_esymm,
    couponPolynomialFunctional_sum]
  congr 1
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, multipartiteElementary_zero, C_1, one_mul,
    couponPolynomialFunctional_X_pow_self, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt : j < Fintype.card I := Finset.mem_range.mp hj
  have hle := multipartite_card_parts_le (A := A)
  have hn : 0 < Fintype.card (Sigma A) := Fintype.card_pos
  rw [couponPolynomialFunctional_monomial _ _ _ hn (by omega)]
  have hchoose : Nat.choose (Fintype.card (Sigma A) - 1) (Fintype.card (Sigma A) - (j + 1)) =
      Nat.choose (Fintype.card (Sigma A) - 1) j := by
    rw [← Nat.choose_symm (by omega : Fintype.card (Sigma A) - (j + 1) ≤
      Fintype.card (Sigma A) - 1)]
    congr 1
    omega
  rw [hchoose]

variable [MeasurableSpace (Sigma A)] [MeasurableSingletonClass (Sigma A)]
open MeasureTheory

/-- The standard elementary-symmetric formula as an actual hitting-time expectation. -/
theorem expected_multipartite_vertex :
    (∫ ω, (unboundedHittingTime (vertexSystem G).Resolving ∅ ω).toReal ∂iidDrawMeasure (Sigma A)) =
      ((Fintype.card (Sigma A) : Rat) * harmonic (Fintype.card (Sigma A)) -
        ∑ j ∈ Finset.range (Fintype.card I),
          (multipartiteElementary (A := A) (j + 1) : Rat) /
            (Nat.choose (Fintype.card (Sigma A) - 1) j : Rat) : Rat) := by
  rw [integral_hittingTime_eq_pdimClosedForm (vertexSystem G).Resolving
    (ResolverSystem.resolving_upwardClosed _) (full_vertex_resolving _ connected_multipartite),
    pdimClosedForm_multipartite_vertex_esymm]

/-- The edge formula as an actual infinite-i.i.d. hitting-time expectation. -/
theorem expected_multipartite_edge (hI : 3 ≤ Fintype.card I) :
    (∫ ω, (unboundedHittingTime (edgeSystem G).Resolving ∅ ω).toReal ∂iidDrawMeasure (Sigma A)) =
      ((Fintype.card (Sigma A) : Rat) * (harmonic (Fintype.card (Sigma A)) - 1) : Rat) := by
  rw [integral_hittingTime_eq_pdimClosedForm _ (ResolverSystem.resolving_upwardClosed _)
    (full_edge_resolving _ connected_multipartite), pdimClosedForm_multipartite_edge hI]

/-- The mixed formula as an actual infinite-i.i.d. hitting-time expectation. -/
theorem expected_multipartite_mixed (hI : 3 ≤ Fintype.card I) :
    (∫ ω, (unboundedHittingTime (MixedResolving G) ∅ ω).toReal ∂iidDrawMeasure (Sigma A)) =
      ((Fintype.card (Sigma A) : Rat) * (harmonic (Fintype.card (Sigma A)) - 1) : Rat) := by
  rw [integral_hittingTime_eq_pdimClosedForm (MixedResolving G)
    (ResolverSystem.resolving_upwardClosed _) (full_mixed_resolving _ connected_multipartite)]
  exact congrArg (fun q : Rat => (q : Real)) (mixedPDimClosedForm_multipartite hI)

end Finite
end ProbMetricDimProof.Graph
