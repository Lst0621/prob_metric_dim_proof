import ProbMetricDimProof.Graph.Resolving
import ProbMetricDimProof.PDim.PolynomialFormula
import ProbMetricDimProof.PDim.RequiredCoupons
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.NormNum

/-!
# Resolving sets of paths

The graph is Mathlib's `pathGraph n` on `Fin n`, in its natural path order.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph
open scoped BigOperators

private theorem path_walk_distance_le {n : Nat} {u v : Fin n}
    (p : (pathGraph n).Walk u v) : Nat.dist u.val v.val ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hadj : Nat.dist a.val b.val = 1 := by
      rcases pathGraph_adj.mp hab with hab | hab <;> simp only [Nat.dist] <;> omega
    have htri := Nat.dist.triangle_inequality a.val b.val c.val
    simp only [Walk.length_cons]
    omega

/-- Path distance is the absolute difference of the vertex positions. -/
theorem path_dist {n : Nat} (u v : Fin n) :
    (pathGraph n).dist u v = Nat.dist u.val v.val := by
  haveI : NeZero n := ⟨by have := u.isLt; omega⟩
  have hc : (pathGraph n).Connected := ⟨pathGraph_preconnected n⟩
  have hupper (a b : Fin n) (hab : a.val ≤ b.val) :
      (pathGraph n).dist a b ≤ b.val - a.val := by
    induction h : b.val - a.val using Nat.strong_induction_on generalizing a b with
    | ind d ih =>
      by_cases heq : a = b
      · simp [heq]
      · have hlt : a.val < b.val := by
          have hne : a.val ≠ b.val := fun he => heq (Fin.ext he)
          omega
        let c : Fin n := ⟨a.val + 1, by have := b.isLt; omega⟩
        have hac : (pathGraph n).Adj a c := pathGraph_adj.mpr (Or.inl rfl)
        have hcb : c.val ≤ b.val := by dsimp [c]; omega
        have hrec := ih (b.val - c.val) (by dsimp [c]; omega) c b hcb rfl
        have htri := hc.dist_triangle (u := a) (v := c) (w := b)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hac] at htri
        dsimp [c] at hrec htri
        omega
  apply le_antisymm
  · rcases le_total u.val v.val with huv | hvu
    · rw [Nat.dist_eq_sub_of_le huv]
      exact hupper u v huv
    · rw [SimpleGraph.dist_comm, Nat.dist_eq_sub_of_le_right hvu]
      exact hupper v u hvu
  · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
    exact hp ▸ path_walk_distance_le p

/-- The two path endpoints, for a path with at least two vertices. -/
def pathEndpoints (n : Nat) (hn : 2 ≤ n) : Finset (Fin n) :=
  {⟨0, by omega⟩, ⟨n - 1, by omega⟩}

theorem mem_pathEndpoints {n : Nat} (hn : 2 ≤ n) (i : Fin n) :
    i ∈ pathEndpoints n hn ↔ i.val = 0 ∨ i.val = n - 1 := by
  simp only [pathEndpoints, Finset.mem_insert, Finset.mem_singleton]
  simp only [Fin.ext_iff]

theorem card_pathEndpoints {n : Nat} (hn : 2 ≤ n) :
    (pathEndpoints n hn).card = 2 := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro he
    have := congrArg Fin.val he
    change (0 : Nat) = n - 1 at this
    omega
  simp [pathEndpoints, hne]

/-- Two distinct positions can have equal distances to a pair only at its midpoint. -/
private theorem path_equal_distance_midpoint {n : Nat} {s a b : Fin n}
    (hab : a ≠ b) (h : (pathGraph n).dist s a = (pathGraph n).dist s b) :
    2 * s.val = a.val + b.val := by
  rw [path_dist, path_dist] at h
  have hne : a.val ≠ b.val := fun he => hab (Fin.ext he)
  simp only [Nat.dist] at h
  omega

/-- Every pair of distinct landmarks resolves a path. -/
theorem path_pair_resolving {n : Nat} (i j : Fin n) (hij : i ≠ j) :
    (vertexSystem (pathGraph n)).Resolving {i, j} := by
  intro a b hab
  by_cases hi : (pathGraph n).dist i a ≠ (pathGraph n).dist i b
  · exact ⟨i, by simp, hi⟩
  · have hi' := path_equal_distance_midpoint hab (not_ne_iff.mp hi)
    have hj : (pathGraph n).dist j a ≠ (pathGraph n).dist j b := by
      intro he
      have hj' := path_equal_distance_midpoint hab he
      apply hij
      apply Fin.ext
      omega
    exact ⟨j, by simp, hj⟩

/-- A singleton resolves exactly when its landmark is an endpoint. -/
theorem path_singleton_resolving_iff {n : Nat} (hn : 2 ≤ n) (i : Fin n) :
    (vertexSystem (pathGraph n)).Resolving {i} ↔ i ∈ pathEndpoints n hn := by
  constructor
  · intro hres
    by_contra hi
    have hint : 0 < i.val ∧ i.val + 1 < n := by
      have := i.isLt
      rw [mem_pathEndpoints] at hi
      omega
    let a : Fin n := ⟨i.val - 1, by omega⟩
    let b : Fin n := ⟨i.val + 1, hint.2⟩
    have hab : a ≠ b := by intro he; have := congrArg Fin.val he; dsimp [a, b] at this; omega
    obtain ⟨s, hs, hdist⟩ := hres a b hab
    have hsi : s = i := Finset.mem_singleton.mp hs
    subst s
    apply hdist
    change (pathGraph n).dist i a = (pathGraph n).dist i b
    simp only [path_dist, Nat.dist, a, b]
    omega
  · intro hi a b hab
    refine ⟨i, by simp, ?_⟩
    intro he
    change (pathGraph n).dist i a = (pathGraph n).dist i b at he
    rw [path_dist, path_dist] at he
    rcases (mem_pathEndpoints hn i).mp hi with hi | hi
    · simp only [hi, Nat.dist_zero_left] at he
      exact hab (Fin.ext he)
    · have ha := a.isLt
      have hb := b.isLt
      simp only [Nat.dist, hi] at he
      apply hab
      apply Fin.ext
      omega

/-- Complete standard resolving-family classification of paths. -/
theorem path_resolving_iff {n : Nat} (hn : 2 ≤ n) (S : Finset (Fin n)) :
    (vertexSystem (pathGraph n)).Resolving S ↔
      2 ≤ S.card ∨ ∃ i ∈ pathEndpoints n hn, i ∈ S := by
  constructor
  · intro hres
    by_cases hcard : 2 ≤ S.card
    · exact Or.inl hcard
    · right
      have hnonempty : S.Nonempty := by
        let a : Fin n := ⟨0, by omega⟩
        let b : Fin n := ⟨1, by omega⟩
        have hab : a ≠ b := by intro he; have := congrArg Fin.val he; simp [a,b] at this
        obtain ⟨s, hs, _⟩ := hres a b hab
        exact ⟨s, hs⟩
      have hc : S.card = 1 := by have := hnonempty.card_pos; omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨i, (path_singleton_resolving_iff hn i).mp hres, by simp⟩
  · rintro (hcard | ⟨i, hi, hiS⟩)
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      exact ResolverSystem.resolving_mono _ (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hi
        · exact Finset.mem_singleton.mp hx ▸ hj)
        (path_pair_resolving i j hij)
    · exact ResolverSystem.resolving_mono _ (by simpa using hiS)
        ((path_singleton_resolving_iff hn i).mpr hi)

private theorem exists_ordered_path_edge {n : Nat} (e : (pathGraph n).edgeSet) :
    ∃ a b : Fin n, ∃ hab : (pathGraph n).Adj a b,
      a.val + 1 = b.val ∧ e = edgeOfAdj (pathGraph n) hab := by
  obtain ⟨a, b, hab, rfl⟩ := exists_edge_endpoints (pathGraph n) e
  rcases pathGraph_adj.mp hab with hab' | hab'
  · exact ⟨a, b, hab, hab', rfl⟩
  · exact ⟨b, a, hab.symm, hab', Subtype.ext Sym2.eq_swap⟩

private theorem path_endpoint_mixed_codes_injective {n : Nat} (hn : 2 ≤ n)
    {x y : MixedObject (pathGraph n)}
    (h0 : (mixedSystem (pathGraph n)).dist ⟨0, by omega⟩ x =
      (mixedSystem (pathGraph n)).dist ⟨0, by omega⟩ y)
    (hlast : (mixedSystem (pathGraph n)).dist ⟨n - 1, by omega⟩ x =
      (mixedSystem (pathGraph n)).dist ⟨n - 1, by omega⟩ y) : x = y := by
  cases x with
  | vertex a =>
    cases y with
    | vertex b =>
      simp only [mixed_dist_vertex, path_dist, Nat.dist_zero_left] at h0
      exact congrArg ResolverSystem.MixedObj.vertex (Fin.ext h0)
    | edge e =>
      obtain ⟨b, c, hbc, hbc', rfl⟩ := exists_ordered_path_edge e
      simp only [mixed_dist_vertex, mixed_dist_edge, edgeDist_edgeOfAdj, path_dist,
        Nat.dist] at h0 hlast
      have ha := a.isLt
      have hb := b.isLt
      have hc := c.isLt
      exfalso
      omega
  | edge e =>
    obtain ⟨a, b, hab, hab', rfl⟩ := exists_ordered_path_edge e
    cases y with
    | vertex c =>
      simp only [mixed_dist_vertex, mixed_dist_edge, edgeDist_edgeOfAdj, path_dist,
        Nat.dist] at h0 hlast
      have ha := a.isLt
      have hb := b.isLt
      have hc := c.isLt
      exfalso
      omega
    | edge f =>
      obtain ⟨c, d, hcd, hcd', rfl⟩ := exists_ordered_path_edge f
      simp only [mixed_dist_edge, edgeDist_edgeOfAdj, path_dist, Nat.dist] at h0
      have hac : a = c := Fin.ext (by omega)
      have hbd : b = d := Fin.ext (by omega)
      apply congrArg ResolverSystem.MixedObj.edge
      apply Subtype.ext
      simp [edgeOfAdj, hac, hbd]

/-- Mixed resolving sets of a path are exactly the sets containing both endpoints. -/
theorem path_mixedResolving_iff {n : Nat} (hn : 2 ≤ n) (S : Finset (Fin n)) :
    MixedResolving (pathGraph n) S ↔ pathEndpoints n hn ⊆ S := by
  constructor
  · intro hres
    have hzero : (⟨0, by omega⟩ : Fin n) ∈ S := by
      by_contra hmiss
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      have hab : (pathGraph n).Adj a b := pathGraph_adj.mpr (Or.inl rfl)
      obtain ⟨s, hs, hdist⟩ := hres (.vertex b) (.edge (edgeOfAdj _ hab)) (by
        intro he; cases he)
      have hs0 : s.val ≠ 0 := by
        intro he
        have heq : s = (⟨0, by omega⟩ : Fin n) := Fin.ext he
        exact hmiss (heq ▸ hs)
      apply hdist
      simp only [mixed_dist_vertex, mixed_dist_edge, edgeDist_edgeOfAdj, path_dist,
        Nat.dist, a, b]
      omega
    have hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ S := by
      by_contra hmiss
      let a : Fin n := ⟨n - 2, by omega⟩
      let b : Fin n := ⟨n - 1, by omega⟩
      have hab : (pathGraph n).Adj a b := pathGraph_adj.mpr (Or.inl (by dsimp [a,b]; omega))
      obtain ⟨s, hs, hdist⟩ := hres (.vertex a) (.edge (edgeOfAdj _ hab)) (by
        intro he; cases he)
      have hs0 : s.val ≠ n - 1 := by
        intro he
        have heq : s = (⟨n - 1, by omega⟩ : Fin n) := Fin.ext he
        exact hmiss (heq ▸ hs)
      have hslt := s.isLt
      apply hdist
      simp only [mixed_dist_vertex, mixed_dist_edge, edgeDist_edgeOfAdj, path_dist,
        Nat.dist, a, b]
      omega
    intro i hi
    rcases (mem_pathEndpoints hn i).mp hi with hi | hi
    · have heq : i = (⟨0, by omega⟩ : Fin n) := Fin.ext hi
      exact heq.symm ▸ hzero
    · have heq : i = (⟨n - 1, by omega⟩ : Fin n) := Fin.ext hi
      exact heq.symm ▸ hlast
  · intro hcontains x y hxy
    by_contra hsep
    have heq (s : Fin n) (hs : s ∈ S) :
        (mixedSystem (pathGraph n)).dist s x = (mixedSystem (pathGraph n)).dist s y := by
      by_contra he
      exact hsep ⟨s, hs, he⟩
    apply hxy
    apply path_endpoint_mixed_codes_injective hn
    · exact heq _ (hcontains (by simp [pathEndpoints]))
    · exact heq _ (hcontains (by simp [pathEndpoints]))

attribute [local instance] Classical.propDecidable in
theorem path_mixedResolvingPolynomial {n : Nat} (hn : 2 ≤ n) :
    mixedResolvingPolynomial (pathGraph n) =
      (Polynomial.X : Polynomial Int)^2 * (1 + Polynomial.X)^(n - 2) := by
  unfold mixedResolvingPolynomial
  rw [resolvingPolynomial_congr (path_mixedResolving_iff hn),
    resolvingPolynomial_contains_required, card_pathEndpoints]
  simp

attribute [local instance] Classical.propDecidable in
/-- Proposition 4.3: the mixed path expectation is `3n/2`. -/
theorem path_mixedPDimClosedForm {n : Nat} (hn : 2 ≤ n) :
    mixedPDimClosedForm (pathGraph n) = 3 * (n : Rat) / 2 := by
  unfold mixedPDimClosedForm
  rw [pdimClosedForm_congr (path_mixedResolving_iff hn),
    pdimClosedForm_contains_required, card_pathEndpoints]
  simp only [Fintype.card_fin]
  norm_num [harmonic, Finset.sum_range_succ]
  ring

attribute [local instance] Classical.propDecidable in
private theorem path_nonResolving_family {n : Nat} (hn : 2 ≤ n) :
    ((Finset.univ : Finset (Fin n)).powerset.filter
      (fun S => ¬ (vertexSystem (pathGraph n)).Resolving S)) =
      insert ∅ (((Finset.univ : Finset (Fin n)) \ pathEndpoints n hn).image
        (fun i => ({i} : Finset (Fin n)))) := by
  classical
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
    path_resolving_iff hn, not_or, not_le, not_exists, not_and,
    Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hcard, hends⟩
    by_cases hzero : S.card = 0
    · exact Or.inl (Finset.card_eq_zero.mp hzero)
    · have hc : S.card = 1 := by omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
      right
      exact ⟨i, (fun hi => hends i hi (by simp)), rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · simp
    · constructor
      · simp
      · intro j hj hji
        exact hi (Finset.mem_singleton.mp hji ▸ hj)

attribute [local instance] Classical.propDecidable in
/-- Proposition 4.2: the standard non-resolving polynomial of a path. -/
theorem path_nonResolvingPolynomial {n : Nat} (hn : 2 ≤ n) :
    nonResolvingPolynomial (Fin n) (vertexSystem (pathGraph n)).Resolving =
      1 + Polynomial.C ((n - 2 : Nat) : Int) * Polynomial.X := by
  unfold nonResolvingPolynomial resolvingPolynomial
  rw [path_nonResolving_family hn, Finset.sum_insert]
  · have hinj : ∀ i ∈ ((Finset.univ : Finset (Fin n)) \ pathEndpoints n hn),
        ∀ j ∈ ((Finset.univ : Finset (Fin n)) \ pathEndpoints n hn),
          ({i} : Finset (Fin n)) = {j} → i = j := by
      intro i _ j _ he
      exact Finset.singleton_injective he
    rw [Finset.sum_image hinj]
    simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one,
      Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset (Finset.subset_univ (pathEndpoints n hn)),
      Finset.card_univ, Fintype.card_fin, card_pathEndpoints]
    simp
  · simp

attribute [local instance] Classical.propDecidable in
theorem path_nonResolvingCount {n : Nat} (hn : 2 ≤ n) (k : Nat) :
    nonResolvingCount (Fin n) (vertexSystem (pathGraph n)).Resolving k =
      if k = 0 then 1 else if k = 1 then n - 2 else 0 := by
  have h := congrArg (fun P : Polynomial Int => P.coeff k) (path_nonResolvingPolynomial hn)
  rw [coeff_nonResolvingPolynomial] at h
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X] at h
  have hcast : (nonResolvingCount (Fin n) (vertexSystem (pathGraph n)).Resolving k : Int) =
      ((if k = 0 then 1 else if k = 1 then n - 2 else 0 : Nat) : Int) := by
    by_cases hk0 : k = 0
    · subst k
      simpa using h
    · by_cases hk1 : k = 1
      · subst k
        simpa using h
      · simpa [hk0, hk1, Ne.symm hk0, Ne.symm hk1] using h
  exact_mod_cast hcast

attribute [local instance] Classical.propDecidable in
/-- The standard path expectation, including the two-vertex path. -/
theorem path_pdimClosedForm {n : Nat} (hn : 2 ≤ n) :
    pdimClosedForm (Fin n) (vertexSystem (pathGraph n)).Resolving =
      (2 * (n : Rat) - 3) / ((n : Rat) - 1) := by
  unfold pdimClosedForm
  simp only [Fintype.card_fin, path_nonResolvingCount hn]
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have h1 : 1 ∈ Finset.range n := Finset.mem_range.mpr hn
  have hterm (k : Nat) :
      couponWeight n k * ((if k = 0 then 1 else if k = 1 then n - 2 else 0 : Nat) : Rat) /
        (Nat.choose n k : Rat) =
      if k = 0 then (1 : Rat) else if k = 1 then (n - 2 : Nat) / ((n : Rat) - 1) else 0 := by
    by_cases hk0 : k = 0
    · subst k
      have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      simp [couponWeight, hn0]
    · by_cases hk1 : k = 1
      · subst k
        have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        simp only [hk0, if_false, if_true, couponWeight, Nat.choose_one_right]
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        simp only [Nat.cast_one]
        field_simp
      · simp [hk0, hk1]
  simp_rw [hterm]
  have hsplit (k : Nat) :
      (if k = 0 then (1 : Rat) else if k = 1 then (n - 2 : Nat) / ((n : Rat) - 1) else 0) =
      (if k = 0 then (1 : Rat) else 0) +
        (if k = 1 then (n - 2 : Nat) / ((n : Rat) - 1) else 0) := by
    split_ifs <;> simp_all
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq' (Finset.range n), if_pos h0, if_pos h1]
  rw [Nat.cast_sub hn]
  have hn1 : (n : Rat) - 1 ≠ 0 := by
    have hnR : (2 : Rat) ≤ n := by exact_mod_cast hn
    linarith
  field_simp
  ring

private theorem path_edge_lower_ne {n : Nat} {a b c d : Fin n}
    (hab : (pathGraph n).Adj a b) (hcd : (pathGraph n).Adj c d)
    (hab' : a.val + 1 = b.val) (hcd' : c.val + 1 = d.val)
    (hef : edgeOfAdj (pathGraph n) hab ≠ edgeOfAdj (pathGraph n) hcd) : a.val ≠ c.val := by
  intro he
  have hac : a = c := Fin.ext he
  have hbd : b = d := Fin.ext (by omega)
  apply hef
  apply Subtype.ext
  simp [edgeOfAdj, hac, hbd]

private theorem path_equal_edge_distance_midpoint {n : Nat} {s a b c d : Fin n}
    (hab : (pathGraph n).Adj a b) (hcd : (pathGraph n).Adj c d)
    (hab' : a.val + 1 = b.val) (hcd' : c.val + 1 = d.val)
    (hac : a.val ≠ c.val)
    (he : edgeDist (pathGraph n) s (edgeOfAdj _ hab) =
      edgeDist (pathGraph n) s (edgeOfAdj _ hcd)) :
    2 * s.val = a.val + c.val + 1 := by
  simp only [edgeDist_edgeOfAdj, path_dist, Nat.dist] at he
  omega

/-- Every pair of distinct landmarks also resolves the edges of a path. -/
theorem path_edge_pair_resolving {n : Nat} (i j : Fin n) (hij : i ≠ j) :
    (edgeSystem (pathGraph n)).Resolving {i, j} := by
  intro e f hef
  obtain ⟨a, b, hab, hab', rfl⟩ := exists_ordered_path_edge e
  obtain ⟨c, d, hcd, hcd', rfl⟩ := exists_ordered_path_edge f
  have hac := path_edge_lower_ne hab hcd hab' hcd' hef
  by_cases hi : edgeDist (pathGraph n) i (edgeOfAdj _ hab) ≠
      edgeDist (pathGraph n) i (edgeOfAdj _ hcd)
  · exact ⟨i, by simp, hi⟩
  · have hi' := path_equal_edge_distance_midpoint hab hcd hab' hcd' hac (not_ne_iff.mp hi)
    refine ⟨j, by simp, ?_⟩
    intro hj
    have hj' := path_equal_edge_distance_midpoint hab hcd hab' hcd' hac hj
    apply hij
    apply Fin.ext
    omega

/-- A single landmark resolves the path edges exactly at the endpoints. -/
theorem path_edge_singleton_resolving_iff {n : Nat} (hn : 3 ≤ n) (i : Fin n) :
    (edgeSystem (pathGraph n)).Resolving {i} ↔ i ∈ pathEndpoints n (by omega) := by
  constructor
  · intro hres
    by_contra hi
    have hint : 0 < i.val ∧ i.val + 1 < n := by
      have := i.isLt
      rw [mem_pathEndpoints] at hi
      omega
    let a : Fin n := ⟨i.val - 1, by omega⟩
    let b : Fin n := ⟨i.val + 1, hint.2⟩
    have hai : (pathGraph n).Adj a i := pathGraph_adj.mpr (Or.inl (by dsimp [a]; omega))
    have hib : (pathGraph n).Adj i b := pathGraph_adj.mpr (Or.inl rfl)
    have hef : edgeOfAdj (pathGraph n) hai ≠ edgeOfAdj (pathGraph n) hib := by
      intro he
      have he' := Sym2.eq_iff.mp (congrArg Subtype.val he)
      rcases he' with ⟨h, _⟩ | ⟨h, _⟩
      · have h' := congrArg Fin.val h
        dsimp [a] at h'
        omega
      · have h' := congrArg Fin.val h
        dsimp [a, b] at h'
        omega
    obtain ⟨s, hs, hdist⟩ := hres _ _ hef
    have hsi : s = i := Finset.mem_singleton.mp hs
    subst s
    apply hdist
    change edgeDist (pathGraph n) i _ = edgeDist (pathGraph n) i _
    simp only [edgeDist_edgeOfAdj, SimpleGraph.dist_self, Nat.zero_min, Nat.min_zero]
  · intro hi e f hef
    obtain ⟨a, b, hab, hab', rfl⟩ := exists_ordered_path_edge e
    obtain ⟨c, d, hcd, hcd', rfl⟩ := exists_ordered_path_edge f
    have hac := path_edge_lower_ne hab hcd hab' hcd' hef
    refine ⟨i, by simp, ?_⟩
    intro he
    have hmid := path_equal_edge_distance_midpoint hab hcd hab' hcd' hac he
    rcases (mem_pathEndpoints (by omega) i).mp hi with hi | hi
    · omega
    · have hb := b.isLt
      have hd := d.isLt
      omega

/-- Standard and edge resolving families agree for paths of order at least three. -/
theorem path_edgeResolving_iff_resolving {n : Nat} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    (edgeSystem (pathGraph n)).Resolving S ↔ (vertexSystem (pathGraph n)).Resolving S := by
  constructor
  · intro hres
    have hnonempty : S.Nonempty := by
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      let c : Fin n := ⟨2, by omega⟩
      have hab : (pathGraph n).Adj a b := pathGraph_adj.mpr (Or.inl rfl)
      have hbc : (pathGraph n).Adj b c := pathGraph_adj.mpr (Or.inl rfl)
      have hef : edgeOfAdj (pathGraph n) hab ≠ edgeOfAdj (pathGraph n) hbc := by
        intro he
        have he' := Sym2.eq_iff.mp (congrArg Subtype.val he)
        rcases he' with ⟨h, _⟩ | ⟨h, _⟩ <;> have h' := congrArg Fin.val h <;>
          simp [a, b, c] at h'
      obtain ⟨s, hs, _⟩ := hres _ _ hef
      exact ⟨s, hs⟩
    apply (path_resolving_iff (by omega) S).mpr
    by_cases hc : 2 ≤ S.card
    · exact Or.inl hc
    · have hc1 : S.card = 1 := by have := hnonempty.card_pos; omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
      exact Or.inr ⟨i, (path_edge_singleton_resolving_iff hn i).mp hres, by simp⟩
  · intro hres
    rcases (path_resolving_iff (by omega) S).mp hres with hc | ⟨i, hi, hiS⟩
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      exact ResolverSystem.resolving_mono _ (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hi
        · exact Finset.mem_singleton.mp hx ▸ hj)
        (path_edge_pair_resolving i j hij)
    · exact ResolverSystem.resolving_mono _ (by simpa using hiS)
        ((path_edge_singleton_resolving_iff hn i).mpr hi)

attribute [local instance] Classical.propDecidable in
theorem path_edge_nonResolvingPolynomial {n : Nat} (hn : 3 ≤ n) :
    nonResolvingPolynomial (Fin n) (edgeSystem (pathGraph n)).Resolving =
      1 + Polynomial.C ((n - 2 : Nat) : Int) * Polynomial.X := by
  unfold nonResolvingPolynomial
  rw [resolvingPolynomial_congr (fun S => not_congr (path_edgeResolving_iff_resolving hn S))]
  exact path_nonResolvingPolynomial (by omega)

attribute [local instance] Classical.propDecidable in
theorem path_edge_pdimClosedForm {n : Nat} (hn : 3 ≤ n) :
    pdimClosedForm (Fin n) (edgeSystem (pathGraph n)).Resolving =
      (2 * (n : Rat) - 3) / ((n : Rat) - 1) := by
  rw [pdimClosedForm_congr (path_edgeResolving_iff_resolving hn)]
  exact path_pdimClosedForm (by omega)

end ProbMetricDimProof.Graph
