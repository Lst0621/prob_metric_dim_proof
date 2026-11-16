import ProbMetricDimProof.Cycle.ShapeCounts
import ProbMetricDimProof.Cycle.GraphBridge
import ProbMetricDimProof.PDim.PolynomialFormula

/-!
# Standard and edge resolving sets of cycles

Proposition 4.5 for Mathlib's `cycleGraph n`, `n ≥ 3`: the only non-resolving
sets are the empty set, singletons and (in even order) antipodal pairs, for both
`Graph.vertexSystem` and `Graph.edgeSystem`, so the two families coincide.
Counting antipodal pairs gives the two sparse non-resolving polynomials and the
closed formulas.  The pair and singleton lemmas are proved in the coordinate
model of `GraphBridge`.
-/

namespace ProbMetricDimProof.Cycle

open SimpleGraph (cycleGraph)

open scoped BigOperators

theorem shiftPoint_cwDist {n : Nat} (hn : 0 < n) (a b : Fin n) :
    shiftPoint n hn a (cwDist a b) = b := by
  apply Fin.ext
  exact add_cwDist_mod hn a b

private theorem cwDist_coordinates {n : Nat} (hn : 0 < n) (a s t : Fin n) :
    cwDist s t =
      if cwDist a s ≤ cwDist a t then cwDist a t - cwDist a s
      else n - (cwDist a s - cwDist a t) := by
  have hs : cwDist a s < n := Nat.mod_lt _ hn
  have ht : cwDist a t < n := Nat.mod_lt _ hn
  conv_lhs => rw [← shiftPoint_cwDist hn a s, ← shiftPoint_cwDist hn a t]
  by_cases hle : cwDist a s ≤ cwDist a t
  · rw [if_pos hle]
    exact cwDist_shift_of_le hn hle ht
  · rw [if_neg hle]
    exact cwDist_shift_rev_of_lt hn (by omega) hs

private theorem dist_coordinates {n : Nat} (hn : 0 < n) (a s t : Fin n) :
    dist s t =
      min (if cwDist a s ≤ cwDist a t then cwDist a t - cwDist a s
        else cwDist a s - cwDist a t)
        (n - (if cwDist a s ≤ cwDist a t then cwDist a t - cwDist a s
          else cwDist a s - cwDist a t)) := by
  have hs : cwDist a s < n := Nat.mod_lt _ hn
  have ht : cwDist a t < n := Nat.mod_lt _ hn
  conv_lhs => rw [← shiftPoint_cwDist hn a s, ← shiftPoint_cwDist hn a t]
  exact dist_shift_eq_min_diff hn hs ht

private theorem dist_from_root {n : Nat} (hn : 0 < n) (a s : Fin n) :
    dist s a = min (cwDist a s) (n - cwDist a s) := by
  have hs : cwDist a s < n := Nat.mod_lt _ hn
  have h := dist_shift_zero_eq_min (a := a.val) hn hs
  change dist (shiftPoint n hn a (cwDist a s)) (shiftPoint n hn a 0) = _ at h
  simpa only [shiftPoint_cwDist, shiftPoint_zero] using h

/-- Strengthened midpoint identity: equidistant landmarks lie at actual arc midpoints. -/
theorem vertex_eqdist_twice_midpoint {n : Nat} (hn : 0 < n) {x y s : Fin n}
    (hxy : x ≠ y) (h : dist s x = dist s y) :
    2 * cwDist x s = cwDist x y ∨ 2 * cwDist x s = cwDist x y + n := by
  have hd0 := cwDist_pos_of_ne hn hxy
  have hd : cwDist x y < n := Nat.mod_lt _ hn
  have ht : cwDist x s < n := Nat.mod_lt _ hn
  rw [dist_from_root hn x s, dist_coordinates hn x s y] at h
  split_ifs at h <;> omega

/-- Two distinct landmarks with the same code on two vertices must be antipodal. -/
theorem equal_vertex_codes_imp_antipodal {n : Nat} (hn : 0 < n)
    {x y a b : Fin n} (hxy : x ≠ y) (hab : a ≠ b)
    (ha : dist a x = dist a y) (hb : dist b x = dist b y) :
    2 * cwDist a b = n := by
  have ham := vertex_eqdist_twice_midpoint hn hxy ha
  have hbm := vertex_eqdist_twice_midpoint hn hxy hb
  have hne : cwDist x a ≠ cwDist x b := by
    intro he
    apply hab
    rw [← shiftPoint_cwDist hn x a, ← shiftPoint_cwDist hn x b, he]
  rw [cwDist_coordinates hn x a b]
  rcases ham with ha | ha <;> rcases hbm with hb | hb <;> split_ifs <;> omega

/-- Any non-antipodal pair resolves a cycle. -/
theorem vertex_pair_resolving_of_not_antipodal {n : Nat} (hn : 0 < n)
    (a b : Fin n) (hab : a ≠ b) (hanti : 2 * cwDist a b ≠ n) :
    (coordVertexSystem n).Resolving {a, b} := by
  intro x y hxy
  by_cases ha : dist a x ≠ dist a y
  · exact ⟨a, by simp, ha⟩
  · refine ⟨b, by simp, ?_⟩
    intro hb
    exact hanti (equal_vertex_codes_imp_antipodal hn hxy hab (not_ne_iff.mp ha) hb)

/-- On odd cycles every pair of distinct landmarks resolves. -/
theorem odd_vertex_pair_resolving {k : Nat} (_hk : 1 ≤ k)
    (a b : Fin (2*k+1)) (hab : a ≠ b) :
    (coordVertexSystem (2*k+1)).Resolving {a, b} := by
  apply vertex_pair_resolving_of_not_antipodal (odd_len_pos k) a b hab
  omega

/-- At least three landmarks always resolve the cycle vertices. -/
theorem vertex_resolving_of_card_ge_three {n : Nat} (hn : 0 < n)
    (S : Finset (Fin n)) (hS : 3 ≤ S.card) : (coordVertexSystem n).Resolving S := by
  intro x y hxy
  exact vertex_pair_separated_of_card_ge_three hn hS hxy

/-- At least three landmarks always resolve the cycle edges. -/
theorem edge_resolving_of_card_ge_three {n : Nat} (hn : 0 < n) (hn2 : 1 < n)
    (S : Finset (Fin n)) (hS : 3 ≤ S.card) : (coordEdgeSystem n hn).Resolving S := by
  intro x y hxy
  exact edge_pair_separated_of_card_ge_three hn hn2 hS hxy

theorem cwDist_doubleVertex {n : Nat} (hn : 0 < n) (a b : Fin n) :
    cwDist (doubleVertex hn a) (doubleVertex hn b) = 2 * cwDist a b := by
  unfold cwDist doubleVertex
  change (2*b.val + 2*n - 2*a.val) % (2*n) = 2 * ((b.val+n-a.val) % n)
  have hrew : 2*b.val + 2*n - 2*a.val = 2*(b.val+n-a.val) := by
    have := a.isLt
    omega
  rw [hrew, Nat.mul_mod_mul_left]

/-- The same antipodal obstruction controls equal edge codes. -/
theorem equal_edge_codes_imp_antipodal {n : Nat} (hn : 0 < n) (hn2 : 1 < n)
    {x y a b : Fin n} (hxy : x ≠ y) (hab : a ≠ b)
    (ha : edgeDist hn a x = edgeDist hn a y)
    (hb : edgeDist hn b x = edgeDist hn b y) :
    2 * cwDist a b = n := by
  have hmid : edgeMidpoint hn x ≠ edgeMidpoint hn y :=
    fun he => hxy (edgeMidpoint_injective hn he)
  have hdouble : doubleVertex hn a ≠ doubleVertex hn b :=
    fun he => hab (doubleVertex_injective hn he)
  have ha' : dist (doubleVertex hn a) (edgeMidpoint hn x) =
      dist (doubleVertex hn a) (edgeMidpoint hn y) := by
    rw [dist_double_edgeMid_eq hn hn2, dist_double_edgeMid_eq hn hn2, ha]
  have hb' : dist (doubleVertex hn b) (edgeMidpoint hn x) =
      dist (doubleVertex hn b) (edgeMidpoint hn y) := by
    rw [dist_double_edgeMid_eq hn hn2, dist_double_edgeMid_eq hn hn2, hb]
  have h := equal_vertex_codes_imp_antipodal (by omega : 0 < 2*n) hmid hdouble ha' hb'
  rw [cwDist_doubleVertex] at h
  omega

/-- Any non-antipodal pair resolves the cycle edges. -/
theorem edge_pair_resolving_of_not_antipodal {n : Nat} (hn : 0 < n) (hn2 : 1 < n)
    (a b : Fin n) (hab : a ≠ b) (hanti : 2 * cwDist a b ≠ n) :
    (coordEdgeSystem n hn).Resolving {a, b} := by
  intro x y hxy
  by_cases ha : edgeDist hn a x ≠ edgeDist hn a y
  · exact ⟨a, by simp, ha⟩
  · refine ⟨b, by simp, ?_⟩
    intro hb
    exact hanti (equal_edge_codes_imp_antipodal hn hn2 hxy hab (not_ne_iff.mp ha) hb)

theorem odd_edge_pair_resolving {k : Nat} (hk : 1 ≤ k)
    (a b : Fin (2*k+1)) (hab : a ≠ b) :
    (coordEdgeSystem (2*k+1) (odd_len_pos k)).Resolving {a, b} := by
  apply edge_pair_resolving_of_not_antipodal (odd_len_pos k) (by omega) a b hab
  omega

private theorem reflected_neighbors_ne {n : Nat} (hn3 : 3 ≤ n) (a : Fin n) :
    shiftPoint n (by omega) a 1 ≠ shiftPoint n (by omega) a (n-1) := by
  intro he
  have h1 := cwDist_shiftPoint_of_lt (by omega : 0 < n) a (by omega : 1 < n)
  have h2 := cwDist_shiftPoint_of_lt (by omega : 0 < n) a (by omega : n-1 < n)
  rw [he] at h1
  omega

private theorem root_reflected_neighbor_distances {n : Nat} (hn3 : 3 ≤ n) (a : Fin n) :
    dist a (shiftPoint n (by omega) a 1) =
      dist a (shiftPoint n (by omega) a (n-1)) := by
  rw [dist_comm a, dist_comm a, dist_from_root (by omega), dist_from_root (by omega),
    cwDist_shiftPoint_of_lt (by omega) a (by omega : 1 < n),
    cwDist_shiftPoint_of_lt (by omega) a (by omega : n-1 < n)]
  omega

/-- A singleton never resolves a cycle of order at least three. -/
theorem singleton_not_vertexResolving {n : Nat} (hn3 : 3 ≤ n) (a : Fin n) :
    ¬ (coordVertexSystem n).Resolving {a} := by
  intro hres
  obtain ⟨s, hs, hdist⟩ := hres _ _ (reflected_neighbors_ne hn3 a)
  have hsa : s = a := Finset.mem_singleton.mp hs
  subst s
  exact hdist (root_reflected_neighbor_distances hn3 a)

private theorem predecessor_next {n : Nat} (hn3 : 3 ≤ n) (a : Fin n) :
    (⟨((shiftPoint n (by omega) a (n-1)).val+1) % n,
      Nat.mod_lt _ (by omega)⟩ : Fin n) = a := by
  apply Fin.ext
  change (((a.val+(n-1)) % n + 1) % n) = a.val
  rw [Nat.mod_add_mod]
  have hrew : a.val+(n-1)+1 = a.val+n := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

private theorem predecessor_ne {n : Nat} (hn3 : 3 ≤ n) (a : Fin n) :
    shiftPoint n (by omega) a (n-1) ≠ a := by
  intro he
  have h := cwDist_shiftPoint_of_lt (by omega : 0 < n) a (by omega : n-1 < n)
  rw [he, (cwDist_eq_zero_iff (by omega) a a).mpr rfl] at h
  omega

/-- A singleton also fails to distinguish its two incident edges. -/
theorem singleton_not_edgeResolving {n : Nat} (hn3 : 3 ≤ n) (a : Fin n) :
    ¬ (coordEdgeSystem n (by omega)).Resolving {a} := by
  intro hres
  obtain ⟨s, hs, hdist⟩ := hres a (shiftPoint n (by omega) a (n-1))
    (Ne.symm (predecessor_ne hn3 a))
  have hsa : s = a := Finset.mem_singleton.mp hs
  subst s
  apply hdist
  change edgeDist (by omega) a a = edgeDist (by omega) a (shiftPoint n (by omega) a (n-1))
  rw [edgeDist_self]
  unfold edgeDist
  rw [predecessor_next hn3, dist_self, Nat.min_zero]

/-- Antipodal landmarks have identical codes on the two reflected neighbors. -/
theorem antipodal_pair_not_vertexResolving {n : Nat} (hn3 : 3 ≤ n)
    (a b : Fin n) (hanti : 2 * cwDist a b = n) :
    ¬ (coordVertexSystem n).Resolving {a, b} := by
  let x := shiftPoint n (by omega) a 1
  let y := shiftPoint n (by omega) a (n-1)
  have hax : cwDist a x = 1 := cwDist_shiftPoint_of_lt (by omega) a (by omega)
  have hay : cwDist a y = n-1 := cwDist_shiftPoint_of_lt (by omega) a (by omega)
  have hb : dist b x = dist b y := by
    rw [dist_coordinates (by omega) a b x, dist_coordinates (by omega) a b y, hax, hay]
    split_ifs <;> omega
  intro hres
  obtain ⟨s, hs, hdist⟩ := hres x y (reflected_neighbors_ne hn3 a)
  rcases Finset.mem_insert.mp hs with hsa | hs
  · subst s
    exact hdist (root_reflected_neighbor_distances hn3 a)
  · exact hdist (Finset.mem_singleton.mp hs ▸ hb)

/-- Antipodal landmarks also have identical codes on the two edges at their base. -/
theorem antipodal_pair_not_edgeResolving {n : Nat} (hn3 : 3 ≤ n)
    (a b : Fin n) (hanti : 2 * cwDist a b = n) :
    ¬ (coordEdgeSystem n (by omega)).Resolving {a, b} := by
  let y := shiftPoint n (by omega) a (n-1)
  have hay : cwDist a y = n-1 := cwDist_shiftPoint_of_lt (by omega) a (by omega)
  have hablt : cwDist a b < n := Nat.mod_lt _ (by omega)
  have hya : cwDist y a = 1 := by
    rw [cwDist_coordinates (by omega) a y a, hay,
      (cwDist_eq_zero_iff (by omega) a a).mpr rfl]
    split_ifs <;> omega
  have hyb : cwDist y b = cwDist a b + 1 := by
    rw [cwDist_coordinates (by omega) a y b, hay]
    split_ifs <;> omega
  have ha : edgeDist (by omega) a a = edgeDist (by omega) a y := by
    rw [edgeDist_self, edgeDist_eq_min_cw_from_start (by omega) (by omega), hya]
    simp
  have hb : edgeDist (by omega) b a = edgeDist (by omega) b y := by
    rw [edgeDist_eq_min_cw_from_start (by omega) (by omega),
      edgeDist_eq_min_cw_from_start (by omega) (by omega), hyb]
    omega
  intro hres
  obtain ⟨s, hs, hdist⟩ := hres a y (Ne.symm (predecessor_ne hn3 a))
  rcases Finset.mem_insert.mp hs with hsa | hs
  · subst s
    exact hdist ha
  · exact hdist (Finset.mem_singleton.mp hs ▸ hb)

private theorem cycle_nonResolving_iff {n : Nat} (hn3 : 3 ≤ n)
    (M : ResolverSystem (Fin n) (Fin n))
    (hsingle : ∀ a, ¬ M.Resolving {a})
    (hpair : ∀ a b, a ≠ b → 2*cwDist a b ≠ n → M.Resolving {a,b})
    (hanti : ∀ a b, 2*cwDist a b = n → ¬ M.Resolving {a,b})
    (hthree : ∀ S, 3 ≤ S.card → M.Resolving S) (S : Finset (Fin n)) :
    ¬ M.Resolving S ↔ S.card ≤ 1 ∨
      ∃ a b, S = {a,b} ∧ a ≠ b ∧ 2*cwDist a b = n := by
  haveI : NeZero n := ⟨by omega⟩
  constructor
  · intro hres
    by_cases hsmall : S.card ≤ 1
    · exact Or.inl hsmall
    · have hc2 : S.card = 2 := by
        by_contra hne
        exact hres (hthree S (by omega))
      obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc2
      right
      refine ⟨a,b,rfl,hab,?_⟩
      by_contra hnot
      exact hres (hpair a b hab hnot)
  · rintro (hsmall | ⟨a,b,rfl,_,hab⟩)
    · obtain ⟨a, hsub⟩ := Finset.card_le_one_iff_subset_singleton.mp hsmall
      intro hres
      exact hsingle a (ResolverSystem.resolving_mono M hsub hres)
    · exact hanti a b hab

private theorem coord_vertex_nonResolving_iff {n : Nat} (hn3 : 3 ≤ n) (S : Finset (Fin n)) :
    ¬ (coordVertexSystem n).Resolving S ↔ S.card ≤ 1 ∨
      ∃ a b, S = {a,b} ∧ a ≠ b ∧ 2*cwDist a b = n :=
  cycle_nonResolving_iff hn3 (coordVertexSystem n) (singleton_not_vertexResolving hn3)
    (fun a b => vertex_pair_resolving_of_not_antipodal (by omega) a b)
    (antipodal_pair_not_vertexResolving hn3)
    (vertex_resolving_of_card_ge_three (by omega)) S

private theorem coord_edge_nonResolving_iff {n : Nat} (hn3 : 3 ≤ n) (S : Finset (Fin n)) :
    ¬ (coordEdgeSystem n (by omega)).Resolving S ↔ S.card ≤ 1 ∨
      ∃ a b, S = {a,b} ∧ a ≠ b ∧ 2*cwDist a b = n :=
  cycle_nonResolving_iff hn3 (coordEdgeSystem n (by omega)) (singleton_not_edgeResolving hn3)
    (fun a b => edge_pair_resolving_of_not_antipodal (by omega) (by omega) a b)
    (antipodal_pair_not_edgeResolving hn3)
    (edge_resolving_of_card_ge_three (by omega) (by omega)) S

theorem two_mul_dist_eq_iff_cwDist {n : Nat} (hn : 0 < n) (a b : Fin n) :
    2 * dist a b = n ↔ 2 * cwDist a b = n := by
  have ha := a.isLt
  have hb := b.isLt
  unfold dist
  rw [cwDist_eq_if a b, cwDist_eq_if b a]
  simp only [min_def]
  split_ifs <;> omega

/-- Antipodality in `cycleGraph n`, read off in coordinates. -/
theorem two_mul_cycleGraph_dist_eq_iff {n : Nat} (hn : 2 ≤ n) (a b : Fin n) :
    2 * (cycleGraph n).dist a b = n ↔ 2 * cwDist a b = n := by
  rw [cycleGraph_dist hn]
  exact two_mul_dist_eq_iff_cwDist (by omega) a b

/-- Proposition 4.5, standard classification: on a cycle of order at least three the
non-resolving sets are the sets of size at most one and the antipodal pairs. -/
theorem vertex_nonResolving_iff {n : Nat} (hn3 : 3 ≤ n) (S : Finset (Fin n)) :
    ¬ (Graph.vertexSystem (cycleGraph n)).Resolving S ↔ S.card ≤ 1 ∨
      ∃ a b, S = {a,b} ∧ a ≠ b ∧ 2 * (cycleGraph n).dist a b = n := by
  simp only [vertex_resolving_cycleGraph_iff hn3,
    two_mul_cycleGraph_dist_eq_iff (by omega : 2 ≤ n)]
  exact coord_vertex_nonResolving_iff hn3 S

/-- Proposition 4.5, edge classification; the exceptional sets are the same. -/
theorem edge_nonResolving_iff {n : Nat} (hn3 : 3 ≤ n) (S : Finset (Fin n)) :
    ¬ (Graph.edgeSystem (cycleGraph n)).Resolving S ↔ S.card ≤ 1 ∨
      ∃ a b, S = {a,b} ∧ a ≠ b ∧ 2 * (cycleGraph n).dist a b = n := by
  simp only [edge_resolving_cycleGraph_iff hn3,
    two_mul_cycleGraph_dist_eq_iff (by omega : 2 ≤ n)]
  exact coord_edge_nonResolving_iff hn3 S

/-- Standard and edge resolving families coincide for every cycle of order at least three. -/
theorem edgeResolving_iff_vertexResolving {n : Nat} (hn3 : 3 ≤ n) (S : Finset (Fin n)) :
    (Graph.edgeSystem (cycleGraph n)).Resolving S ↔
      (Graph.vertexSystem (cycleGraph n)).Resolving S := by
  classical
  exact not_iff_not.mp ((edge_nonResolving_iff hn3 S).trans (vertex_nonResolving_iff hn3 S).symm)

theorem odd_vertex_nonResolving_iff {k : Nat} (hk : 1 ≤ k)
    (S : Finset (Fin (2*k+1))) :
    ¬ (Graph.vertexSystem (cycleGraph (2*k+1))).Resolving S ↔ S.card ≤ 1 := by
  rw [vertex_nonResolving_iff (by omega)]
  constructor
  · rintro (h | ⟨a,b,_,_,hanti⟩)
    · exact h
    · omega
  · exact Or.inl

theorem odd_edge_nonResolving_iff {k : Nat} (hk : 1 ≤ k)
    (S : Finset (Fin (2*k+1))) :
    ¬ (Graph.edgeSystem (cycleGraph (2*k+1))).Resolving S ↔ S.card ≤ 1 := by
  rw [edgeResolving_iff_vertexResolving (by omega)]
  exact odd_vertex_nonResolving_iff hk S

attribute [local instance] Classical.propDecidable in
private theorem count_of_all_nonResolving_at_level {n : Nat} {Obj : Type*}
    (M : ResolverSystem (Fin n) Obj) (j : Nat)
    (h : ∀ S : Finset (Fin n), S.card = j → ¬ M.Resolving S) :
    nonResolvingCount (Fin n) M.Resolving j = Nat.choose n j := by
  unfold nonResolvingCount nonResolvingSubsets
  have heq : ((Finset.univ : Finset (Fin n)).powersetCard j).filter
      (fun S => ¬ M.Resolving S) = (Finset.univ : Finset (Fin n)).powersetCard j := by
    apply Finset.filter_true_of_mem
    intro S hS
    exact h S (Finset.mem_powersetCard.mp hS).2
  rw [heq]
  simp

attribute [local instance] Classical.propDecidable in
private theorem count_of_all_resolving_at_level {n : Nat} {Obj : Type*}
    (M : ResolverSystem (Fin n) Obj) (j : Nat)
    (h : ∀ S : Finset (Fin n), S.card = j → M.Resolving S) :
    nonResolvingCount (Fin n) M.Resolving j = 0 := by
  unfold nonResolvingCount nonResolvingSubsets
  have heq : ((Finset.univ : Finset (Fin n)).powersetCard j).filter
      (fun S => ¬ M.Resolving S) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro S hS hbad
    exact hbad (h S (Finset.mem_powersetCard.mp hS).2)
  rw [heq]
  simp

attribute [local instance] Classical.propDecidable in
theorem odd_vertex_nonResolvingCount {k : Nat} (hk : 1 ≤ k) (j : Nat) :
    nonResolvingCount (Fin (2*k+1)) (Graph.vertexSystem (cycleGraph (2*k+1))).Resolving j =
      if j = 0 then 1 else if j = 1 then 2*k+1 else 0 := by
  by_cases hj0 : j = 0
  · subst j
    rw [count_of_all_nonResolving_at_level _ _ (fun S hS =>
      (odd_vertex_nonResolving_iff hk S).mpr (by omega))]
    simp
  · by_cases hj1 : j = 1
    · subst j
      rw [count_of_all_nonResolving_at_level _ _ (fun S hS =>
        (odd_vertex_nonResolving_iff hk S).mpr (by omega))]
      simp
    · rw [count_of_all_resolving_at_level _ _ (fun S hS => by
        by_contra hnres
        have := (odd_vertex_nonResolving_iff hk S).mp hnres
        omega)]
      simp [hj0, hj1]

attribute [local instance] Classical.propDecidable in
theorem odd_edge_nonResolvingCount {k : Nat} (hk : 1 ≤ k) (j : Nat) :
    nonResolvingCount (Fin (2*k+1)) (Graph.edgeSystem (cycleGraph (2*k+1))).Resolving j =
      if j = 0 then 1 else if j = 1 then 2*k+1 else 0 := by
  change resolvingCount (Fin (2*k+1))
    (fun S => ¬ (Graph.edgeSystem (cycleGraph (2*k+1))).Resolving S) j = _
  rw [resolvingCount_congr (fun S => not_congr (edgeResolving_iff_vertexResolving (by omega) S))]
  exact odd_vertex_nonResolvingCount hk j

theorem cwDist_eq_if_le {n : Nat} (a b : Fin n) :
    cwDist a b = if a.val ≤ b.val then b.val-a.val else n-(a.val-b.val) := by
  by_cases hle : a.val ≤ b.val
  · rw [if_pos hle]
    exact cwDist_mk_of_le hle b.isLt
  · rw [if_neg hle]
    exact cwDist_mk_rev_of_lt (by omega) a.isLt

/-- Antipodal pairs are indexed once by their vertex in the first half of the cycle. -/
def antipodalPair (k : Nat) (a : Fin k) : Finset (Fin (2*k)) :=
  {⟨a.val, by omega⟩, ⟨a.val+k, by omega⟩}

theorem card_antipodalPair (k : Nat) (a : Fin k) : (antipodalPair k a).card = 2 := by
  have hne : (⟨a.val, by omega⟩ : Fin (2*k)) ≠ ⟨a.val+k, by omega⟩ := by
    intro he
    have hv := congrArg Fin.val he
    change a.val = a.val+k at hv
    have := a.isLt
    omega
  simp [antipodalPair, hne]

theorem antipodalPair_injective (k : Nat) : Function.Injective (antipodalPair k) := by
  intro a b he
  have ha : (⟨a.val, by omega⟩ : Fin (2*k)) ∈ antipodalPair k b := by
    rw [← he]
    simp [antipodalPair]
  simp only [antipodalPair, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ha
  apply Fin.ext
  have := a.isLt
  rcases ha with h | h
  · exact h
  · change a.val = b.val+k at h
    omega

def antipodalPairs (k : Nat) : Finset (Finset (Fin (2*k))) :=
  Finset.univ.image (antipodalPair k)

theorem card_antipodalPairs (k : Nat) : (antipodalPairs k).card = k := by
  rw [antipodalPairs, Finset.card_image_of_injective _ (antipodalPair_injective k)]
  simp

theorem mem_antipodalPairs_iff {k : Nat} (hk : 2 ≤ k) (S : Finset (Fin (2*k))) :
    S ∈ antipodalPairs k ↔
      ∃ a b, S = {a,b} ∧ a ≠ b ∧ 2*cwDist a b = 2*k := by
  constructor
  · intro hS
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS
    let lo : Fin (2*k) := ⟨a.val, by omega⟩
    let hi : Fin (2*k) := ⟨a.val+k, by omega⟩
    refine ⟨lo, hi, rfl, ?_, ?_⟩
    · intro he
      have hv := congrArg Fin.val he
      dsimp [lo, hi] at hv
      omega
    · rw [cwDist_eq_if_le]
      dsimp [lo, hi]
      rw [if_pos (by omega)]
      omega
  · rintro ⟨a,b,rfl,_,hanti⟩
    rw [cwDist_eq_if_le] at hanti
    have hdiff : a.val+k = b.val ∨ b.val+k = a.val := by
      split_ifs at hanti <;> omega
    rcases hdiff with h | h
    · let t : Fin k := ⟨a.val, by have := b.isLt; omega⟩
      refine Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ?_⟩
      have hlo : (⟨t.val, by omega⟩ : Fin (2*k)) = a := Fin.ext rfl
      have hhi : (⟨t.val+k, by omega⟩ : Fin (2*k)) = b := Fin.ext h
      simp only [antipodalPair, hlo, hhi]
    · let t : Fin k := ⟨b.val, by have := a.isLt; omega⟩
      refine Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ?_⟩
      have hlo : (⟨t.val, by omega⟩ : Fin (2*k)) = b := Fin.ext rfl
      have hhi : (⟨t.val+k, by omega⟩ : Fin (2*k)) = a := Fin.ext h
      simp only [antipodalPair, hlo, hhi, Finset.pair_comm]

attribute [local instance] Classical.propDecidable in
theorem even_vertex_nonResolvingCount_two {k : Nat} (hk : 2 ≤ k) :
    nonResolvingCount (Fin (2*k)) (Graph.vertexSystem (cycleGraph (2*k))).Resolving 2 = k := by
  have hclass (S : Finset (Fin (2*k))) :
      ¬ (Graph.vertexSystem (cycleGraph (2*k))).Resolving S ↔ S.card ≤ 1 ∨
        ∃ a b, S = {a,b} ∧ a ≠ b ∧ 2*cwDist a b = 2*k := by
    simp only [vertex_nonResolving_iff (by omega : 3 ≤ 2*k),
      two_mul_cycleGraph_dist_eq_iff (by omega : 2 ≤ 2*k)]
  unfold nonResolvingCount nonResolvingSubsets
  have heq : ((Finset.univ : Finset (Fin (2*k))).powersetCard 2).filter
      (fun S => ¬ (Graph.vertexSystem (cycleGraph (2*k))).Resolving S) = antipodalPairs k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hcard, hnon⟩
      apply (mem_antipodalPairs_iff hk S).mpr
      rcases (hclass S).mp hnon with hsmall | hanti
      · omega
      · exact hanti
    · intro hmem
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hmem
      refine ⟨card_antipodalPair k a, ?_⟩
      apply (hclass _).mpr
      exact Or.inr ((mem_antipodalPairs_iff hk _).mp (Finset.mem_image.mpr
        ⟨a, Finset.mem_univ a, rfl⟩))
  rw [heq, card_antipodalPairs]

attribute [local instance] Classical.propDecidable in
theorem even_vertex_nonResolvingCount {k : Nat} (hk : 2 ≤ k) (j : Nat) :
    nonResolvingCount (Fin (2*k)) (Graph.vertexSystem (cycleGraph (2*k))).Resolving j =
      if j = 0 then 1 else if j = 1 then 2*k else if j = 2 then k else 0 := by
  by_cases hj0 : j = 0
  · subst j
    rw [count_of_all_nonResolving_at_level _ _ (fun S hS =>
      (vertex_nonResolving_iff (by omega) S).mpr (Or.inl (by omega)))]
    simp
  · by_cases hj1 : j = 1
    · subst j
      rw [count_of_all_nonResolving_at_level _ _ (fun S hS =>
        (vertex_nonResolving_iff (by omega) S).mpr (Or.inl (by omega)))]
      simp
    · by_cases hj2 : j = 2
      · subst j
        simpa using even_vertex_nonResolvingCount_two hk
      · rw [count_of_all_resolving_at_level _ _ (fun S hS =>
          (vertex_resolving_cycleGraph_iff (by omega) S).mpr
            (vertex_resolving_of_card_ge_three (by omega) S (by omega)))]
        simp [hj0, hj1, hj2]

attribute [local instance] Classical.propDecidable in
theorem even_edge_nonResolvingCount {k : Nat} (hk : 2 ≤ k) (j : Nat) :
    nonResolvingCount (Fin (2*k)) (Graph.edgeSystem (cycleGraph (2*k))).Resolving j =
      if j = 0 then 1 else if j = 1 then 2*k else if j = 2 then k else 0 := by
  change resolvingCount (Fin (2*k))
    (fun S => ¬ (Graph.edgeSystem (cycleGraph (2*k))).Resolving S) j = _
  rw [resolvingCount_congr (fun S => not_congr (edgeResolving_iff_vertexResolving (by omega) S))]
  exact even_vertex_nonResolvingCount hk j

attribute [local instance] Classical.propDecidable in
theorem odd_vertex_nonResolvingPolynomial {k : Nat} (hk : 1 ≤ k) :
    nonResolvingPolynomial (Fin (2*k+1)) (Graph.vertexSystem (cycleGraph (2*k+1))).Resolving =
      1 + Polynomial.C ((2*k+1 : Nat) : Int) * Polynomial.X := by
  ext j
  rw [coeff_nonResolvingPolynomial, odd_vertex_nonResolvingCount hk]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X]
  by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;> simp_all [eq_comm]

attribute [local instance] Classical.propDecidable in
theorem even_vertex_nonResolvingPolynomial {k : Nat} (hk : 2 ≤ k) :
    nonResolvingPolynomial (Fin (2*k)) (Graph.vertexSystem (cycleGraph (2*k))).Resolving =
      1 + Polynomial.C ((2*k : Nat) : Int) * Polynomial.X +
        Polynomial.C (k : Int) * Polynomial.X^2 := by
  ext j
  rw [coeff_nonResolvingPolynomial, even_vertex_nonResolvingCount hk]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
  by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;> by_cases hj2 : j = 2 <;> simp_all [eq_comm]

attribute [local instance] Classical.propDecidable in
theorem odd_edge_nonResolvingPolynomial {k : Nat} (hk : 1 ≤ k) :
    nonResolvingPolynomial (Fin (2*k+1)) (Graph.edgeSystem (cycleGraph (2*k+1))).Resolving =
      1 + Polynomial.C ((2*k+1 : Nat) : Int) * Polynomial.X := by
  unfold nonResolvingPolynomial
  rw [resolvingPolynomial_congr (fun S => not_congr (edgeResolving_iff_vertexResolving (by omega) S))]
  exact odd_vertex_nonResolvingPolynomial hk

attribute [local instance] Classical.propDecidable in
theorem even_edge_nonResolvingPolynomial {k : Nat} (hk : 2 ≤ k) :
    nonResolvingPolynomial (Fin (2*k)) (Graph.edgeSystem (cycleGraph (2*k))).Resolving =
      1 + Polynomial.C ((2*k : Nat) : Int) * Polynomial.X +
        Polynomial.C (k : Int) * Polynomial.X^2 := by
  unfold nonResolvingPolynomial
  rw [resolvingPolynomial_congr (fun S => not_congr (edgeResolving_iff_vertexResolving (by omega) S))]
  exact even_vertex_nonResolvingPolynomial hk

private theorem couponFunctional_monomial {n j : Nat} (hn : 0 < n) (hj : j < n) (a : Int) :
    couponPolynomialFunctional n (Polynomial.C a * Polynomial.X^j) =
      (a : Rat) / (Nat.choose (n-1) j : Rat) := by
  unfold couponPolynomialFunctional
  rw [couponSum_eq_sum_div_choose_pred hn]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Int.cast_mul]
  simp [Finset.mem_range.mpr hj, mul_ite, ite_div]

private theorem couponFunctional_one {n : Nat} (hn : 0 < n) :
    couponPolynomialFunctional n 1 = 1 := by
  simpa using couponFunctional_monomial hn hn (1 : Int)

private theorem couponFunctional_linear {n : Nat} (hn : 1 < n) :
    couponPolynomialFunctional n (Polynomial.C (n : Int) * Polynomial.X) =
      (n : Rat) / ((n : Rat) - 1) := by
  have h := couponFunctional_monomial (by omega : 0 < n) hn (n : Int)
  simpa [Nat.cast_sub (by omega : 1 ≤ n)] using h

attribute [local instance] Classical.propDecidable in
/-- Proposition 4.5, standard odd-cycle value. -/
theorem odd_vertex_pdimClosedForm {k : Nat} (hk : 1 ≤ k) :
    pdimClosedForm (Fin (2*k+1)) (Graph.vertexSystem (cycleGraph (2*k+1))).Resolving =
      (2 * ((2*k+1 : Nat) : Rat) - 1) / (((2*k+1 : Nat) : Rat) - 1) := by
  rw [pdimClosedForm_eq_nonResolvingPolynomial_functional, odd_vertex_nonResolvingPolynomial hk,
    Fintype.card_fin, couponPolynomialFunctional_add, couponFunctional_one (odd_len_pos k),
    couponFunctional_linear (by omega)]
  have hden : (((2*k+1 : Nat) : Rat) - 1) ≠ 0 := by
    have hkR : (1 : Rat) ≤ k := by exact_mod_cast hk
    norm_num
    linarith
  field_simp
  ring

attribute [local instance] Classical.propDecidable in
/-- Proposition 4.5, standard even-cycle value. -/
theorem even_vertex_pdimClosedForm {k : Nat} (hk : 2 ≤ k) :
    pdimClosedForm (Fin (2*k)) (Graph.vertexSystem (cycleGraph (2*k))).Resolving =
      (2 * ((2*k : Nat) : Rat) - 2) / (((2*k : Nat) : Rat) - 2) := by
  rw [pdimClosedForm_eq_nonResolvingPolynomial_functional, even_vertex_nonResolvingPolynomial hk,
    Fintype.card_fin, couponPolynomialFunctional_add, couponPolynomialFunctional_add,
    couponFunctional_one (even_len_pos hk), couponFunctional_linear (by omega),
    couponFunctional_monomial (even_len_pos hk) (by omega)]
  have hchooseNat := Nat.choose_succ_right_eq (2*k-1) 1
  simp only [Nat.choose_one_right, show 1+1=2 by decide] at hchooseNat
  have hchoose : (Nat.choose (2*k-1) 2 : Rat) * 2 =
      (((2*k : Nat) : Rat)-1) * (((2*k : Nat) : Rat)-2) := by
    have hcast := congrArg (fun q : Nat => (q : Rat)) hchooseNat
    norm_num [Nat.cast_sub (by omega : 1 ≤ 2*k),
      Nat.cast_sub (by omega : 1 ≤ 2*k-1)] at hcast ⊢
    nlinarith [hcast]
  have hkR : (2 : Rat) ≤ k := by exact_mod_cast hk
  have hden1 : (((2*k : Nat) : Rat)-1) ≠ 0 := by norm_num; linarith
  have hden2 : (((2*k : Nat) : Rat)-2) ≠ 0 := by norm_num; linarith
  have hdenC : (Nat.choose (2*k-1) 2 : Rat) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (by omega : 2 ≤ 2*k-1)
  field_simp
  norm_num [Nat.cast_mul] at hchoose ⊢
  nlinarith [hchoose]

attribute [local instance] Classical.propDecidable in
/-- Proposition 4.5, edge odd-cycle value. -/
theorem odd_edge_pdimClosedForm {k : Nat} (hk : 1 ≤ k) :
    pdimClosedForm (Fin (2*k+1)) (Graph.edgeSystem (cycleGraph (2*k+1))).Resolving =
      (2 * ((2*k+1 : Nat) : Rat) - 1) / (((2*k+1 : Nat) : Rat) - 1) := by
  rw [pdimClosedForm_congr (edgeResolving_iff_vertexResolving (by omega))]
  exact odd_vertex_pdimClosedForm hk

attribute [local instance] Classical.propDecidable in
/-- Proposition 4.5, edge even-cycle value. -/
theorem even_edge_pdimClosedForm {k : Nat} (hk : 2 ≤ k) :
    pdimClosedForm (Fin (2*k)) (Graph.edgeSystem (cycleGraph (2*k))).Resolving =
      (2 * ((2*k : Nat) : Rat) - 2) / (((2*k : Nat) : Rat) - 2) := by
  rw [pdimClosedForm_congr (edgeResolving_iff_vertexResolving (by omega))]
  exact even_vertex_pdimClosedForm hk

end ProbMetricDimProof.Cycle
