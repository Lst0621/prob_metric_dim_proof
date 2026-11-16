import ProbMetricDimProof.PDim.Basic
import Mathlib.Data.Nat.ModEq

/-!
# Mixed resolving sets of cycles

This file contains the cycle-specific definitions and the proved mixed
resolving criterion.  The final statements are the odd block characterization
and the even block-or-small-set characterization needed for the cycle
`pdimClosedForm` evaluation.

Some internal lemma names still contain `boundary`; there this refers to
endpoint vertices of a block, not to an open theorem boundary.
-/

namespace ProbMetricDimProof
namespace Cycle

open scoped BigOperators

lemma odd_len_pos (k : Nat) : 0 < 2 * k + 1 :=
  Nat.succ_pos (2 * k)

lemma even_len_pos {k : Nat} (hk : 2 ≤ k) : 0 < 2 * k :=
  Nat.mul_pos (by decide : 0 < 2)
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) hk)

/-- Clockwise modular distance on `Fin n`, represented as a natural number. -/
def cwDist {n : Nat} (i j : Fin n) : Nat :=
  (j.val + n - i.val) % n

/-- Distance in the cycle `C_n`. -/
def dist {n : Nat} (i j : Fin n) : Nat :=
  min (cwDist i j) (cwDist j i)

theorem dist_comm {n : Nat} (i j : Fin n) : dist i j = dist j i := by
  unfold dist
  rw [min_comm]

theorem dist_self {n : Nat} (x : Fin n) : dist x x = 0 := by
  unfold dist cwDist
  simp

theorem cwDist_mk_of_le {n i j : Nat} (hij : i ≤ j) (hj : j < n) :
    cwDist (n := n) ⟨i, lt_of_le_of_lt hij hj⟩ ⟨j, hj⟩ = j - i := by
  unfold cwDist
  have hrew : j + n - i = (j - i) + n := by omega
  rw [hrew, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem cwDist_mk_rev_of_lt {n i j : Nat} (hij : i < j) (hj : j < n) :
    cwDist (n := n) ⟨j, hj⟩ ⟨i, lt_trans hij hj⟩ = n - (j - i) := by
  unfold cwDist
  have hrew : i + n - j = n - (j - i) := by omega
  rw [hrew]
  exact Nat.mod_eq_of_lt (by omega)

theorem dist_mk_of_le_of_two_mul_sub_le {n i j : Nat} (hij : i ≤ j) (hj : j < n)
    (hhalf : 2 * (j - i) ≤ n) :
    dist (n := n) ⟨i, lt_of_le_of_lt hij hj⟩ ⟨j, hj⟩ = j - i := by
  unfold dist
  rw [cwDist_mk_of_le hij hj]
  by_cases h : i = j
  · subst j
    simp [cwDist]
  · have hlt : i < j := lt_of_le_of_ne hij h
    rw [cwDist_mk_rev_of_lt hlt hj]
    exact min_eq_left (by omega)

theorem cwDist_shift_of_le {n a t j : Nat} (hn : 0 < n) (htj : t ≤ j) (hj : j < n) :
    cwDist (n := n) ⟨(a + t) % n, Nat.mod_lt _ hn⟩
      ⟨(a + j) % n, Nat.mod_lt _ hn⟩ = j - t := by
  unfold cwDist
  apply Nat.mod_eq_of_modEq
  · have hleft : (a + j) % n + n ≡ a + j + n [MOD n] := by
      exact (Nat.mod_modEq (a + j) n).add Nat.ModEq.rfl
    have hright : (a + t) % n ≡ a + t [MOD n] := Nat.mod_modEq (a + t) n
    have hsub :
        (a + j) % n + n - (a + t) % n ≡ a + j + n - (a + t) [MOD n] := by
      exact Nat.ModEq.sub (by have := Nat.mod_lt (a + t) hn; omega) (by omega)
        hleft hright
    have hmid : a + j + n - (a + t) = (j - t) + n := by omega
    have hplus : (j - t) + n ≡ j - t [MOD n] := by
      unfold Nat.ModEq
      rw [Nat.add_mod_right]
    rw [hmid] at hsub
    exact hsub.trans hplus
  · omega

theorem cwDist_shift_rev_of_lt {n a t j : Nat} (hn : 0 < n) (htj : t < j)
    (hj : j < n) :
    cwDist (n := n) ⟨(a + j) % n, Nat.mod_lt _ hn⟩
      ⟨(a + t) % n, Nat.mod_lt _ hn⟩ = n - (j - t) := by
  unfold cwDist
  apply Nat.mod_eq_of_modEq
  · have hleft : (a + t) % n + n ≡ a + t + n [MOD n] := by
      exact (Nat.mod_modEq (a + t) n).add Nat.ModEq.rfl
    have hright : (a + j) % n ≡ a + j [MOD n] := Nat.mod_modEq (a + j) n
    have hsub :
        (a + t) % n + n - (a + j) % n ≡ a + t + n - (a + j) [MOD n] := by
      exact Nat.ModEq.sub (by have := Nat.mod_lt (a + j) hn; omega) (by omega)
        hleft hright
    have hmid : a + t + n - (a + j) = n - (j - t) := by omega
    rwa [hmid] at hsub
  · omega

theorem dist_shift_of_le_of_two_mul_sub_le {n a t j : Nat} (hn : 0 < n)
    (htj : t ≤ j) (hj : j < n) (hhalf : 2 * (j - t) ≤ n) :
    dist (n := n) ⟨(a + t) % n, Nat.mod_lt _ hn⟩
      ⟨(a + j) % n, Nat.mod_lt _ hn⟩ = j - t := by
  unfold dist
  rw [cwDist_shift_of_le hn htj hj]
  by_cases h : t = j
  · subst j
    simp [cwDist]
  · have hlt : t < j := lt_of_le_of_ne htj h
    rw [cwDist_shift_rev_of_lt hn hlt hj]
    exact min_eq_left (by omega)

theorem dist_shift_zero_eq_min {n a t : Nat} (hn : 0 < n) (ht : t < n) :
    dist (n := n) ⟨(a + t) % n, Nat.mod_lt _ hn⟩
      ⟨(a + 0) % n, Nat.mod_lt _ hn⟩ = min t (n - t) := by
  unfold dist
  rw [cwDist_shift_of_le (n := n) (a := a) (t := 0) (j := t) hn (by omega) ht]
  by_cases ht0 : t = 0
  · subst t
    simp [cwDist]
  · have h0t : 0 < t := Nat.pos_of_ne_zero ht0
    rw [cwDist_shift_rev_of_lt (n := n) (a := a) (t := 0) (j := t) hn h0t ht]
    simp
    rw [min_comm]

theorem dist_shift_eq_min_diff {n a t d : Nat} (hn : 0 < n)
    (ht : t < n) (hd : d < n) :
    dist (n := n) ⟨(a + t) % n, Nat.mod_lt _ hn⟩
      ⟨(a + d) % n, Nat.mod_lt _ hn⟩ =
        min (if t ≤ d then d - t else t - d)
          (n - (if t ≤ d then d - t else t - d)) := by
  by_cases htd : t ≤ d
  · simp [htd]
    unfold dist
    rw [cwDist_shift_of_le (n := n) (a := a) (t := t) (j := d) hn htd hd]
    by_cases heq : t = d
    · subst d
      simp [cwDist]
    · have hlt : t < d := lt_of_le_of_ne htd heq
      rw [cwDist_shift_rev_of_lt (n := n) (a := a) (t := t) (j := d) hn hlt hd]
  · have hdt : d ≤ t := le_of_not_ge htd
    simp [htd]
    unfold dist
    rw [cwDist_shift_of_le (n := n) (a := a) (t := d) (j := t) hn hdt ht]
    by_cases heq : d = t
    · subst t
      simp [cwDist]
    · have hlt : d < t := lt_of_le_of_ne hdt heq
      rw [cwDist_shift_rev_of_lt (n := n) (a := a) (t := d) (j := t) hn hlt ht]
      rw [min_comm]

theorem vertex_eqdist_midpoint_values {n d t : Nat}
    (hd0 : 0 < d) (hdn : d < n) (ht : t < n)
    (h : min t (n - t) = min (if t ≤ d then d - t else t - d)
      (n - (if t ≤ d then d - t else t - d))) :
    t = d / 2 ∨ t = (d + n) / 2 := by
  by_cases htd : t ≤ d
  · simp [htd] at h
    by_cases hL : t ≤ n - t
    · have hLs : min t (n - t) = t := min_eq_left hL
      by_cases hR : d - t ≤ n - (d - t)
      · have hRs : min (d - t) (n - (d - t)) = d - t := min_eq_left hR
        have heq : t = d - t := by simpa [hLs, hRs] using h
        left
        omega
      · have hRs : min (d - t) (n - (d - t)) = n - (d - t) :=
          min_eq_right (le_of_not_ge hR)
        have heq : t = n - (d - t) := by simpa [hLs, hRs] using h
        omega
    · have hLs : min t (n - t) = n - t := min_eq_right (le_of_not_ge hL)
      by_cases hR : d - t ≤ n - (d - t)
      · have hRs : min (d - t) (n - (d - t)) = d - t := min_eq_left hR
        have heq : n - t = d - t := by simpa [hLs, hRs] using h
        omega
      · have hRs : min (d - t) (n - (d - t)) = n - (d - t) :=
          min_eq_right (le_of_not_ge hR)
        have heq : n - t = n - (d - t) := by simpa [hLs, hRs] using h
        left
        omega
  · have htdlt : d < t := lt_of_not_ge htd
    simp [htd] at h
    by_cases hL : t ≤ n - t
    · have hLs : min t (n - t) = t := min_eq_left hL
      by_cases hR : t - d ≤ n - (t - d)
      · have hRs : min (t - d) (n - (t - d)) = t - d := min_eq_left hR
        have heq : t = t - d := by simpa [hLs, hRs] using h
        omega
      · have hRs : min (t - d) (n - (t - d)) = n - (t - d) :=
          min_eq_right (le_of_not_ge hR)
        have heq : t = n - (t - d) := by simpa [hLs, hRs] using h
        right
        omega
    · have hLs : min t (n - t) = n - t := min_eq_right (le_of_not_ge hL)
      by_cases hR : t - d ≤ n - (t - d)
      · have hRs : min (t - d) (n - (t - d)) = t - d := min_eq_left hR
        have heq : n - t = t - d := by simpa [hLs, hRs] using h
        right
        omega
      · have hRs : min (t - d) (n - (t - d)) = n - (t - d) :=
          min_eq_right (le_of_not_ge hR)
        have heq : n - t = n - (t - d) := by simpa [hLs, hRs] using h
        omega

/-- The edge indexed by `i : Fin n` joins `i` to `i+1`. -/
def edgeDist {n : Nat} (hn : 0 < n) (s : Fin n) (e : Fin n) : Nat :=
  min (dist s e)
    (dist s ⟨(e.val + 1) % n, Nat.mod_lt (e.val + 1) hn⟩)

theorem edgeDist_self {n : Nat} (hn : 0 < n) (x : Fin n) :
    edgeDist hn x x = 0 := by
  unfold edgeDist
  simp [dist_self]

theorem odd_endpoint_le_next {k t : Nat} (hk : 1 ≤ k) (ht : t < k + 1) :
    dist (n := 2 * k + 1) ⟨t, by omega⟩ ⟨k, by omega⟩ ≤
      dist (n := 2 * k + 1) ⟨t, by omega⟩ ⟨k + 1, by omega⟩ := by
  have hleft : dist (n := 2 * k + 1) ⟨t, by omega⟩ ⟨k, by omega⟩ = k - t := by
    exact dist_mk_of_le_of_two_mul_sub_le (n := 2 * k + 1) (i := t) (j := k)
      (by omega) (by omega) (by omega)
  by_cases ht0 : t = 0
  · subst t
    have hright : dist (n := 2 * k + 1) ⟨0, by omega⟩ ⟨k + 1, by omega⟩ = k := by
      unfold dist
      rw [cwDist_mk_of_le (n := 2 * k + 1) (i := 0) (j := k + 1)
        (by omega) (by omega)]
      rw [cwDist_mk_rev_of_lt (n := 2 * k + 1) (i := 0) (j := k + 1)
        (by omega) (by omega)]
      omega
    rw [hleft, hright]
    omega
  · have hright :
        dist (n := 2 * k + 1) ⟨t, by omega⟩ ⟨k + 1, by omega⟩ = k + 1 - t := by
      exact dist_mk_of_le_of_two_mul_sub_le (n := 2 * k + 1) (i := t) (j := k + 1)
        (by omega) (by omega) (by omega)
    rw [hleft, hright]
    omega

theorem even_endpoint_le_next {k t : Nat} (hk : 2 ≤ k) (ht : t < k) :
    dist (n := 2 * k) ⟨t, by omega⟩ ⟨k - 1, by omega⟩ ≤
      dist (n := 2 * k) ⟨t, by omega⟩ ⟨k, by omega⟩ := by
  have hleft : dist (n := 2 * k) ⟨t, by omega⟩ ⟨k - 1, by omega⟩ = k - 1 - t := by
    exact dist_mk_of_le_of_two_mul_sub_le (n := 2 * k) (i := t) (j := k - 1)
      (by omega) (by omega) (by omega)
  have hright : dist (n := 2 * k) ⟨t, by omega⟩ ⟨k, by omega⟩ = k - t := by
    exact dist_mk_of_le_of_two_mul_sub_le (n := 2 * k) (i := t) (j := k)
      (by omega) (by omega) (by omega)
  rw [hleft, hright]
  omega

theorem odd_shift_endpoint_le_next {k a t : Nat} (hk : 1 ≤ k) (ht : t < k + 1) :
    dist (n := 2 * k + 1) ⟨(a + t) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩
        ⟨(a + k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ ≤
      dist (n := 2 * k + 1) ⟨(a + t) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩
        ⟨(a + (k + 1)) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ := by
  have hleft :
      dist (n := 2 * k + 1) ⟨(a + t) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩
        ⟨(a + k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ = k - t := by
    exact dist_shift_of_le_of_two_mul_sub_le (n := 2 * k + 1) (a := a) (t := t) (j := k)
      (odd_len_pos k) (by omega) (by omega) (by omega)
  by_cases ht0 : t = 0
  · subst t
    have hright :
        dist (n := 2 * k + 1) ⟨(a + 0) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩
          ⟨(a + (k + 1)) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ = k := by
      unfold dist
      rw [cwDist_shift_of_le (n := 2 * k + 1) (a := a) (t := 0) (j := k + 1)
        (odd_len_pos k) (by omega) (by omega)]
      rw [cwDist_shift_rev_of_lt (n := 2 * k + 1) (a := a) (t := 0) (j := k + 1)
        (odd_len_pos k) (by omega) (by omega)]
      omega
    rw [hleft, hright]
    omega
  · have hright :
        dist (n := 2 * k + 1) ⟨(a + t) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩
          ⟨(a + (k + 1)) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ =
            k + 1 - t := by
      exact dist_shift_of_le_of_two_mul_sub_le (n := 2 * k + 1) (a := a) (t := t)
        (j := k + 1) (odd_len_pos k) (by omega) (by omega) (by omega)
    rw [hleft, hright]
    omega

theorem even_shift_endpoint_le_next {k a t : Nat} (hk : 2 ≤ k) (ht : t < k) :
    dist (n := 2 * k) ⟨(a + t) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
        ⟨(a + (k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ ≤
      dist (n := 2 * k) ⟨(a + t) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
        ⟨(a + k) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ := by
  have hleft :
      dist (n := 2 * k) ⟨(a + t) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
        ⟨(a + (k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ =
          k - 1 - t := by
    exact dist_shift_of_le_of_two_mul_sub_le (n := 2 * k) (a := a) (t := t)
      (j := k - 1) (even_len_pos hk) (by omega) (by omega) (by omega)
  have hright :
      dist (n := 2 * k) ⟨(a + t) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
        ⟨(a + k) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ = k - t := by
    exact dist_shift_of_le_of_two_mul_sub_le (n := 2 * k) (a := a) (t := t) (j := k)
      (even_len_pos hk) (by omega) (by omega) (by omega)
  rw [hleft, hright]
  omega

theorem even_shift_antipode_next_dist {k a : Nat} (hk : 2 ≤ k) :
    dist (n := 2 * k) ⟨(a + 0) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
        ⟨(a + (k + 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ = k - 1 := by
  unfold dist
  rw [cwDist_shift_of_le (n := 2 * k) (a := a) (t := 0) (j := k + 1)
    (even_len_pos hk) (by omega) (by omega)]
  rw [cwDist_shift_rev_of_lt (n := 2 * k) (a := a) (t := 0) (j := k + 1)
    (even_len_pos hk) (by omega) (by omega)]
  have hsub : 2 * k - (k + 1 - 0) = k - 1 := by omega
  rw [hsub]
  exact min_eq_right (by omega)

/-- Internal coordinate form of the vertex system of `cycleGraph n`; the two have the
same resolving sets for `n ≥ 3` (`Cycle.vertex_resolving_cycleGraph_iff`). -/
def coordVertexSystem (n : Nat) : ResolverSystem (Fin n) (Fin n) := ⟨dist⟩

/-- Internal coordinate form of the edge system of `cycleGraph n`, with edge `e`
joining `e` to `e+1` (`Cycle.edge_resolving_cycleGraph_iff`). -/
def coordEdgeSystem (n : Nat) (hn : 0 < n) : ResolverSystem (Fin n) (Fin n) :=
  ⟨edgeDist hn⟩

/-- Internal coordinate form of the mixed system of `cycleGraph n`.  Vertices and edges
are both indexed by `Fin n`; edge `i` is the edge from `i` to `i+1`
(`Cycle.mixed_resolving_cycleGraph_iff`). -/
def coordMixedSystem (n : Nat) (hn : 0 < n) :
    ResolverSystem (Fin n) (ResolverSystem.MixedObj (Fin n) (Fin n)) :=
  ResolverSystem.mixedSystem (Fin n) (Fin n)
    (fun s v => dist s v)
    (fun s e => edgeDist hn s e)

theorem separates_symm
    {V Obj : Type*} [DecidableEq V] {M : ResolverSystem V Obj}
    {S : Finset V} {x y : Obj} :
    M.Separates S x y -> M.Separates S y x := by
  intro h
  rcases h with ⟨s, hs, hdist⟩
  exact ⟨s, hs, fun h => hdist h.symm⟩

theorem mixed_resolving_of_cases
    {V E : Type*} [DecidableEq V] [DecidableEq E]
    {M : ResolverSystem V (ResolverSystem.MixedObj V E)} {S : Finset V}
    (hVV :
      ∀ x y : V, x ≠ y ->
        M.Separates S (ResolverSystem.MixedObj.vertex x)
          (ResolverSystem.MixedObj.vertex y))
    (hEE :
      ∀ x y : E, x ≠ y ->
        M.Separates S (ResolverSystem.MixedObj.edge x)
          (ResolverSystem.MixedObj.edge y))
    (hVE :
      ∀ v e,
        M.Separates S (ResolverSystem.MixedObj.vertex v)
          (ResolverSystem.MixedObj.edge e)) :
    M.Resolving S := by
  intro x y hxy
  cases x with
  | vertex v =>
      cases y with
      | vertex w =>
          exact hVV v w (by intro h; exact hxy (by simp [h]))
      | edge e =>
          exact hVE v e
  | edge e =>
      cases y with
      | vertex v =>
          exact separates_symm (hVE v e)
      | edge f =>
          exact hEE e f (by intro h; exact hxy (by simp [h]))

theorem mixed_nonResolving_implies_failed_case
    {V E : Type*} [DecidableEq V] [DecidableEq E]
    {M : ResolverSystem V (ResolverSystem.MixedObj V E)} {S : Finset V}
    (hnres : ¬ M.Resolving S) :
      (∃ x y : V, x ≠ y ∧
        ¬ M.Separates S (ResolverSystem.MixedObj.vertex x)
          (ResolverSystem.MixedObj.vertex y)) ∨
      (∃ x y : E, x ≠ y ∧
        ¬ M.Separates S (ResolverSystem.MixedObj.edge x)
          (ResolverSystem.MixedObj.edge y)) ∨
      (∃ v e,
        ¬ M.Separates S (ResolverSystem.MixedObj.vertex v)
          (ResolverSystem.MixedObj.edge e)) := by
  classical
  by_contra hcases
  apply hnres
  apply mixed_resolving_of_cases
  · intro x y hxy
    by_contra hsep
    exact hcases (Or.inl ⟨x, y, hxy, hsep⟩)
  · intro x y hxy
    by_contra hsep
    exact hcases (Or.inr (Or.inl ⟨x, y, hxy, hsep⟩))
  · intro v e
    by_contra hsep
    exact hcases (Or.inr (Or.inr ⟨v, e, hsep⟩))

theorem mixed_nonResolving_implies_failed_vertex_edge
    {V E : Type*} [DecidableEq V] [DecidableEq E]
    {M : ResolverSystem V (ResolverSystem.MixedObj V E)} {S : Finset V}
    (hVV :
      ∀ x y : V, x ≠ y ->
        M.Separates S (ResolverSystem.MixedObj.vertex x)
          (ResolverSystem.MixedObj.vertex y))
    (hEE :
      ∀ x y : E, x ≠ y ->
        M.Separates S (ResolverSystem.MixedObj.edge x)
          (ResolverSystem.MixedObj.edge y))
    (hnres : ¬ M.Resolving S) :
      ∃ v e,
        ¬ M.Separates S (ResolverSystem.MixedObj.vertex v)
          (ResolverSystem.MixedObj.edge e) := by
  rcases mixed_nonResolving_implies_failed_case (M := M) (S := S) hnres with hbad | hbad
  · rcases hbad with ⟨x, y, hxy, hnot⟩
    exact False.elim (hnot (hVV x y hxy))
  · rcases hbad with hbad | hbad
    · rcases hbad with ⟨x, y, hxy, hnot⟩
      exact False.elim (hnot (hEE x y hxy))
    · exact hbad

/-- Three vertices form a geodesic triple when their pairwise cycle distances
sum to the circumference. -/
def GeodesicTriple {n : Nat} (x y z : Fin n) : Prop :=
  x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ dist x y + dist y z + dist z x = n

def ContainsGeodesicTriple {n : Nat} (S : Finset (Fin n)) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, GeodesicTriple x y z

/-- A block of `r` consecutive cycle vertices starting at `a`. -/
def block (n : Nat) (hn : 0 < n) (a : Fin n) (r : Nat) : Finset (Fin n) :=
  (Finset.range r).image fun t =>
    ⟨(a.val + t) % n, Nat.mod_lt (a.val + t) hn⟩

/-- A finite set lies in a consecutive block of length `r`. -/
def InSomeBlock {n : Nat} (hn : 0 < n) (r : Nat) (S : Finset (Fin n)) : Prop :=
  ∃ a : Fin n, S ⊆ block n hn a r

theorem add_cwDist_mod {n : Nat} (_hn : 0 < n) (x y : Fin n) :
    (x.val + cwDist x y) % n = y.val := by
  unfold cwDist
  apply Nat.mod_eq_of_modEq
  · have hdist :
        (y.val + n - x.val) % n ≡ y.val + n - x.val [MOD n] :=
      Nat.mod_modEq (y.val + n - x.val) n
    have hadd :
        x.val + (y.val + n - x.val) % n ≡
          x.val + (y.val + n - x.val) [MOD n] :=
      Nat.ModEq.add_left x.val hdist
    have hrew : x.val + (y.val + n - x.val) = y.val + n := by omega
    have htarget : y.val + n ≡ y.val [MOD n] := by
      unfold Nat.ModEq
      rw [Nat.add_mod_right]
    rw [hrew] at hadd
    exact hadd.trans htarget
  · exact y.isLt

theorem cwDist_eq_zero_iff {n : Nat} (hn : 0 < n) (x y : Fin n) :
    cwDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    ext
    have hadd := add_cwDist_mod hn x y
    rw [h] at hadd
    simpa [Nat.mod_eq_of_lt x.isLt] using hadd
  · intro h
    subst y
    simp [cwDist]

theorem cwDist_pos_of_ne {n : Nat} (hn : 0 < n) {x y : Fin n}
    (hxy : x ≠ y) :
    0 < cwDist x y := by
  exact Nat.pos_of_ne_zero (by
    intro h
    exact hxy ((cwDist_eq_zero_iff hn x y).mp h))

theorem sub_cwDist_mod {n : Nat} (hn : 0 < n) (x y : Fin n) :
    (y.val + (n - cwDist x y)) % n = x.val := by
  unfold cwDist
  apply Nat.mod_eq_of_modEq
  · have hdist :
        (y.val + n - x.val) % n ≡ y.val + n - x.val [MOD n] :=
      Nat.mod_modEq (y.val + n - x.val) n
    have hsub :
        y.val + n - (y.val + n - x.val) ≡
          y.val + n - (y.val + n - x.val) [MOD n] :=
      Nat.ModEq.rfl
    have hleft :
        y.val + n - (y.val + n - x.val) = x.val := by omega
    have hmain :
        y.val + n - (y.val + n - x.val) ≡ y.val + n - (y.val + n - x.val) [MOD n] :=
      Nat.ModEq.rfl
    have hsub' :
        y.val + n - (y.val + n - x.val) ≡
          y.val + n - (y.val + n - x.val) [MOD n] :=
      hmain
    have hgoal :
        y.val + n - (y.val + n - x.val) ≡ y.val + n - (y.val + n - x.val) [MOD n] :=
      hsub'
    have hmod :
        y.val + n - (y.val + n - x.val) ≡ y.val + n - (y.val + n - x.val) [MOD n] :=
      hgoal
    have hsubmod :
        y.val + n - (y.val + n - x.val) ≡
          y.val + n - (y.val + n - x.val) [MOD n] :=
      hmod
    have h :
        y.val + n - ((y.val + n - x.val) % n) ≡
          y.val + n - (y.val + n - x.val) [MOD n] := by
      exact Nat.ModEq.sub (by have := Nat.mod_lt (y.val + n - x.val) hn; omega)
        (by omega) Nat.ModEq.rfl hdist
    have hrewrite : y.val + (n - (y.val + n - x.val) % n) =
        y.val + n - ((y.val + n - x.val) % n) := by
      have := Nat.mod_lt (y.val + n - x.val) hn
      omega
    rw [hrewrite]
    rw [hleft] at h
    exact h
  · exact x.isLt

theorem mem_block_self {n r : Nat} (hn : 0 < n) (a : Fin n) (hr : 0 < r) :
    a ∈ block n hn a r := by
  simp [block]
  refine ⟨0, by simpa using hr, ?_⟩
  ext
  simp [Nat.mod_eq_of_lt a.isLt]

theorem mem_block_of_cwDist_lt {n r : Nat} (hn : 0 < n) {a x : Fin n}
    (h : cwDist a x < r) :
    x ∈ block n hn a r := by
  simp [block]
  refine ⟨cwDist a x, by simpa using h, ?_⟩
  ext
  exact add_cwDist_mod hn a x

theorem mem_block_of_cwDist_compl_lt {n r : Nat} (hn : 0 < n) {a x : Fin n}
    (h : n - cwDist x a < r) :
    x ∈ block n hn a r := by
  simp [block]
  refine ⟨n - cwDist x a, by simpa using h, ?_⟩
  ext
  exact sub_cwDist_mod hn x a

theorem mem_zero_block_iff_val_lt {n r : Nat} (hn : 0 < n) (hr : r ≤ n)
    (s : Fin n) :
    s ∈ block n hn ⟨0, hn⟩ r ↔ s.val < r := by
  constructor
  · intro hs
    simp [block] at hs
    rcases hs with ⟨t, ht, hst⟩
    have htlt : t < n := lt_of_lt_of_le ht hr
    have hmod : t % n = t := Nat.mod_eq_of_lt htlt
    have hsval : s.val = t := by
      simpa [hmod] using (congrArg Fin.val hst).symm
    omega
  · intro hs
    simp [block]
    refine ⟨s.val, hs, ?_⟩
    ext
    simp [Nat.mod_eq_of_lt s.isLt]

theorem mod_shift_succ_ne {n a t : Nat} (hn : 1 < n) :
    (a + t) % n ≠ (a + (t + 1)) % n := by
  intro h
  have hmod : a + t ≡ a + (t + 1) [MOD n] := by
    unfold Nat.ModEq
    simpa using h
  have hmod' : a + t + 0 ≡ a + t + 1 [MOD n] := by
    simpa [Nat.add_assoc] using hmod
  have h01 : 0 ≡ 1 [MOD n] :=
    Nat.ModEq.add_left_cancel' (a + t) hmod'
  unfold Nat.ModEq at h01
  have hzero : (0 : Nat) % n = 0 := by simp
  have hone : 1 % n = 1 := Nat.mod_eq_of_lt hn
  omega

theorem mod_sub_add_cancel {n v t : Nat} (_hn : 0 < n) (hv : v < n) (ht : t ≤ n) :
    (((v + n - t) % n + t) % n) = v := by
  apply Nat.mod_eq_of_modEq
  · have hbase : (v + n - t) % n ≡ v + n - t [MOD n] :=
      Nat.mod_modEq (v + n - t) n
    have hadd : (v + n - t) % n + t ≡ (v + n - t) + t [MOD n] :=
      Nat.ModEq.add_right t hbase
    have hrew : (v + n - t) + t = v + n := by omega
    have htarget : v + n ≡ v [MOD n] := by
      unfold Nat.ModEq
      rw [Nat.add_mod_right]
    rw [hrew] at hadd
    exact hadd.trans htarget
  · exact hv

theorem containsGeodesicTriple_mono {n : Nat} {S T : Finset (Fin n)}
    (hST : S ⊆ T) (hS : ContainsGeodesicTriple S) :
    ContainsGeodesicTriple T := by
  rcases hS with ⟨x, hxS, y, hyS, z, hzS, hxyz⟩
  exact ⟨x, hST hxS, y, hST hyS, z, hST hzS, hxyz⟩

theorem card_le_two_no_geodesicTriple {n : Nat} {S : Finset (Fin n)}
    (hS : S.card ≤ 2) : ¬ ContainsGeodesicTriple S := by
  intro h
  rcases h with ⟨x, hxS, y, hyS, z, hzS, hxyz⟩
  rcases hxyz with ⟨hxy, hyz, hzx, _⟩
  have hsubset : ({x, y, z} : Finset (Fin n)) ⊆ S := by
    intro a ha
    simp at ha
    rcases ha with rfl | rfl | rfl
    · exact hxS
    · exact hyS
    · exact hzS
  have hcard_le : ({x, y, z} : Finset (Fin n)).card ≤ S.card :=
    Finset.card_le_card hsubset
  have hcard3 : ({x, y, z} : Finset (Fin n)).card = 3 := by
    simp [hxy, hyz, hzx.symm]
  omega

theorem not_subset_pair_of_card_ge_three
    {α : Type*} [DecidableEq α] {S : Finset α} {x y : α}
    (hS : 3 ≤ S.card) :
    ¬ S ⊆ ({x, y} : Finset α) := by
  intro hsub
  have hcard : S.card ≤ ({x, y} : Finset α).card := Finset.card_le_card hsub
  have hpair : ({x, y} : Finset α).card ≤ 2 := Finset.card_le_two
  omega

theorem exists_mem_notMem_pair_of_card_ge_three
    {α : Type*} [DecidableEq α] {S : Finset α} {x y : α}
    (hS : 3 ≤ S.card) :
    ∃ z ∈ S, z ∉ ({x, y} : Finset α) := by
  simpa [Finset.not_subset] using
    not_subset_pair_of_card_ge_three (S := S) (x := x) (y := y) hS

theorem vertex_eqdist_midpoint_cw
    {n : Nat} (hn : 0 < n) {x y s : Fin n} (hxy : x ≠ y)
    (h : dist s x = dist s y) :
    cwDist x s = cwDist x y / 2 ∨
      cwDist x s = (cwDist x y + n) / 2 := by
  let t := cwDist x s
  let d := cwDist x y
  have htlt : t < n := Nat.mod_lt _ hn
  have hdlt : d < n := Nat.mod_lt _ hn
  have hd0 : 0 < d := by
    simpa [d] using cwDist_pos_of_ne hn hxy
  have hx0 :
      x = ⟨(x.val + 0) % n, Nat.mod_lt _ hn⟩ := by
    ext
    simp [Nat.mod_eq_of_lt x.isLt]
  have hs :
      s = ⟨(x.val + t) % n, Nat.mod_lt _ hn⟩ := by
    ext
    have hsval : (x.val + t) % n = s.val := by
      simpa [t] using (add_cwDist_mod hn x s)
    exact hsval.symm
  have hy :
      y = ⟨(x.val + d) % n, Nat.mod_lt _ hn⟩ := by
    ext
    have hyval : (x.val + d) % n = y.val := by
      simpa [d] using (add_cwDist_mod hn x y)
    exact hyval.symm
  have hleft : dist s x = min t (n - t) := by
    have hbase := dist_shift_zero_eq_min (n := n) (a := x.val) (t := t) hn htlt
    simpa [hs, Nat.mod_eq_of_lt x.isLt] using hbase
  have hright :
      dist s y =
        min (if t ≤ d then d - t else t - d)
          (n - (if t ≤ d then d - t else t - d)) := by
    have hbase :=
      dist_shift_eq_min_diff (n := n) (a := x.val) (t := t) (d := d) hn htlt hdlt
    simpa [hs, hy] using hbase
  have hnorm :
      min t (n - t) =
        min (if t ≤ d then d - t else t - d)
          (n - (if t ≤ d then d - t else t - d)) := by
    simpa [hleft, hright] using h
  simpa [t, d] using vertex_eqdist_midpoint_values hd0 hdlt htlt hnorm

theorem vertex_pair_separated_of_card_ge_three
    {n : Nat} (hn : 0 < n) {S : Finset (Fin n)} (hS : 3 ≤ S.card)
    {x y : Fin n} (hxy : x ≠ y) :
    ResolverSystem.Separates (coordMixedSystem n hn) S
      (ResolverSystem.MixedObj.vertex x) (ResolverSystem.MixedObj.vertex y) := by
  classical
  let d := cwDist x y
  let m1 : Fin n := ⟨(x.val + d / 2) % n, Nat.mod_lt _ hn⟩
  let m2 : Fin n := ⟨(x.val + (d + n) / 2) % n, Nat.mod_lt _ hn⟩
  rcases exists_mem_notMem_pair_of_card_ge_three
      (S := S) (x := m1) (y := m2) hS with
    ⟨s, hsS, hsnot⟩
  refine ⟨s, hsS, ?_⟩
  change dist s x ≠ dist s y
  intro hdist
  have hmid := vertex_eqdist_midpoint_cw hn (x := x) (y := y) (s := s) hxy hdist
  have hsval := add_cwDist_mod hn x s
  have hmem : s ∈ ({m1, m2} : Finset (Fin n)) := by
    rcases hmid with hmid | hmid
    · have hsm : s = m1 := by
        ext
        change s.val = (x.val + d / 2) % n
        rw [← hsval, hmid]
      simp [hsm]
    · have hsm : s = m2 := by
        ext
        change s.val = (x.val + (d + n) / 2) % n
        rw [← hsval, hmid]
      simp [hsm]
  exact hsnot hmem

def doubleVertex {n : Nat} (_hn : 0 < n) (s : Fin n) : Fin (2 * n) :=
  ⟨2 * s.val, by omega⟩

def edgeMidpoint {n : Nat} (_hn : 0 < n) (e : Fin n) : Fin (2 * n) :=
  ⟨2 * e.val + 1, by omega⟩

theorem doubleVertex_injective {n : Nat} (hn : 0 < n) :
    Function.Injective (doubleVertex hn) := by
  intro x y h
  ext
  have hval := congrArg Fin.val h
  change 2 * x.val = 2 * y.val at hval
  omega

theorem edgeMidpoint_injective {n : Nat} (hn : 0 < n) :
    Function.Injective (edgeMidpoint hn) := by
  intro x y h
  ext
  have hval := congrArg Fin.val h
  change 2 * x.val + 1 = 2 * y.val + 1 at hval
  omega

theorem edgeDist_shift_zero_eq_min_pred {n a t : Nat} (hn : 0 < n) (_hn2 : 1 < n)
    (ht : t < n) :
    edgeDist hn ⟨(a + t) % n, Nat.mod_lt _ hn⟩
      ⟨(a + 0) % n, Nat.mod_lt _ hn⟩ = min (t - 1) (n - t) := by
  have hnext : (((a + 0) % n + 1) % n) = (a + 1) % n := by
    rw [Nat.mod_add_mod]
  have hnextFin :
      ⟨(((a + 0) % n + 1) % n), Nat.mod_lt _ hn⟩ =
        (⟨(a + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) := by
    ext
    exact hnext
  have h0 :
      dist (n := n) ⟨(a + t) % n, Nat.mod_lt _ hn⟩
        ⟨(a + 0) % n, Nat.mod_lt _ hn⟩ = min t (n - t) :=
    dist_shift_zero_eq_min (n := n) (a := a) (t := t) hn ht
  have h1 :
      dist (n := n) ⟨(a + t) % n, Nat.mod_lt _ hn⟩
        ⟨(a + 1) % n, Nat.mod_lt _ hn⟩ =
          min (if t ≤ 1 then 1 - t else t - 1)
            (n - (if t ≤ 1 then 1 - t else t - 1)) :=
    dist_shift_eq_min_diff (n := n) (a := a) (t := t) (d := 1) hn ht (by omega)
  change min
      (dist (n := n) ⟨(a + t) % n, Nat.mod_lt _ hn⟩
        ⟨(a + 0) % n, Nat.mod_lt _ hn⟩)
      (dist (n := n) ⟨(a + t) % n, Nat.mod_lt _ hn⟩
        ⟨(((a + 0) % n + 1) % n), Nat.mod_lt _ hn⟩) = min (t - 1) (n - t)
  rw [hnextFin, h0, h1]
  by_cases ht0 : t = 0
  · subst t
    simp
  · by_cases ht1 : t = 1
    · subst t
      simp
    · have ht1not : ¬ t ≤ 1 := by omega
      simp [ht1not]
      apply le_antisymm
      · apply le_min
        · exact le_trans (min_le_right _ _) (min_le_left _ _)
        · exact min_le_left _ _
      · apply le_min
        · exact min_le_right (t - 1) (n - t)
        · apply le_min
          · exact min_le_left (t - 1) (n - t)
          · exact le_trans (min_le_right (t - 1) (n - t)) (by omega)

theorem edgeDist_eq_min_cw_from_start {n : Nat} (hn : 0 < n) (hn2 : 1 < n)
    (s e : Fin n) :
    edgeDist hn s e = min (cwDist e s - 1) (n - cwDist e s) := by
  let t := cwDist e s
  have ht : t < n := Nat.mod_lt _ hn
  have hs : s = ⟨(e.val + t) % n, Nat.mod_lt _ hn⟩ := by
    ext
    have hsval : (e.val + t) % n = s.val := by
      simpa [t] using add_cwDist_mod hn e s
    exact hsval.symm
  have hbase := edgeDist_shift_zero_eq_min_pred (n := n) (a := e.val) (t := t) hn hn2 ht
  calc
    edgeDist hn s e =
        edgeDist hn ⟨(e.val + t) % n, Nat.mod_lt _ hn⟩ e := by rw [hs]
    _ = min (t - 1) (n - t) := by
        simpa [Nat.mod_eq_of_lt e.isLt] using hbase
    _ = min (cwDist e s - 1) (n - cwDist e s) := by rfl

theorem dist_double_shift_mid_eq {n a t : Nat} (hn : 0 < n) (ht : t < n) :
    dist (n := 2 * n) ⟨(2 * a + 2 * t) % (2 * n), Nat.mod_lt _ (by omega)⟩
      ⟨(2 * a + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ =
        2 * min (t - 1) (n - t) + 1 := by
  have ht2 : 2 * t < 2 * n := by omega
  have hbase :=
    dist_shift_eq_min_diff (n := 2 * n) (a := 2 * a) (t := 2 * t) (d := 1)
      (by omega : 0 < 2 * n) ht2 (by omega : 1 < 2 * n)
  have hbase' :
      dist (n := 2 * n) ⟨(2 * a + 2 * t) % (2 * n), Nat.mod_lt _ (by omega)⟩
        ⟨(2 * a + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ =
          min (if 2 * t ≤ 1 then 1 - 2 * t else 2 * t - 1)
            (2 * n - (if 2 * t ≤ 1 then 1 - 2 * t else 2 * t - 1)) := by
    simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbase
  rw [hbase']
  by_cases ht0 : t = 0
  · subst t
    simp
    omega
  · have hnot : ¬ 2 * t ≤ 1 := by omega
    simp [hnot]
    have hrew1 : 2 * t - 1 = 2 * (t - 1) + 1 := by omega
    have hrew2 : 2 * n - (2 * t - 1) = 2 * (n - t) + 1 := by omega
    rw [hrew2, hrew1]
    by_cases hle : t - 1 ≤ n - t
    · have hmin : min (t - 1) (n - t) = t - 1 := min_eq_left hle
      have hmin2 :
          min (2 * (t - 1) + 1) (2 * (n - t) + 1) =
            2 * (t - 1) + 1 := by
        exact min_eq_left (by omega)
      rw [hmin, hmin2]
    · have hle' : n - t ≤ t - 1 := le_of_not_ge hle
      have hmin : min (t - 1) (n - t) = n - t := min_eq_right hle'
      have hmin2 :
          min (2 * (t - 1) + 1) (2 * (n - t) + 1) =
            2 * (n - t) + 1 := by
        exact min_eq_right (by omega)
      rw [hmin, hmin2]

theorem doubleVertex_shift_val {n : Nat} (_hn : 0 < n) {a t : Nat} (_ht : t < n) :
    (2 * ((a + t) % n)) = (2 * a + 2 * t) % (2 * n) := by
  have hrew : 2 * a + 2 * t = 2 * (a + t) := by omega
  rw [hrew, Nat.mul_mod_mul_left]

theorem dist_double_edgeMid_eq {n : Nat} (hn : 0 < n) (hn2 : 1 < n)
    (s e : Fin n) :
    dist (n := 2 * n) (doubleVertex hn s) (edgeMidpoint hn e) =
      2 * edgeDist hn s e + 1 := by
  let t := cwDist e s
  have ht : t < n := Nat.mod_lt _ hn
  have hsval : s.val = (e.val + t) % n := by
    have hsval' : (e.val + t) % n = s.val := by
      simpa [t] using add_cwDist_mod hn e s
    exact hsval'.symm
  have hdouble :
      doubleVertex hn s = ⟨(2 * e.val + 2 * t) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
    ext
    change 2 * s.val = (2 * e.val + 2 * t) % (2 * n)
    rw [hsval]
    exact doubleVertex_shift_val hn ht
  have hmid :
      edgeMidpoint hn e = ⟨(2 * e.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
    ext
    change 2 * e.val + 1 = (2 * e.val + 1) % (2 * n)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hdist := dist_double_shift_mid_eq (n := n) (a := e.val) (t := t) hn ht
  have hedge := edgeDist_eq_min_cw_from_start hn hn2 s e
  rw [hdouble, hmid]
  rw [hdist, hedge]

theorem edge_pair_separated_of_card_ge_three
    {n : Nat} (hn : 0 < n) (hn2 : 1 < n)
    {S : Finset (Fin n)} (hS : 3 ≤ S.card) {x y : Fin n} (hxy : x ≠ y) :
    ResolverSystem.Separates (coordMixedSystem n hn) S
      (ResolverSystem.MixedObj.edge x) (ResolverSystem.MixedObj.edge y) := by
  classical
  let S2 : Finset (Fin (2 * n)) := S.image (doubleVertex hn)
  have hcard : 3 ≤ S2.card := by
    rw [Finset.card_image_of_injective S (doubleVertex_injective hn)]
    exact hS
  have hmidNe : edgeMidpoint hn x ≠ edgeMidpoint hn y := by
    intro h
    exact hxy (edgeMidpoint_injective hn h)
  rcases vertex_pair_separated_of_card_ge_three (n := 2 * n) (by omega : 0 < 2 * n)
      (S := S2) hcard hmidNe with
    ⟨u, huS, hudist⟩
  simp [S2] at huS
  rcases huS with ⟨s, hsS, rfl⟩
  refine ⟨s, hsS, ?_⟩
  change edgeDist hn s x ≠ edgeDist hn s y
  intro hedge
  have hdoubled :
      dist (n := 2 * n) (doubleVertex hn s) (edgeMidpoint hn x) =
        dist (n := 2 * n) (doubleVertex hn s) (edgeMidpoint hn y) := by
    rw [dist_double_edgeMid_eq hn hn2 s x, dist_double_edgeMid_eq hn hn2 s y, hedge]
  exact hudist hdoubled

theorem cwDist_shift_diff {n a d t : Nat} (hn : 0 < n) (hd : d < n) (ht : t < n) :
    cwDist (n := n) ⟨(a + d) % n, Nat.mod_lt _ hn⟩
      ⟨(a + t) % n, Nat.mod_lt _ hn⟩ =
        if d ≤ t then t - d else n - (d - t) := by
  by_cases hdt : d ≤ t
  · simp [hdt]
    exact cwDist_shift_of_le (n := n) (a := a) (t := d) (j := t) hn hdt ht
  · have htd : t < d := lt_of_not_ge hdt
    simp [hdt]
    exact cwDist_shift_rev_of_lt (n := n) (a := a) (t := t) (j := d) hn htd hd

theorem vertex_edge_eqdist_values {n d t : Nat}
    (hd0 : 0 < d) (hdn : d + 1 < n) (ht : t < n)
    (h : min t (n - t) =
      min ((if d ≤ t then t - d else n - (d - t)) - 1)
        (n - (if d ≤ t then t - d else n - (d - t)))) :
    t = d / 2 ∨ t = (d + n + 1) / 2 := by
  by_cases hdt : d ≤ t
  · simp [hdt] at h
    by_cases hL : t ≤ n - t
    · have hLs : min t (n - t) = t := min_eq_left hL
      by_cases hR : t - d - 1 ≤ n - (t - d)
      · have hRs : min (t - d - 1) (n - (t - d)) = t - d - 1 :=
          min_eq_left hR
        have heq : t = t - d - 1 := by simpa [hLs, hRs] using h
        omega
      · have hRs : min (t - d - 1) (n - (t - d)) = n - (t - d) :=
          min_eq_right (le_of_not_ge hR)
        have heq : t = n - (t - d) := by simpa [hLs, hRs] using h
        right
        omega
    · have hLs : min t (n - t) = n - t := min_eq_right (le_of_not_ge hL)
      by_cases hR : t - d - 1 ≤ n - (t - d)
      · have hRs : min (t - d - 1) (n - (t - d)) = t - d - 1 :=
          min_eq_left hR
        have heq : n - t = t - d - 1 := by simpa [hLs, hRs] using h
        right
        omega
      · have hRs : min (t - d - 1) (n - (t - d)) = n - (t - d) :=
          min_eq_right (le_of_not_ge hR)
        have heq : n - t = n - (t - d) := by simpa [hLs, hRs] using h
        omega
  · have htd : t < d := lt_of_not_ge hdt
    simp [hdt] at h
    by_cases hL : t ≤ n - t
    · have hLs : min t (n - t) = t := min_eq_left hL
      by_cases hR : n - (d - t) - 1 ≤ n - (n - (d - t))
      · have hRs :
            min (n - (d - t) - 1) (n - (n - (d - t))) =
              n - (d - t) - 1 := min_eq_left hR
        have heq : t = n - (d - t) - 1 := by simpa [hLs, hRs] using h
        right
        omega
      · have hRs :
            min (n - (d - t) - 1) (n - (n - (d - t))) =
              n - (n - (d - t)) := min_eq_right (le_of_not_ge hR)
        have heq : t = n - (n - (d - t)) := by simpa [hLs, hRs] using h
        left
        omega
    · have hLs : min t (n - t) = n - t := min_eq_right (le_of_not_ge hL)
      by_cases hR : n - (d - t) - 1 ≤ n - (n - (d - t))
      · have hRs :
            min (n - (d - t) - 1) (n - (n - (d - t))) =
              n - (d - t) - 1 := min_eq_left hR
        have heq : n - t = n - (d - t) - 1 := by simpa [hLs, hRs] using h
        omega
      · have hRs :
            min (n - (d - t) - 1) (n - (n - (d - t))) =
              n - (n - (d - t)) := min_eq_right (le_of_not_ge hR)
        have heq : n - t = n - (n - (d - t)) := by simpa [hLs, hRs] using h
        omega

theorem vertex_edge_eqdist_cw {n : Nat} (hn : 0 < n) (hn2 : 1 < n)
    {v e s : Fin n} (hve : v ≠ e)
    (hprev : e ≠ ⟨(v.val + (n - 1)) % n, Nat.mod_lt _ hn⟩)
    (h : dist s v = edgeDist hn s e) :
    cwDist v s = cwDist v e / 2 ∨
      cwDist v s = (cwDist v e + n + 1) / 2 := by
  let t := cwDist v s
  let d := cwDist v e
  have ht : t < n := Nat.mod_lt _ hn
  have hd : d < n := Nat.mod_lt _ hn
  have hd0 : 0 < d := by simpa [d] using cwDist_pos_of_ne hn hve
  have hdn : d + 1 < n := by
    by_contra hnot
    have hdlast : d = n - 1 := by omega
    apply hprev
    ext
    have hadd := add_cwDist_mod hn v e
    symm
    simpa [d, hdlast] using hadd
  have hs : s = ⟨(v.val + t) % n, Nat.mod_lt _ hn⟩ := by
    ext
    have hsval : (v.val + t) % n = s.val := by
      simpa [t] using add_cwDist_mod hn v s
    exact hsval.symm
  have he : e = ⟨(v.val + d) % n, Nat.mod_lt _ hn⟩ := by
    ext
    have heval : (v.val + d) % n = e.val := by
      simpa [d] using add_cwDist_mod hn v e
    exact heval.symm
  have hleft : dist s v = min t (n - t) := by
    have hbase := dist_shift_zero_eq_min (n := n) (a := v.val) (t := t) hn ht
    simpa [hs, Nat.mod_eq_of_lt v.isLt] using hbase
  have hq : cwDist e s = if d ≤ t then t - d else n - (d - t) := by
    rw [hs, he]
    exact cwDist_shift_diff (n := n) (a := v.val) (d := d) (t := t) hn hd ht
  have hright : edgeDist hn s e =
      min ((if d ≤ t then t - d else n - (d - t)) - 1)
        (n - (if d ≤ t then t - d else n - (d - t))) := by
    rw [edgeDist_eq_min_cw_from_start hn hn2 s e, hq]
  have hnorm : min t (n - t) =
      min ((if d ≤ t then t - d else n - (d - t)) - 1)
        (n - (if d ≤ t then t - d else n - (d - t))) := by
    simpa [hleft, hright] using h
  simpa [t, d] using vertex_edge_eqdist_values hd0 hdn ht hnorm

theorem vertex_edge_nonincident_separated_of_card_ge_three
    {n : Nat} (hn : 0 < n) (hn2 : 1 < n)
    {S : Finset (Fin n)} (hS : 3 ≤ S.card) {v e : Fin n}
    (hve : v ≠ e)
    (hprev : e ≠ ⟨(v.val + (n - 1)) % n, Nat.mod_lt _ hn⟩) :
    ResolverSystem.Separates (coordMixedSystem n hn) S
      (ResolverSystem.MixedObj.vertex v) (ResolverSystem.MixedObj.edge e) := by
  classical
  let d := cwDist v e
  let m1 : Fin n := ⟨(v.val + d / 2) % n, Nat.mod_lt _ hn⟩
  let m2 : Fin n := ⟨(v.val + (d + n + 1) / 2) % n, Nat.mod_lt _ hn⟩
  rcases exists_mem_notMem_pair_of_card_ge_three
      (S := S) (x := m1) (y := m2) hS with
    ⟨s, hsS, hsnot⟩
  refine ⟨s, hsS, ?_⟩
  change dist s v ≠ edgeDist hn s e
  intro hdist
  have hmid := vertex_edge_eqdist_cw hn hn2 (v := v) (e := e) (s := s)
    hve hprev hdist
  have hsval := add_cwDist_mod hn v s
  have hmem : s ∈ ({m1, m2} : Finset (Fin n)) := by
    rcases hmid with hmid | hmid
    · have hsm : s = m1 := by
        ext
        change s.val = (v.val + d / 2) % n
        rw [← hsval, hmid]
      simp [hsm]
    · have hsm : s = m2 := by
        ext
        change s.val = (v.val + (d + n + 1) / 2) % n
        rw [← hsval, hmid]
      simp [hsm]
  exact hsnot hmem

theorem singleton_not_mixedResolving_of_pos
    {n : Nat} (hn : 0 < n) (x : Fin n) :
    ¬ (coordMixedSystem n hn).Resolving ({x} : Finset (Fin n)) := by
  intro hres
  have hneq :
      ResolverSystem.MixedObj.vertex x ≠ ResolverSystem.MixedObj.edge x := by
    simp
  rcases hres (ResolverSystem.MixedObj.vertex x)
      (ResolverSystem.MixedObj.edge x) hneq with ⟨s, hs, hdist⟩
  have hsx : s = x := by
    simpa using hs
  subst s
  simp [coordMixedSystem, ResolverSystem.mixedSystem, dist_self, edgeDist_self] at hdist

theorem singleton_not_mixedResolving
    {n : Nat} (hn : 3 ≤ n) (x : Fin n) :
    ¬ (coordMixedSystem n (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn)).Resolving
      ({x} : Finset (Fin n)) := by
  exact singleton_not_mixedResolving_of_pos
    (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn) x

theorem odd_zero_block_not_mixedResolving
    {k : Nat} (hk : 1 ≤ k) {S : Finset (Fin (2 * k + 1))}
    (hS : S ⊆ block (2 * k + 1) (odd_len_pos k) ⟨0, odd_len_pos k⟩ (k + 1)) :
    ¬ ((coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S) := by
  intro hres
  let v : ResolverSystem.MixedObj (Fin (2 * k + 1)) (Fin (2 * k + 1)) :=
    ResolverSystem.MixedObj.vertex ⟨k, by omega⟩
  let e : ResolverSystem.MixedObj (Fin (2 * k + 1)) (Fin (2 * k + 1)) :=
    ResolverSystem.MixedObj.edge ⟨k, by omega⟩
  have hneq : v ≠ e := by simp [v, e]
  rcases hres v e hneq with ⟨s, hsS, hdist⟩
  have hsBlock := hS hsS
  simp [block] at hsBlock
  rcases hsBlock with ⟨t, htRange, _hsEq⟩
  have ht : t < k + 1 := by simpa using htRange
  subst s
  have hmodt : t % (2 * k + 1) = t := Nat.mod_eq_of_lt (by omega)
  have hmodkp1 : (k + 1) % (2 * k + 1) = k + 1 := Nat.mod_eq_of_lt (by omega)
  simp [coordMixedSystem, ResolverSystem.mixedSystem, v, e, edgeDist, hmodt, hmodkp1] at hdist
  exact (not_lt_of_ge (odd_endpoint_le_next (k := k) (t := t) hk ht)) hdist

theorem odd_zero_boundary_eq_of_mem_block
    {k : Nat} (hk : 1 ≤ k) {s : Fin (2 * k + 1)}
    (hs : s ∈ block (2 * k + 1) (odd_len_pos k) ⟨0, odd_len_pos k⟩ (k + 1)) :
    (coordMixedSystem (2 * k + 1) (odd_len_pos k)).dist s
        (ResolverSystem.MixedObj.vertex ⟨k, by omega⟩) =
      (coordMixedSystem (2 * k + 1) (odd_len_pos k)).dist s
        (ResolverSystem.MixedObj.edge ⟨k, by omega⟩) := by
  rcases s with ⟨t, htN⟩
  have ht : t < k + 1 := by
    exact (mem_zero_block_iff_val_lt (odd_len_pos k) (by omega)
      ⟨t, htN⟩).mp hs
  have hmodkp1 : (k + 1) % (2 * k + 1) = k + 1 := Nat.mod_eq_of_lt (by omega)
  change
    dist (n := 2 * k + 1) ⟨t, htN⟩ ⟨k, by omega⟩ =
      edgeDist (odd_len_pos k) ⟨t, htN⟩ ⟨k, by omega⟩
  unfold edgeDist
  simp [hmodkp1]
  exact odd_endpoint_le_next (k := k) (t := t) hk ht

theorem odd_zero_boundary_ne_of_not_mem_block
    {k : Nat} (hk : 1 ≤ k) {s : Fin (2 * k + 1)}
    (hs : s ∉ block (2 * k + 1) (odd_len_pos k) ⟨0, odd_len_pos k⟩ (k + 1)) :
    (coordMixedSystem (2 * k + 1) (odd_len_pos k)).dist s
        (ResolverSystem.MixedObj.vertex ⟨k, by omega⟩) ≠
      (coordMixedSystem (2 * k + 1) (odd_len_pos k)).dist s
        (ResolverSystem.MixedObj.edge ⟨k, by omega⟩) := by
  rcases s with ⟨t, htN⟩
  have htge : k + 1 ≤ t := by
    apply le_of_not_gt
    intro ht
    exact hs ((mem_zero_block_iff_val_lt (odd_len_pos k) (by omega)
      ⟨t, htN⟩).mpr ht)
  have hleft :
      dist (n := 2 * k + 1) ⟨t, htN⟩ ⟨k, by omega⟩ = t - k := by
    rw [dist_comm]
    exact dist_mk_of_le_of_two_mul_sub_le (n := 2 * k + 1) (i := k) (j := t)
      (by omega) htN (by omega)
  have hright :
      dist (n := 2 * k + 1) ⟨t, htN⟩ ⟨k + 1, by omega⟩ = t - (k + 1) := by
    rw [dist_comm]
    exact dist_mk_of_le_of_two_mul_sub_le (n := 2 * k + 1) (i := k + 1) (j := t)
      htge htN (by omega)
  have hmodkp1 : (k + 1) % (2 * k + 1) = k + 1 := Nat.mod_eq_of_lt (by omega)
  change
    dist (n := 2 * k + 1) ⟨t, htN⟩ ⟨k, by omega⟩ ≠
      edgeDist (odd_len_pos k) ⟨t, htN⟩ ⟨k, by omega⟩
  unfold edgeDist
  simp [hmodkp1, hleft, hright]
  omega

theorem odd_shift_boundary_ne_of_not_mem_block
    {k : Nat} (_hk : 1 ≤ k) {a s : Fin (2 * k + 1)}
    (hs : s ∉ block (2 * k + 1) (odd_len_pos k) a (k + 1)) :
    (coordMixedSystem (2 * k + 1) (odd_len_pos k)).dist s
        (ResolverSystem.MixedObj.vertex
          ⟨(a.val + k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩) ≠
      (coordMixedSystem (2 * k + 1) (odd_len_pos k)).dist s
        (ResolverSystem.MixedObj.edge
          ⟨(a.val + k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩) := by
  let t := cwDist a s
  have htlt : t < 2 * k + 1 := Nat.mod_lt _ (odd_len_pos k)
  have htge : k + 1 ≤ t := by
    apply le_of_not_gt
    intro ht
    exact hs (mem_block_of_cwDist_lt (odd_len_pos k) (a := a) (x := s)
      (by simpa [t] using ht))
  have hsval : s.val = (a.val + t) % (2 * k + 1) := by
    simpa [t] using (add_cwDist_mod (odd_len_pos k) a s).symm
  have hleft :
      dist (n := 2 * k + 1) s
        ⟨(a.val + k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ = t - k := by
    rw [dist_comm]
    rw [show s = ⟨(a.val + t) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ by
      ext
      exact hsval]
    exact dist_shift_of_le_of_two_mul_sub_le (n := 2 * k + 1) (a := a.val) (t := k)
      (j := t) (odd_len_pos k) (by omega) (by omega) (by omega)
  have hright :
      dist (n := 2 * k + 1) s
        ⟨(a.val + (k + 1)) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ =
          t - (k + 1) := by
    rw [dist_comm]
    rw [show s = ⟨(a.val + t) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ by
      ext
      exact hsval]
    exact dist_shift_of_le_of_two_mul_sub_le (n := 2 * k + 1) (a := a.val)
      (t := k + 1) (j := t) (odd_len_pos k) (by omega) (by omega) (by omega)
  have hnext :
      (((a.val + k) % (2 * k + 1) + 1) % (2 * k + 1)) =
        (a.val + (k + 1)) % (2 * k + 1) := by
    rw [Nat.mod_add_mod]
    congr 1
  change
    dist (n := 2 * k + 1) s
        ⟨(a.val + k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ ≠
      edgeDist (odd_len_pos k) s
        ⟨(a.val + k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩
  unfold edgeDist
  simp [hnext, hleft, hright]
  omega

theorem even_zero_block_not_mixedResolving
    {k : Nat} (hk : 2 ≤ k) {S : Finset (Fin (2 * k))}
    (hS : S ⊆ block (2 * k) (even_len_pos hk) ⟨0, even_len_pos hk⟩ k) :
    ¬ ((coordMixedSystem (2 * k) (even_len_pos hk)).Resolving S) := by
  intro hres
  let v : ResolverSystem.MixedObj (Fin (2 * k)) (Fin (2 * k)) :=
    ResolverSystem.MixedObj.vertex ⟨k - 1, by omega⟩
  let e : ResolverSystem.MixedObj (Fin (2 * k)) (Fin (2 * k)) :=
    ResolverSystem.MixedObj.edge ⟨k - 1, by omega⟩
  have hneq : v ≠ e := by simp [v, e]
  rcases hres v e hneq with ⟨s, hsS, hdist⟩
  have hsBlock := hS hsS
  simp [block] at hsBlock
  rcases hsBlock with ⟨t, htRange, _hsEq⟩
  have ht : t < k := by simpa using htRange
  subst s
  have hmodt : t % (2 * k) = t := Nat.mod_eq_of_lt (by omega)
  have hprevsucc : k - 1 + 1 = k := by omega
  have hmodk : k % (2 * k) = k := Nat.mod_eq_of_lt (by omega)
  simp [coordMixedSystem, ResolverSystem.mixedSystem, v, e, edgeDist, hmodt, hprevsucc, hmodk]
    at hdist
  exact (not_lt_of_ge (even_endpoint_le_next (k := k) (t := t) hk ht)) hdist

theorem even_shift_boundary_ne_of_not_mem_block
    {k : Nat} (hk : 2 ≤ k) {a s : Fin (2 * k)}
    (hs : s ∉ block (2 * k) (even_len_pos hk) a k) :
    (coordMixedSystem (2 * k) (even_len_pos hk)).dist s
        (ResolverSystem.MixedObj.vertex
          ⟨(a.val + (k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩) ≠
      (coordMixedSystem (2 * k) (even_len_pos hk)).dist s
        (ResolverSystem.MixedObj.edge
          ⟨(a.val + (k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩) := by
  let t := cwDist a s
  have htlt : t < 2 * k := Nat.mod_lt _ (even_len_pos hk)
  have htge : k ≤ t := by
    apply le_of_not_gt
    intro ht
    exact hs (mem_block_of_cwDist_lt (even_len_pos hk) (a := a) (x := s)
      (by simpa [t] using ht))
  have hsval : s.val = (a.val + t) % (2 * k) := by
    simpa [t] using (add_cwDist_mod (even_len_pos hk) a s).symm
  have hleft :
      dist (n := 2 * k) s
        ⟨(a.val + (k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ =
          t - (k - 1) := by
    rw [dist_comm]
    rw [show s = ⟨(a.val + t) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ by
      ext
      exact hsval]
    exact dist_shift_of_le_of_two_mul_sub_le (n := 2 * k) (a := a.val)
      (t := k - 1) (j := t) (even_len_pos hk) (by omega) (by omega) (by omega)
  have hright :
      dist (n := 2 * k) s
        ⟨(a.val + k) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ =
          t - k := by
    rw [dist_comm]
    rw [show s = ⟨(a.val + t) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ by
      ext
      exact hsval]
    exact dist_shift_of_le_of_two_mul_sub_le (n := 2 * k) (a := a.val)
      (t := k) (j := t) (even_len_pos hk) (by omega) (by omega) (by omega)
  have hnext :
      (((a.val + (k - 1)) % (2 * k) + 1) % (2 * k)) =
        (a.val + k) % (2 * k) := by
    rw [Nat.mod_add_mod]
    congr 1
    omega
  change
    dist (n := 2 * k) s
        ⟨(a.val + (k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ ≠
      edgeDist (even_len_pos hk) s
        ⟨(a.val + (k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
  unfold edgeDist
  simp [hnext, hleft, hright]
  omega

theorem odd_not_inSomeBlock_separates_boundary
    {k : Nat} (hk : 1 ≤ k) {S : Finset (Fin (2 * k + 1))}
    (hS : ¬ InSomeBlock (odd_len_pos k) (k + 1) S)
    (a : Fin (2 * k + 1)) :
    ResolverSystem.Separates (coordMixedSystem (2 * k + 1) (odd_len_pos k)) S
      (ResolverSystem.MixedObj.vertex
        ⟨(a.val + k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩)
      (ResolverSystem.MixedObj.edge
        ⟨(a.val + k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩) := by
  classical
  have hnotSub : ¬ S ⊆ block (2 * k + 1) (odd_len_pos k) a (k + 1) := by
    intro hsub
    exact hS ⟨a, hsub⟩
  rw [Finset.not_subset] at hnotSub
  rcases hnotSub with ⟨s, hsS, hsBlock⟩
  exact ⟨s, hsS, odd_shift_boundary_ne_of_not_mem_block (k := k) hk hsBlock⟩

theorem even_not_inSomeBlock_separates_boundary
    {k : Nat} (hk : 2 ≤ k) {S : Finset (Fin (2 * k))}
    (hS : ¬ InSomeBlock (even_len_pos hk) k S)
    (a : Fin (2 * k)) :
    ResolverSystem.Separates (coordMixedSystem (2 * k) (even_len_pos hk)) S
      (ResolverSystem.MixedObj.vertex
        ⟨(a.val + (k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩)
      (ResolverSystem.MixedObj.edge
        ⟨(a.val + (k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩) := by
  classical
  have hnotSub : ¬ S ⊆ block (2 * k) (even_len_pos hk) a k := by
    intro hsub
    exact hS ⟨a, hsub⟩
  rw [Finset.not_subset] at hnotSub
  rcases hnotSub with ⟨s, hsS, hsBlock⟩
  exact ⟨s, hsS, even_shift_boundary_ne_of_not_mem_block (k := k) hk hsBlock⟩

theorem odd_not_inSomeBlock_separates_left_incident
    {k : Nat} (hk : 1 ≤ k) {S : Finset (Fin (2 * k + 1))}
    (hS : ¬ InSomeBlock (odd_len_pos k) (k + 1) S)
    (v : Fin (2 * k + 1)) :
    ResolverSystem.Separates (coordMixedSystem (2 * k + 1) (odd_len_pos k)) S
      (ResolverSystem.MixedObj.vertex v)
      (ResolverSystem.MixedObj.edge v) := by
  let a : Fin (2 * k + 1) :=
    ⟨(v.val + (2 * k + 1) - k) % (2 * k + 1),
      Nat.mod_lt _ (odd_len_pos k)⟩
  have htarget :
      ⟨(a.val + k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ = v := by
    ext
    exact mod_sub_add_cancel (odd_len_pos k) v.isLt (by omega)
  convert odd_not_inSomeBlock_separates_boundary (k := k) hk hS a using 1 <;>
    simp [htarget]

theorem even_not_inSomeBlock_separates_left_incident
    {k : Nat} (hk : 2 ≤ k) {S : Finset (Fin (2 * k))}
    (hS : ¬ InSomeBlock (even_len_pos hk) k S)
    (v : Fin (2 * k)) :
    ResolverSystem.Separates (coordMixedSystem (2 * k) (even_len_pos hk)) S
      (ResolverSystem.MixedObj.vertex v)
      (ResolverSystem.MixedObj.edge v) := by
  let a : Fin (2 * k) :=
    ⟨(v.val + (2 * k) - (k - 1)) % (2 * k),
      Nat.mod_lt _ (even_len_pos hk)⟩
  have htarget :
      ⟨(a.val + (k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ = v := by
    ext
    exact mod_sub_add_cancel (even_len_pos hk) v.isLt (by omega)
  convert even_not_inSomeBlock_separates_boundary (k := k) hk hS a using 1 <;>
    simp [htarget]

theorem odd_shift_prev_boundary_ne_of_not_mem_block
    {k : Nat} (_hk : 1 ≤ k) {a s : Fin (2 * k + 1)}
    (hs : s ∉ block (2 * k + 1) (odd_len_pos k) a (k + 1)) :
    (coordMixedSystem (2 * k + 1) (odd_len_pos k)).dist s
        (ResolverSystem.MixedObj.vertex a) ≠
      (coordMixedSystem (2 * k + 1) (odd_len_pos k)).dist s
        (ResolverSystem.MixedObj.edge
          ⟨(a.val + (2 * k)) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩) := by
  let t := cwDist a s
  have htlt : t < 2 * k + 1 := Nat.mod_lt _ (odd_len_pos k)
  have htge : k + 1 ≤ t := by
    apply le_of_not_gt
    intro ht
    exact hs (mem_block_of_cwDist_lt (odd_len_pos k) (a := a) (x := s)
      (by simpa [t] using ht))
  have hsval : s.val = (a.val + t) % (2 * k + 1) := by
    simpa [t] using (add_cwDist_mod (odd_len_pos k) a s).symm
  have hvertex :
      dist (n := 2 * k + 1) s a = 2 * k + 1 - t := by
    have hazero :
        ⟨a.val % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ = a := by
      ext
      simp [Nat.mod_eq_of_lt a.isLt]
    have hsfin :
        s = ⟨(a.val + t) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ := by
      ext
      exact hsval
    have hcalc :
        dist (n := 2 * k + 1)
          ⟨(a.val + t) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩
          ⟨a.val % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ =
            2 * k + 1 - t := by
      unfold dist
      have hrev :
          cwDist (n := 2 * k + 1)
            ⟨(a.val + t) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩
            ⟨a.val % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ =
              2 * k + 1 - t := by
        simpa using
          cwDist_shift_rev_of_lt (n := 2 * k + 1) (a := a.val) (t := 0) (j := t)
            (odd_len_pos k) (by omega) htlt
      have hfwd :
          cwDist (n := 2 * k + 1)
            ⟨a.val % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩
            ⟨(a.val + t) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ = t := by
        simpa using
          cwDist_shift_of_le (n := 2 * k + 1) (a := a.val) (t := 0) (j := t)
            (odd_len_pos k) (by omega) htlt
      rw [hrev, hfwd]
      exact min_eq_left (by omega)
    simpa [hsfin, hazero] using hcalc
  have hprev :
      dist (n := 2 * k + 1) s
        ⟨(a.val + (2 * k)) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ =
          2 * k - t := by
    rw [show s = ⟨(a.val + t) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ by
      ext
      exact hsval]
    exact dist_shift_of_le_of_two_mul_sub_le (n := 2 * k + 1) (a := a.val)
      (t := t) (j := 2 * k) (odd_len_pos k) (by omega) (by omega) (by omega)
  have hnext :
      ((((a.val + 2 * k) % (2 * k + 1)) + 1) % (2 * k + 1)) = a.val := by
    rw [Nat.mod_add_mod]
    apply Nat.mod_eq_of_modEq
    · have hsum : a.val + 2 * k + 1 = a.val + (2 * k + 1) := by omega
      rw [hsum]
      unfold Nat.ModEq
      rw [Nat.add_mod_right]
    · exact a.isLt
  change
    dist (n := 2 * k + 1) s a ≠
      edgeDist (odd_len_pos k) s
        ⟨(a.val + (2 * k)) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩
  unfold edgeDist
  simp [hnext, hvertex, hprev]
  omega

theorem even_shift_prev_boundary_ne_of_not_mem_block
    {k : Nat} (hk : 2 ≤ k) {a s : Fin (2 * k)}
    (hs : s ∉ block (2 * k) (even_len_pos hk) a k) :
    (coordMixedSystem (2 * k) (even_len_pos hk)).dist s
        (ResolverSystem.MixedObj.vertex a) ≠
      (coordMixedSystem (2 * k) (even_len_pos hk)).dist s
        (ResolverSystem.MixedObj.edge
          ⟨(a.val + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩) := by
  let t := cwDist a s
  have htlt : t < 2 * k := Nat.mod_lt _ (even_len_pos hk)
  have htge : k ≤ t := by
    apply le_of_not_gt
    intro ht
    exact hs (mem_block_of_cwDist_lt (even_len_pos hk) (a := a) (x := s)
      (by simpa [t] using ht))
  have hsval : s.val = (a.val + t) % (2 * k) := by
    simpa [t] using (add_cwDist_mod (even_len_pos hk) a s).symm
  have hvertex :
      dist (n := 2 * k) s a = 2 * k - t := by
    have hazero :
        ⟨a.val % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ = a := by
      ext
      simp [Nat.mod_eq_of_lt a.isLt]
    have hsfin :
        s = ⟨(a.val + t) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ := by
      ext
      exact hsval
    have hcalc :
        dist (n := 2 * k)
          ⟨(a.val + t) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
          ⟨a.val % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ =
            2 * k - t := by
      unfold dist
      have hrev :
          cwDist (n := 2 * k)
            ⟨(a.val + t) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
            ⟨a.val % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ =
              2 * k - t := by
        simpa using
          cwDist_shift_rev_of_lt (n := 2 * k) (a := a.val) (t := 0) (j := t)
            (even_len_pos hk) (by omega) htlt
      have hfwd :
          cwDist (n := 2 * k)
            ⟨a.val % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
            ⟨(a.val + t) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ = t := by
        simpa using
          cwDist_shift_of_le (n := 2 * k) (a := a.val) (t := 0) (j := t)
            (even_len_pos hk) (by omega) htlt
      rw [hrev, hfwd]
      exact min_eq_left (by omega)
    simpa [hsfin, hazero] using hcalc
  have hprev :
      dist (n := 2 * k) s
        ⟨(a.val + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ =
          2 * k - 1 - t := by
    rw [show s = ⟨(a.val + t) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ by
      ext
      exact hsval]
    exact dist_shift_of_le_of_two_mul_sub_le (n := 2 * k) (a := a.val)
      (t := t) (j := 2 * k - 1) (even_len_pos hk) (by omega) (by omega) (by omega)
  have hnext :
      ((((a.val + (2 * k - 1)) % (2 * k)) + 1) % (2 * k)) = a.val := by
    rw [Nat.mod_add_mod]
    apply Nat.mod_eq_of_modEq
    · have hsum : a.val + (2 * k - 1) + 1 = a.val + 2 * k := by omega
      rw [hsum]
      unfold Nat.ModEq
      rw [Nat.add_mod_right]
    · exact a.isLt
  change
    dist (n := 2 * k) s a ≠
      edgeDist (even_len_pos hk) s
        ⟨(a.val + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
  unfold edgeDist
  simp [hnext, hvertex, hprev]
  omega

theorem odd_not_inSomeBlock_separates_right_incident
    {k : Nat} (hk : 1 ≤ k) {S : Finset (Fin (2 * k + 1))}
    (hS : ¬ InSomeBlock (odd_len_pos k) (k + 1) S)
    (v : Fin (2 * k + 1)) :
    ResolverSystem.Separates (coordMixedSystem (2 * k + 1) (odd_len_pos k)) S
      (ResolverSystem.MixedObj.vertex v)
      (ResolverSystem.MixedObj.edge
        ⟨(v.val + 2 * k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩) := by
  classical
  have hnotSub : ¬ S ⊆ block (2 * k + 1) (odd_len_pos k) v (k + 1) := by
    intro hsub
    exact hS ⟨v, hsub⟩
  rw [Finset.not_subset] at hnotSub
  rcases hnotSub with ⟨s, hsS, hsBlock⟩
  exact ⟨s, hsS, odd_shift_prev_boundary_ne_of_not_mem_block (k := k) hk hsBlock⟩

theorem even_not_inSomeBlock_separates_right_incident
    {k : Nat} (hk : 2 ≤ k) {S : Finset (Fin (2 * k))}
    (hS : ¬ InSomeBlock (even_len_pos hk) k S)
    (v : Fin (2 * k)) :
    ResolverSystem.Separates (coordMixedSystem (2 * k) (even_len_pos hk)) S
      (ResolverSystem.MixedObj.vertex v)
      (ResolverSystem.MixedObj.edge
        ⟨(v.val + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩) := by
  classical
  have hnotSub : ¬ S ⊆ block (2 * k) (even_len_pos hk) v k := by
    intro hsub
    exact hS ⟨v, hsub⟩
  rw [Finset.not_subset] at hnotSub
  rcases hnotSub with ⟨s, hsS, hsBlock⟩
  exact ⟨s, hsS, even_shift_prev_boundary_ne_of_not_mem_block (k := k) hk hsBlock⟩

theorem odd_nonResolving_notBlock_failed_nonincident_vertex_edge
    {k : Nat} (hk : 1 ≤ k) {S : Finset (Fin (2 * k + 1))}
    (hBlock : ¬ InSomeBlock (odd_len_pos k) (k + 1) S)
    (hVV :
      ∀ x y : Fin (2 * k + 1), x ≠ y ->
        ResolverSystem.Separates (coordMixedSystem (2 * k + 1) (odd_len_pos k)) S
          (ResolverSystem.MixedObj.vertex x) (ResolverSystem.MixedObj.vertex y))
    (hEE :
      ∀ x y : Fin (2 * k + 1), x ≠ y ->
        ResolverSystem.Separates (coordMixedSystem (2 * k + 1) (odd_len_pos k)) S
          (ResolverSystem.MixedObj.edge x) (ResolverSystem.MixedObj.edge y))
    (hnres : ¬ ((coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S)) :
      ∃ v e : Fin (2 * k + 1),
        ¬ ResolverSystem.Separates (coordMixedSystem (2 * k + 1) (odd_len_pos k)) S
          (ResolverSystem.MixedObj.vertex v) (ResolverSystem.MixedObj.edge e) ∧
        v ≠ e ∧
        e ≠ ⟨(v.val + 2 * k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ := by
  rcases mixed_nonResolving_implies_failed_vertex_edge
      (M := coordMixedSystem (2 * k + 1) (odd_len_pos k)) (S := S) hVV hEE hnres with
    ⟨v, e, hnot⟩
  have hvne : v ≠ e := by
    intro hve
    exact hnot (by
      simpa [hve] using odd_not_inSomeBlock_separates_left_incident (k := k) hk hBlock e)
  have hnotPrev :
      e ≠ ⟨(v.val + 2 * k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ := by
    intro he
    exact hnot (by
      simpa [he] using odd_not_inSomeBlock_separates_right_incident (k := k) hk hBlock v)
  exact ⟨v, e, hnot, hvne, hnotPrev⟩

theorem even_nonResolving_notBlock_failed_nonincident_vertex_edge
    {k : Nat} (hk : 2 ≤ k) {S : Finset (Fin (2 * k))}
    (hBlock : ¬ InSomeBlock (even_len_pos hk) k S)
    (hVV :
      ∀ x y : Fin (2 * k), x ≠ y ->
        ResolverSystem.Separates (coordMixedSystem (2 * k) (even_len_pos hk)) S
          (ResolverSystem.MixedObj.vertex x) (ResolverSystem.MixedObj.vertex y))
    (hEE :
      ∀ x y : Fin (2 * k), x ≠ y ->
        ResolverSystem.Separates (coordMixedSystem (2 * k) (even_len_pos hk)) S
          (ResolverSystem.MixedObj.edge x) (ResolverSystem.MixedObj.edge y))
    (hnres : ¬ ((coordMixedSystem (2 * k) (even_len_pos hk)).Resolving S)) :
      ∃ v e : Fin (2 * k),
        ¬ ResolverSystem.Separates (coordMixedSystem (2 * k) (even_len_pos hk)) S
          (ResolverSystem.MixedObj.vertex v) (ResolverSystem.MixedObj.edge e) ∧
        v ≠ e ∧
        e ≠ ⟨(v.val + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ := by
  rcases mixed_nonResolving_implies_failed_vertex_edge
      (M := coordMixedSystem (2 * k) (even_len_pos hk)) (S := S) hVV hEE hnres with
    ⟨v, e, hnot⟩
  have hvne : v ≠ e := by
    intro hve
    exact hnot (by
      simpa [hve] using even_not_inSomeBlock_separates_left_incident (k := k) hk hBlock e)
  have hnotPrev :
      e ≠ ⟨(v.val + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ := by
    intro he
    exact hnot (by
      simpa [he] using even_not_inSomeBlock_separates_right_incident (k := k) hk hBlock v)
  exact ⟨v, e, hnot, hvne, hnotPrev⟩

theorem odd_resolving_of_core_separation
    {k : Nat} (hk : 1 ≤ k) {S : Finset (Fin (2 * k + 1))}
    (hBlock : ¬ InSomeBlock (odd_len_pos k) (k + 1) S)
    (hVV :
      ∀ x y : Fin (2 * k + 1), x ≠ y ->
        ResolverSystem.Separates (coordMixedSystem (2 * k + 1) (odd_len_pos k)) S
          (ResolverSystem.MixedObj.vertex x) (ResolverSystem.MixedObj.vertex y))
    (hEE :
      ∀ x y : Fin (2 * k + 1), x ≠ y ->
        ResolverSystem.Separates (coordMixedSystem (2 * k + 1) (odd_len_pos k)) S
          (ResolverSystem.MixedObj.edge x) (ResolverSystem.MixedObj.edge y))
    (hVE :
      ∀ v e : Fin (2 * k + 1),
        v ≠ e ->
        e ≠ ⟨(v.val + 2 * k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩ ->
        ResolverSystem.Separates (coordMixedSystem (2 * k + 1) (odd_len_pos k)) S
          (ResolverSystem.MixedObj.vertex v) (ResolverSystem.MixedObj.edge e)) :
    (coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S := by
  apply mixed_resolving_of_cases
  · exact hVV
  · exact hEE
  · intro v e
    by_cases hleft : v = e
    · simpa [hleft] using odd_not_inSomeBlock_separates_left_incident (k := k) hk hBlock e
    · by_cases hright :
        e = ⟨(v.val + 2 * k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩
      · simpa [hright] using odd_not_inSomeBlock_separates_right_incident (k := k) hk hBlock v
      · exact hVE v e hleft hright

theorem even_resolving_of_core_separation
    {k : Nat} (hk : 2 ≤ k) {S : Finset (Fin (2 * k))}
    (hBlock : ¬ InSomeBlock (even_len_pos hk) k S)
    (hVV :
      ∀ x y : Fin (2 * k), x ≠ y ->
        ResolverSystem.Separates (coordMixedSystem (2 * k) (even_len_pos hk)) S
          (ResolverSystem.MixedObj.vertex x) (ResolverSystem.MixedObj.vertex y))
    (hEE :
      ∀ x y : Fin (2 * k), x ≠ y ->
        ResolverSystem.Separates (coordMixedSystem (2 * k) (even_len_pos hk)) S
          (ResolverSystem.MixedObj.edge x) (ResolverSystem.MixedObj.edge y))
    (hVE :
      ∀ v e : Fin (2 * k),
        v ≠ e ->
        e ≠ ⟨(v.val + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ ->
        ResolverSystem.Separates (coordMixedSystem (2 * k) (even_len_pos hk)) S
          (ResolverSystem.MixedObj.vertex v) (ResolverSystem.MixedObj.edge e)) :
    (coordMixedSystem (2 * k) (even_len_pos hk)).Resolving S := by
  apply mixed_resolving_of_cases
  · exact hVV
  · exact hEE
  · intro v e
    by_cases hleft : v = e
    · simpa [hleft] using even_not_inSomeBlock_separates_left_incident (k := k) hk hBlock e
    · by_cases hright :
        e = ⟨(v.val + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
      · simpa [hright] using even_not_inSomeBlock_separates_right_incident (k := k) hk hBlock v
      · exact hVE v e hleft hright

theorem odd_nonResolving_notBlock_core_failure
    {k : Nat} (hk : 1 ≤ k) {S : Finset (Fin (2 * k + 1))}
    (hBlock : ¬ InSomeBlock (odd_len_pos k) (k + 1) S)
    (hnres : ¬ ((coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S)) :
      (∃ x y : Fin (2 * k + 1), x ≠ y ∧
        ¬ ResolverSystem.Separates (coordMixedSystem (2 * k + 1) (odd_len_pos k)) S
          (ResolverSystem.MixedObj.vertex x) (ResolverSystem.MixedObj.vertex y)) ∨
      (∃ x y : Fin (2 * k + 1), x ≠ y ∧
        ¬ ResolverSystem.Separates (coordMixedSystem (2 * k + 1) (odd_len_pos k)) S
          (ResolverSystem.MixedObj.edge x) (ResolverSystem.MixedObj.edge y)) ∨
      (∃ v e : Fin (2 * k + 1),
        ¬ ResolverSystem.Separates (coordMixedSystem (2 * k + 1) (odd_len_pos k)) S
          (ResolverSystem.MixedObj.vertex v) (ResolverSystem.MixedObj.edge e) ∧
        v ≠ e ∧
        e ≠ ⟨(v.val + 2 * k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩) := by
  rcases mixed_nonResolving_implies_failed_case
      (M := coordMixedSystem (2 * k + 1) (odd_len_pos k)) (S := S) hnres with
    hVV | hrest
  · exact Or.inl hVV
  · rcases hrest with hEE | hVE
    · exact Or.inr (Or.inl hEE)
    · rcases hVE with ⟨v, e, hnot⟩
      by_cases hleft : v = e
      · exact False.elim (hnot (by
          simpa [hleft] using odd_not_inSomeBlock_separates_left_incident (k := k) hk hBlock e))
      · by_cases hright :
          e = ⟨(v.val + 2 * k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩
        · exact False.elim (hnot (by
            simpa [hright] using
              odd_not_inSomeBlock_separates_right_incident (k := k) hk hBlock v))
        · exact Or.inr (Or.inr ⟨v, e, hnot, hleft, hright⟩)

theorem even_nonResolving_notBlock_core_failure
    {k : Nat} (hk : 2 ≤ k) {S : Finset (Fin (2 * k))}
    (hBlock : ¬ InSomeBlock (even_len_pos hk) k S)
    (hnres : ¬ ((coordMixedSystem (2 * k) (even_len_pos hk)).Resolving S)) :
      (∃ x y : Fin (2 * k), x ≠ y ∧
        ¬ ResolverSystem.Separates (coordMixedSystem (2 * k) (even_len_pos hk)) S
          (ResolverSystem.MixedObj.vertex x) (ResolverSystem.MixedObj.vertex y)) ∨
      (∃ x y : Fin (2 * k), x ≠ y ∧
        ¬ ResolverSystem.Separates (coordMixedSystem (2 * k) (even_len_pos hk)) S
          (ResolverSystem.MixedObj.edge x) (ResolverSystem.MixedObj.edge y)) ∨
      (∃ v e : Fin (2 * k),
        ¬ ResolverSystem.Separates (coordMixedSystem (2 * k) (even_len_pos hk)) S
          (ResolverSystem.MixedObj.vertex v) (ResolverSystem.MixedObj.edge e) ∧
        v ≠ e ∧
        e ≠ ⟨(v.val + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩) := by
  rcases mixed_nonResolving_implies_failed_case
      (M := coordMixedSystem (2 * k) (even_len_pos hk)) (S := S) hnres with
    hVV | hrest
  · exact Or.inl hVV
  · rcases hrest with hEE | hVE
    · exact Or.inr (Or.inl hEE)
    · rcases hVE with ⟨v, e, hnot⟩
      by_cases hleft : v = e
      · exact False.elim (hnot (by
          simpa [hleft] using even_not_inSomeBlock_separates_left_incident (k := k) hk hBlock e))
      · by_cases hright :
          e = ⟨(v.val + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
        · exact False.elim (hnot (by
            simpa [hright] using
              even_not_inSomeBlock_separates_right_incident (k := k) hk hBlock v))
        · exact Or.inr (Or.inr ⟨v, e, hnot, hleft, hright⟩)

theorem odd_block_not_mixedResolving
    {k : Nat} (hk : 1 ≤ k) {S : Finset (Fin (2 * k + 1))}
    (hBlock : InSomeBlock (odd_len_pos k) (k + 1) S) :
    ¬ ((coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S) := by
  rcases hBlock with ⟨a, hS⟩
  intro hres
  let vfin : Fin (2 * k + 1) :=
    ⟨(a.val + k) % (2 * k + 1), Nat.mod_lt _ (odd_len_pos k)⟩
  let v : ResolverSystem.MixedObj (Fin (2 * k + 1)) (Fin (2 * k + 1)) :=
    ResolverSystem.MixedObj.vertex vfin
  let e : ResolverSystem.MixedObj (Fin (2 * k + 1)) (Fin (2 * k + 1)) :=
    ResolverSystem.MixedObj.edge vfin
  have hneq : v ≠ e := by simp [v, e]
  rcases hres v e hneq with ⟨s, hsS, hdist⟩
  have hsBlock := hS hsS
  simp [block] at hsBlock
  rcases hsBlock with ⟨t, htRange, _hsEq⟩
  have ht : t < k + 1 := by simpa using htRange
  subst s
  have hnext : (((a.val + k) % (2 * k + 1) + 1) % (2 * k + 1)) =
      (a.val + (k + 1)) % (2 * k + 1) := by
    rw [Nat.mod_add_mod]
    congr 1
  simp [coordMixedSystem, ResolverSystem.mixedSystem, v, e, vfin, edgeDist, hnext] at hdist
  exact (not_lt_of_ge (odd_shift_endpoint_le_next (k := k) (a := a.val) (t := t) hk ht))
    hdist

theorem even_block_not_mixedResolving
    {k : Nat} (hk : 2 ≤ k) {S : Finset (Fin (2 * k))}
    (hBlock : InSomeBlock (even_len_pos hk) k S) :
    ¬ ((coordMixedSystem (2 * k) (even_len_pos hk)).Resolving S) := by
  rcases hBlock with ⟨a, hS⟩
  intro hres
  let vfin : Fin (2 * k) :=
    ⟨(a.val + (k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
  let v : ResolverSystem.MixedObj (Fin (2 * k)) (Fin (2 * k)) :=
    ResolverSystem.MixedObj.vertex vfin
  let e : ResolverSystem.MixedObj (Fin (2 * k)) (Fin (2 * k)) :=
    ResolverSystem.MixedObj.edge vfin
  have hneq : v ≠ e := by simp [v, e]
  rcases hres v e hneq with ⟨s, hsS, hdist⟩
  have hsBlock := hS hsS
  simp [block] at hsBlock
  rcases hsBlock with ⟨t, htRange, _hsEq⟩
  have ht : t < k := by simpa using htRange
  subst s
  have hnext : (((a.val + (k - 1)) % (2 * k) + 1) % (2 * k)) =
      (a.val + k) % (2 * k) := by
    rw [Nat.mod_add_mod]
    congr 1
    omega
  simp [coordMixedSystem, ResolverSystem.mixedSystem, v, e, vfin, edgeDist, hnext] at hdist
  exact (not_lt_of_ge (even_shift_endpoint_le_next (k := k) (a := a.val) (t := t) hk ht))
    hdist

theorem even_opposite_pair_not_mixedResolving
    {k a : Nat} (hk : 2 ≤ k) :
    ¬ ((coordMixedSystem (2 * k) (even_len_pos hk)).Resolving
      ({⟨(a + 0) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩,
        ⟨(a + k) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩} :
          Finset (Fin (2 * k)))) := by
  intro hres
  let base : Fin (2 * k) :=
    ⟨(a + 0) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
  let opp : Fin (2 * k) :=
    ⟨(a + k) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
  let ePrevFin : Fin (2 * k) :=
    ⟨(a + (k - 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
  let eOppFin : Fin (2 * k) :=
    ⟨(a + k) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩
  let ePrev : ResolverSystem.MixedObj (Fin (2 * k)) (Fin (2 * k)) :=
    ResolverSystem.MixedObj.edge ePrevFin
  let eOpp : ResolverSystem.MixedObj (Fin (2 * k)) (Fin (2 * k)) :=
    ResolverSystem.MixedObj.edge eOppFin
  have hprevsucc : k - 1 + 1 = k := by omega
  have hneqFin : ePrevFin ≠ eOppFin := by
    intro h
    have hval :
        (a + (k - 1)) % (2 * k) = (a + k) % (2 * k) := congrArg Fin.val h
    exact mod_shift_succ_ne (n := 2 * k) (a := a) (t := k - 1) (by omega)
      (by simpa [hprevsucc] using hval)
  have hneq : ePrev ≠ eOpp := by
    simpa [ePrev, eOpp] using hneqFin
  have hnextPrev :
      (((a + (k - 1)) % (2 * k) + 1) % (2 * k)) =
        (a + k) % (2 * k) := by
    rw [Nat.mod_add_mod]
    congr 1
    omega
  have hnextOpp :
      (((a + k) % (2 * k) + 1) % (2 * k)) =
        (a + (k + 1)) % (2 * k) := by
    rw [Nat.mod_add_mod]
    congr 1
  have hbasePrev :
      dist (n := 2 * k) base ePrevFin = k - 1 := by
    exact dist_shift_of_le_of_two_mul_sub_le (n := 2 * k) (a := a) (t := 0)
      (j := k - 1) (even_len_pos hk) (by omega) (by omega) (by omega)
  have hbaseOpp :
      dist (n := 2 * k) base eOppFin = k := by
    exact dist_shift_of_le_of_two_mul_sub_le (n := 2 * k) (a := a) (t := 0)
      (j := k) (even_len_pos hk) (by omega) (by omega) (by omega)
  have hbaseNext :
      dist (n := 2 * k) base
        ⟨((eOppFin.val + 1) % (2 * k)), Nat.mod_lt _ (even_len_pos hk)⟩ = k - 1 := by
    simpa [base, eOppFin, hnextOpp] using
      even_shift_antipode_next_dist (k := k) (a := a) hk
  have hbaseNext' :
      dist (n := 2 * k) base
        ⟨(a + (k + 1)) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ = k - 1 := by
    simpa [base] using even_shift_antipode_next_dist (k := k) (a := a) hk
  have hsameBase :
      (coordMixedSystem (2 * k) (even_len_pos hk)).dist base ePrev =
        (coordMixedSystem (2 * k) (even_len_pos hk)).dist base eOpp := by
    change edgeDist (even_len_pos hk) base ePrevFin =
      edgeDist (even_len_pos hk) base eOppFin
    unfold edgeDist
    simp [ePrevFin, eOppFin, hnextPrev, hnextOpp, hbasePrev, hbaseOpp, hbaseNext']
  have hsameOpp :
      (coordMixedSystem (2 * k) (even_len_pos hk)).dist opp ePrev =
        (coordMixedSystem (2 * k) (even_len_pos hk)).dist opp eOpp := by
    change edgeDist (even_len_pos hk) opp ePrevFin =
      edgeDist (even_len_pos hk) opp eOppFin
    unfold edgeDist
    simp [opp, ePrevFin, eOppFin, hnextPrev, dist_self]
  rcases hres ePrev eOpp hneq with ⟨s, hs, hdist⟩
  simp at hs
  rcases hs with hs | hs
  · subst s
    exact hdist hsameBase
  · subst s
    exact hdist hsameOpp

theorem even_pair_not_mixedResolving
    {k : Nat} (hk : 2 ≤ k) (x y : Fin (2 * k)) :
    ¬ ((coordMixedSystem (2 * k) (even_len_pos hk)).Resolving
      ({x, y} : Finset (Fin (2 * k)))) := by
  let d := cwDist x y
  have hdlt : d < 2 * k := Nat.mod_lt _ (even_len_pos hk)
  by_cases hdSmall : d < k
  · apply even_block_not_mixedResolving hk
    refine ⟨x, ?_⟩
    intro z hz
    simp at hz
    rcases hz with hz | hz
    · subst z
      exact mem_block_self (even_len_pos hk) x (by omega)
    · subst z
      exact mem_block_of_cwDist_lt (even_len_pos hk) (a := x) (x := y)
        (by simpa [d] using hdSmall)
  · have hkd : k ≤ d := le_of_not_gt hdSmall
    by_cases hdEq : d = k
    · have hx :
          x = ⟨(x.val + 0) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ := by
        ext
        simp [Nat.mod_eq_of_lt x.isLt]
      have hy :
          y = ⟨(x.val + k) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ := by
        have hadd := add_cwDist_mod (even_len_pos hk) x y
        ext
        symm
        simpa [d, hdEq] using hadd
      let a := x.val
      have hx' :
          x = ⟨(a + 0) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ := by
        simpa [a] using hx
      have hy' :
          y = ⟨(a + k) % (2 * k), Nat.mod_lt _ (even_len_pos hk)⟩ := by
        simpa [a] using hy
      simpa [hx', hy'] using
        even_opposite_pair_not_mixedResolving (k := k) (a := a) hk
    · apply even_block_not_mixedResolving hk
      refine ⟨y, ?_⟩
      intro z hz
      simp at hz
      rcases hz with hz | hz
      · subst z
        exact mem_block_of_cwDist_compl_lt (even_len_pos hk) (a := y) (x := x)
          (by simpa [d] using (show 2 * k - d < k by omega))
      · subst z
        exact mem_block_self (even_len_pos hk) y (by omega)

theorem odd_pair_in_block
    {k : Nat} (hk : 1 ≤ k) (x y : Fin (2 * k + 1)) :
    InSomeBlock (odd_len_pos k) (k + 1)
      ({x, y} : Finset (Fin (2 * k + 1))) := by
  let d := cwDist x y
  have hdlt : d < 2 * k + 1 := Nat.mod_lt _ (odd_len_pos k)
  by_cases hdSmall : d < k + 1
  · refine ⟨x, ?_⟩
    intro z hz
    simp at hz
    rcases hz with hz | hz
    · subst z
      exact mem_block_self (odd_len_pos k) x (by omega)
    · subst z
      exact mem_block_of_cwDist_lt (odd_len_pos k) (a := x) (x := y)
        (by simpa [d] using hdSmall)
  · refine ⟨y, ?_⟩
    intro z hz
    simp at hz
    rcases hz with hz | hz
    · subst z
      exact mem_block_of_cwDist_compl_lt (odd_len_pos k) (a := y) (x := x)
        (by simpa [d] using (show 2 * k + 1 - d < k + 1 by omega))
    · subst z
      exact mem_block_self (odd_len_pos k) y (by omega)

theorem odd_card_le_two_not_mixedResolving
    {k : Nat} (hk : 1 ≤ k) {S : Finset (Fin (2 * k + 1))} (hS : S.card ≤ 2) :
    ¬ ((coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S) := by
  haveI : Nonempty (Fin (2 * k + 1)) := ⟨⟨0, odd_len_pos k⟩⟩
  by_cases hSone : S.card ≤ 1
  · rcases (Finset.card_le_one_iff_subset_singleton.mp hSone) with ⟨x, hsub⟩
    intro hres
    exact singleton_not_mixedResolving_of_pos (odd_len_pos k) x
      (ResolverSystem.resolving_mono (coordMixedSystem (2 * k + 1) (odd_len_pos k)) hsub hres)
  · have hScard : S.card = 2 := by omega
    rcases Finset.card_eq_two.mp hScard with ⟨x, y, _hxy, hxyS⟩
    subst S
    exact odd_block_not_mixedResolving hk (odd_pair_in_block hk x y)

theorem odd_not_inSomeBlock_card_ge_three
    {k : Nat} (hk : 1 ≤ k) {S : Finset (Fin (2 * k + 1))}
    (hS : ¬ InSomeBlock (odd_len_pos k) (k + 1) S) :
    3 ≤ S.card := by
  by_contra hcard
  have hle : S.card ≤ 2 := by omega
  haveI : Nonempty (Fin (2 * k + 1)) := ⟨⟨0, odd_len_pos k⟩⟩
  by_cases hSone : S.card ≤ 1
  · rcases (Finset.card_le_one_iff_subset_singleton.mp hSone) with ⟨x, hsub⟩
    exact hS ⟨x, hsub.trans (by
      intro y hy
      have hyx : y = x := by simpa using hy
      subst y
      exact mem_block_self (odd_len_pos k) x (by omega))⟩
  · have hScard : S.card = 2 := by omega
    rcases Finset.card_eq_two.mp hScard with ⟨x, y, _hxy, hxyS⟩
    subst S
    exact hS (odd_pair_in_block hk x y)

theorem even_card_le_two_not_mixedResolving
    {k : Nat} (hk : 2 ≤ k) {S : Finset (Fin (2 * k))} (hS : S.card ≤ 2) :
    ¬ ((coordMixedSystem (2 * k) (even_len_pos hk)).Resolving S) := by
  haveI : Nonempty (Fin (2 * k)) := ⟨⟨0, even_len_pos hk⟩⟩
  by_cases hSone : S.card ≤ 1
  · rcases (Finset.card_le_one_iff_subset_singleton.mp hSone) with ⟨x, hsub⟩
    intro hres
    exact singleton_not_mixedResolving_of_pos (even_len_pos hk) x
      (ResolverSystem.resolving_mono (coordMixedSystem (2 * k) (even_len_pos hk)) hsub hres)
  · have hScard : S.card = 2 := by omega
    rcases Finset.card_eq_two.mp hScard with ⟨x, y, _hxy, hxyS⟩
    subst S
    exact even_pair_not_mixedResolving hk x y

theorem even_not_small_card_ge_three
    {k : Nat} {S : Finset (Fin (2 * k))}
    (hS : ¬ S.card ≤ 2) : 3 ≤ S.card := by
  omega

theorem odd_nonResolving_implies_block
    {k : Nat} (hk : 1 ≤ k) (S : Finset (Fin (2 * k + 1))) :
    ¬ ((coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S) ->
      InSomeBlock (odd_len_pos k) (k + 1) S := by
  intro hnres
  by_contra hnotBlock
  have hcard : 3 ≤ S.card := odd_not_inSomeBlock_card_ge_three hk hnotBlock
  have hres : (coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S :=
    odd_resolving_of_core_separation (k := k) hk hnotBlock
      (fun x y hxy =>
        vertex_pair_separated_of_card_ge_three (n := 2 * k + 1)
          (odd_len_pos k) (S := S) hcard hxy)
      (fun x y hxy =>
        edge_pair_separated_of_card_ge_three (n := 2 * k + 1)
          (odd_len_pos k) (by omega) (S := S) hcard hxy)
      (fun v e hve hprev =>
        vertex_edge_nonincident_separated_of_card_ge_three (n := 2 * k + 1)
          (odd_len_pos k) (by omega) (S := S) hcard hve (by
            simpa using hprev))
  exact hnres hres

theorem even_nonResolving_implies_block_or_small
    {k : Nat} (hk : 2 ≤ k) (S : Finset (Fin (2 * k))) :
    ¬ ((coordMixedSystem (2 * k) (even_len_pos hk)).Resolving S) ->
      S.card ≤ 2 ∨ InSomeBlock (even_len_pos hk) k S := by
  intro hnres
  by_cases hsmall : S.card ≤ 2
  · exact Or.inl hsmall
  · right
    by_contra hnotBlock
    have hcard : 3 ≤ S.card := even_not_small_card_ge_three hsmall
    have hres : (coordMixedSystem (2 * k) (even_len_pos hk)).Resolving S :=
      even_resolving_of_core_separation (k := k) hk hnotBlock
        (fun x y hxy =>
          vertex_pair_separated_of_card_ge_three (n := 2 * k)
            (even_len_pos hk) (S := S) hcard hxy)
        (fun x y hxy =>
          edge_pair_separated_of_card_ge_three (n := 2 * k)
            (even_len_pos hk) (by omega) (S := S) hcard hxy)
        (fun v e hve hprev =>
          vertex_edge_nonincident_separated_of_card_ge_three (n := 2 * k)
            (even_len_pos hk) (by omega) (S := S) hcard hve (by
              simpa using hprev))
    exact hnres hres

/-- Coordinate form of `Cycle.odd_nonResolving_iff_block`. -/
theorem coord_odd_nonResolving_iff_block
    {k : Nat} (hk : 1 ≤ k) (S : Finset (Fin (2 * k + 1))) :
    ¬ ((coordMixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S) ↔
      InSomeBlock (odd_len_pos k) (k + 1) S := by
  exact ⟨odd_nonResolving_implies_block hk S,
    odd_block_not_mixedResolving hk⟩

/-- Coordinate form of `Cycle.even_nonResolving_iff_block_or_small`. -/
theorem coord_even_nonResolving_iff_block_or_small
    {k : Nat} (hk : 2 ≤ k) (S : Finset (Fin (2 * k))) :
    ¬ ((coordMixedSystem (2 * k) (even_len_pos hk)).Resolving S) ↔
      S.card ≤ 2 ∨ InSomeBlock (even_len_pos hk) k S := by
  constructor
  · exact even_nonResolving_implies_block_or_small hk S
  · intro h
    rcases h with hsmall | hblock
    · exact even_card_le_two_not_mixedResolving hk hsmall
    · exact even_block_not_mixedResolving hk hblock

end Cycle
end ProbMetricDimProof
