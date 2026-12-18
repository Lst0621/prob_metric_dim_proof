import ProbMetricDimProof.Graph.Automorphism
import ProbMetricDimProof.Complexity.GadgetGraph
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-!
# Counting all resolving sets in the Bergougnoux–Defrain–Mc Inerney graph

Bergougnoux, Defrain, and Mc Inerney (Section 3 of *Enumerating minimal solution
sets for metric graph problems*) build a graph from a hypergraph `E` on an index
type `α`.  It has a vertex `v i` for every `i : α`, two cliques of test vertices
`e j` and `e' j` for every edge index `j : β`, and two families of twin pairs
`u k b` and `w k b` that encode the indices by codes `cV i ⊆ γ` and `cH j ⊆ δ`.
Their construction uses binary codes of sizes that are powers of two; here the
codes are arbitrary subject to the properties the argument needs.

The main result is the explicit count (the referee's formula)
`#resolving sets = 3^(|γ|+|δ|) * ((2^(2|β|) - 1) * 2^|α| + τ(E))`,
where `τ(E)` is the number of transversals of `E`.  It follows from the
characterization `bdm_resolving_iff`: a set resolves the graph exactly when it
meets every twin pair and either contains a test vertex or meets every edge.
-/

namespace ProbMetricDimProof.BDM

open SimpleGraph

/-- Vertices of the BDM graph.  `u k b` and `w k b` for `b = false, true` are the
two members of a twin pair. -/
inductive Vtx (α β γ δ : Type*) where
  | v : α → Vtx α β γ δ
  | e : β → Vtx α β γ δ
  | e' : β → Vtx α β γ δ
  | u : γ → Bool → Vtx α β γ δ
  | w : δ → Bool → Vtx α β γ δ
deriving DecidableEq

variable {α β γ δ : Type*}

/-- The data of a BDM instance: the hypergraph and the two codes. -/
structure Data (α β γ δ : Type*) where
  edge : β → Finset α
  codeV : α → Finset γ
  codeH : β → Finset δ

namespace Data

variable (D : Data α β γ δ)

/-- Adjacency of the BDM graph.  `V`, `H`, `H'` are cliques; `v i` sees `e' j`
always and `e j` exactly when `i ∉ E j`; the `u`-pairs form a clique minus a
perfect matching, complete to `H ∪ H'`; the `w`-pairs form a perfect matching,
complete to `V`; codes give the remaining edges. -/
def adj : Vtx α β γ δ → Vtx α β γ δ → Prop
  | .v i, .v i' => i ≠ i'
  | .v i, .e j => i ∉ D.edge j
  | .v _, .e' _ => True
  | .v i, .u k _ => k ∈ D.codeV i
  | .v _, .w _ _ => True
  | .e j, .v i => i ∉ D.edge j
  | .e j, .e j' => j ≠ j'
  | .e _, .e' _ => False
  | .e _, .u _ _ => True
  | .e j, .w k _ => k ∈ D.codeH j
  | .e' _, .v _ => True
  | .e' _, .e _ => False
  | .e' j, .e' j' => j ≠ j'
  | .e' _, .u _ _ => True
  | .e' j, .w k _ => k ∈ D.codeH j
  | .u k _, .v i => k ∈ D.codeV i
  | .u _ _, .e _ => True
  | .u _ _, .e' _ => True
  | .u k _, .u k' _ => k ≠ k'
  | .u _ _, .w _ _ => False
  | .w _ _, .v _ => True
  | .w k _, .e j => k ∈ D.codeH j
  | .w k _, .e' j => k ∈ D.codeH j
  | .w _ _, .u _ _ => False
  | .w k b, .w k' b' => k = k' ∧ b ≠ b'

theorem adj_symm (x y : Vtx α β γ δ) : D.adj x y → D.adj y x := by
  cases x <;> cases y <;> simp only [adj] <;> grind

theorem adj_irrefl (x : Vtx α β γ δ) : ¬ D.adj x x := by
  cases x <;> simp [adj]

/-- The BDM graph. -/
def graph : SimpleGraph (Vtx α β γ δ) where
  Adj := D.adj
  symm := ⟨fun x y => D.adj_symm x y⟩
  loopless := ⟨fun x => D.adj_irrefl x⟩

@[simp] theorem graph_adj (x y : Vtx α β γ δ) : D.graph.Adj x y ↔ D.adj x y := Iff.rfl

end Data

/-! ### Generic separation tools -/

section Separation

variable {V : Type*} (G : SimpleGraph V)

/-- A vertex adjacent to `a` but not to `b ≠ s` sees them at different distances. -/
theorem dist_ne_of_adj_not_adj {s a b : V} (ha : G.Adj s a) (hb : ¬ G.Adj s b) :
    G.dist s a ≠ G.dist s b := by
  rw [dist_eq_one_iff_adj.mpr ha]
  intro h
  exact hb (dist_eq_one_iff_adj.mp h.symm)

/-- In a connected graph a vertex separates itself from every other vertex. -/
theorem dist_self_ne {a b : V} (hconn : G.Connected) (hab : a ≠ b) :
    G.dist a a ≠ G.dist a b := by
  rw [dist_self]
  exact (hconn.pos_dist_of_ne hab).ne

/-- Distance two from a non-adjacent vertex with a common neighbour. -/
theorem dist_eq_two {s x t : V} (hconn : G.Connected) (hst : s ≠ t)
    (hnot : ¬ G.Adj s t) (hsx : G.Adj s x) (hxt : G.Adj x t) : G.dist s t = 2 := by
  have hle : G.dist s t ≤ 2 := by
    simpa using dist_le (Walk.cons hsx (Walk.cons hxt Walk.nil))
  have h0 : G.dist s t ≠ 0 := (hconn.pos_dist_of_ne hst).ne'
  have h1 : G.dist s t ≠ 1 := fun h => hnot (dist_eq_one_iff_adj.mp h)
  omega

end Separation

namespace Data

variable (D : Data α β γ δ)

/-- The properties of the codes used by the argument.  The binary codes of the
original construction satisfy them (`binaryData_valid`). -/
structure Valid : Prop where
  nonempty_index : Nonempty α
  nonempty_edge : Nonempty β
  codeV_injective : Function.Injective D.codeV
  codeV_nonempty : ∀ i, (D.codeV i).Nonempty
  codeV_ne_full : ∀ i, ∃ k, k ∉ D.codeV i
  codeH_injective : Function.Injective D.codeH
  codeH_nonempty : ∀ j, (D.codeH j).Nonempty
  codeH_realized : ∀ k, ∃ j, k ∈ D.codeH j

variable {D}

theorem Valid.connected (hD : D.Valid) : D.graph.Connected := by
  obtain ⟨i₀⟩ := hD.nonempty_index
  obtain ⟨j₀⟩ := hD.nonempty_edge
  obtain ⟨k₀, -⟩ := hD.codeV_nonempty i₀
  have hreach : ∀ x, D.graph.Reachable x (.v i₀) := by
    have he' : ∀ j, D.graph.Reachable (.e' j) (.v i₀) := fun j =>
      (show D.graph.Adj (.e' j) (.v i₀) by simp [adj]).reachable
    have hu : ∀ k b, D.graph.Reachable (.u k b) (.v i₀) := fun k b =>
      (show D.graph.Adj (.u k b) (.e' j₀) by simp [adj]).reachable.trans (he' j₀)
    intro x
    cases x with
    | v i =>
      by_cases h : i = i₀
      · subst h; rfl
      · exact (show D.graph.Adj (.v i) (.v i₀) by simpa [adj] using h).reachable
    | e j =>
      exact (show D.graph.Adj (.e j) (.u k₀ false) by simp [adj]).reachable.trans (hu k₀ false)
    | e' j => exact he' j
    | u k b => exact hu k b
    | w k b => exact (show D.graph.Adj (.w k b) (.v i₀) by simp [adj]).reachable
  have : Nonempty (Vtx α β γ δ) := ⟨.v i₀⟩
  exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩

/-! ### Twin pairs -/

section Twins

/-- Swap the two members of the `u`-pair at `k₀`. -/
def flipU [DecidableEq γ] (k₀ : γ) : Vtx α β γ δ → Vtx α β γ δ
  | .u k b => .u k (if k = k₀ then !b else b)
  | x => x

/-- Swap the two members of the `w`-pair at `k₀`. -/
def flipW [DecidableEq δ] (k₀ : δ) : Vtx α β γ δ → Vtx α β γ δ
  | .w k b => .w k (if k = k₀ then !b else b)
  | x => x

theorem flipU_involutive [DecidableEq γ] (k₀ : γ) : Function.Involutive (flipU (α := α) (β := β) (δ := δ) k₀) := by
  intro x; cases x <;> simp only [flipU]; split_ifs <;> simp_all

theorem flipW_involutive [DecidableEq δ] (k₀ : δ) : Function.Involutive (flipW (α := α) (β := β) (γ := γ) k₀) := by
  intro x; cases x <;> simp only [flipW]; split_ifs <;> simp_all

variable (D)

/-- Swapping a `u`-pair is an automorphism. -/
def flipUIso [DecidableEq γ] (k₀ : γ) : D.graph ≃g D.graph where
  toEquiv := (flipU_involutive k₀).toPerm _
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp only [Function.Involutive.coe_toPerm, flipU, graph_adj, adj]

/-- Swapping a `w`-pair is an automorphism. -/
def flipWIso [DecidableEq δ] (k₀ : δ) : D.graph ≃g D.graph where
  toEquiv := (flipW_involutive k₀).toPerm _
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp only [Function.Involutive.coe_toPerm, flipW, graph_adj, adj]
    split_ifs <;> grind

theorem dist_u_twins [DecidableEq γ] {k : γ} {s : Vtx α β γ δ} (h₀ : s ≠ .u k false) (h₁ : s ≠ .u k true) :
    D.graph.dist s (.u k false) = D.graph.dist s (.u k true) := by
  have hfix : flipU k s = s := by
    cases s <;> simp only [flipU]
    case u k' b =>
      split_ifs with hk
      · subst hk; cases b <;> simp_all
      · rfl
  have := Graph.iso_dist (D.flipUIso k) s (.u k false)
  simp only [flipUIso, RelIso.coe_fn_mk, Function.Involutive.coe_toPerm, hfix] at this
  simpa [flipU] using this.symm

theorem dist_w_twins [DecidableEq δ] {k : δ} {s : Vtx α β γ δ} (h₀ : s ≠ .w k false) (h₁ : s ≠ .w k true) :
    D.graph.dist s (.w k false) = D.graph.dist s (.w k true) := by
  have hfix : flipW k s = s := by
    cases s <;> simp only [flipW]
    case w k' b =>
      split_ifs with hk
      · subst hk; cases b <;> simp_all
      · rfl
  have := Graph.iso_dist (D.flipWIso k) s (.w k false)
  simp only [flipWIso, RelIso.coe_fn_mk, Function.Involutive.coe_toPerm, hfix] at this
  simpa [flipW] using this.symm

end Twins

/-! ### The test pairs `{e j, e' j}` -/

variable (D)

/-- The vertices that see `e j` and `e' j` at different distances are exactly the
test vertices and the vertices of the edge `E j`. -/
def TestSeparator (j : β) : Vtx α β γ δ → Prop
  | .v i => i ∈ D.edge j
  | .e _ => True
  | .e' _ => True
  | .u _ _ => False
  | .w _ _ => False

variable {D}

theorem dist_test_ne (hD : D.Valid) {j : β} {s : Vtx α β γ δ} (hs : D.TestSeparator j s) :
    D.graph.dist s (.e j) ≠ D.graph.dist s (.e' j) := by
  have hconn := hD.connected
  cases s with
  | v i =>
    have hi : i ∈ D.edge j := hs
    exact fun h => dist_ne_of_adj_not_adj D.graph (s := .v i)
      (show D.graph.Adj (.v i) (.e' j) by simp [adj]) (by simpa [adj] using hi) h.symm
  | e j' =>
    by_cases hj : j' = j
    · subst hj; exact dist_self_ne D.graph hconn (by simp)
    · exact dist_ne_of_adj_not_adj D.graph (by simpa [adj] using hj) (by simp [adj])
  | e' j' =>
    by_cases hj : j' = j
    · subst hj; exact fun h => dist_self_ne D.graph hconn (a := .e' j') (b := .e j') (by simp) h.symm
    · exact fun h => dist_ne_of_adj_not_adj D.graph (s := .e' j')
        (by simpa [adj] using hj) (by simp [adj]) h.symm
  | u k b => exact absurd hs id
  | w k b => exact absurd hs id

theorem dist_test_eq (hD : D.Valid) {j : β} {s : Vtx α β γ δ} (hs : ¬ D.TestSeparator j s) :
    D.graph.dist s (.e j) = D.graph.dist s (.e' j) := by
  have hconn := hD.connected
  cases s with
  | v i =>
    have hi : i ∉ D.edge j := hs
    rw [dist_eq_one_iff_adj.mpr (show D.graph.Adj (.v i) (.e j) by simpa [adj] using hi),
      dist_eq_one_iff_adj.mpr (show D.graph.Adj (.v i) (.e' j) by simp [adj])]
  | e _ => exact absurd trivial hs
  | e' _ => exact absurd trivial hs
  | u k b =>
    rw [dist_eq_one_iff_adj.mpr (show D.graph.Adj (.u k b) (.e j) by simp [adj]),
      dist_eq_one_iff_adj.mpr (show D.graph.Adj (.u k b) (.e' j) by simp [adj])]
  | w k b =>
    by_cases hk : k ∈ D.codeH j
    · rw [dist_eq_one_iff_adj.mpr (show D.graph.Adj (.w k b) (.e j) by simpa [adj] using hk),
        dist_eq_one_iff_adj.mpr (show D.graph.Adj (.w k b) (.e' j) by simpa [adj] using hk)]
    · obtain ⟨j₀, hj₀⟩ := hD.codeH_realized k
      have hj : j₀ ≠ j := by rintro rfl; exact hk hj₀
      rw [dist_eq_two D.graph hconn (x := .e j₀) (by simp) (by simpa [adj] using hk)
          (by simpa [adj] using hj₀) (by simpa [adj] using hj),
        dist_eq_two D.graph hconn (x := .e' j₀) (by simp) (by simpa [adj] using hk)
          (by simpa [adj] using hj₀) (by simpa [adj] using hj)]

/-! ### The resolving characterization -/

variable (D)

/-- Meet every twin pair, and either contain a test vertex or meet every edge. -/
def Criterion (S : Finset (Vtx α β γ δ)) : Prop :=
  (∀ k, ∃ b, Vtx.u k b ∈ S) ∧ (∀ k, ∃ b, Vtx.w k b ∈ S) ∧
    ((∃ j, Vtx.e j ∈ S ∨ Vtx.e' j ∈ S) ∨ ∀ j, ∃ i ∈ D.edge j, Vtx.v i ∈ S)

variable {D}

section Characterization

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
theorem exists_code_diff {ι κ : Type*} {c : ι → Finset κ} (hc : Function.Injective c)
    {i i' : ι} (h : i ≠ i') : ∃ k, (k ∈ c i ∧ k ∉ c i') ∨ (k ∉ c i ∧ k ∈ c i') := by
  by_contra hcon
  push Not at hcon
  apply h
  apply hc
  ext k
  have := hcon k
  tauto

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
theorem sep_symm {S : Finset (Vtx α β γ δ)} {a b : Vtx α β γ δ}
    (h : (Graph.vertexSystem D.graph).Separates S a b) : (Graph.vertexSystem D.graph).Separates S b a := by
  obtain ⟨s, hs, hne⟩ := h
  exact ⟨s, hs, hne.symm⟩

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
theorem sep_mem (hD : D.Valid) {S : Finset (Vtx α β γ δ)} {a b : Vtx α β γ δ}
    (ha : a ∈ S) (hab : a ≠ b) : (Graph.vertexSystem D.graph).Separates S a b :=
  ⟨a, ha, dist_self_ne D.graph hD.connected hab⟩

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
theorem sep_adj {S : Finset (Vtx α β γ δ)} {s a b : Vtx α β γ δ} (hs : s ∈ S)
    (ha : D.adj s a) (hb : ¬ D.adj s b) : (Graph.vertexSystem D.graph).Separates S a b :=
  ⟨s, hs, dist_ne_of_adj_not_adj D.graph ha hb⟩

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
theorem partner_u {S : Finset (Vtx α β γ δ)} {k : γ} {b : Bool}
    (hU : ∃ b₀, Vtx.u k b₀ ∈ S) (h : Vtx.u k b ∉ S) : Vtx.u k (!b) ∈ S := by
  obtain ⟨b₀, h₀⟩ := hU
  cases b <;> cases b₀ <;> simp_all

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
theorem partner_w {S : Finset (Vtx α β γ δ)} {k : δ} {b : Bool}
    (hW : ∃ b₀, Vtx.w k b₀ ∈ S) (h : Vtx.w k b ∉ S) : Vtx.w k (!b) ∈ S := by
  obtain ⟨b₀, h₀⟩ := hW
  cases b <;> cases b₀ <;> simp_all

/-- Sufficiency: a set satisfying the criterion separates every pair. -/
theorem separates_of_criterion (hD : D.Valid) {S : Finset (Vtx α β γ δ)} (hS : D.Criterion S)
    (a b : Vtx α β γ δ) (hab : a ≠ b) : (Graph.vertexSystem D.graph).Separates S a b := by
  obtain ⟨hU, hW, hT⟩ := hS
  obtain ⟨i₀⟩ := hD.nonempty_index
  obtain ⟨j₀⟩ := hD.nonempty_edge
  obtain ⟨kU, -⟩ := hD.codeV_nonempty i₀
  obtain ⟨kW, -⟩ := hD.codeH_nonempty j₀
  obtain ⟨bU, hbU⟩ := hU kU
  obtain ⟨bW, hbW⟩ := hW kW
  -- every test pair is separated
  have hP : ∀ j, (Graph.vertexSystem D.graph).Separates S (.e j) (.e' j) := by
    intro j
    rcases hT with ⟨j', hj'⟩ | hcov
    · rcases hj' with h | h
      · exact ⟨_, h, dist_test_ne hD (show D.TestSeparator j (.e j') from trivial)⟩
      · exact ⟨_, h, dist_test_ne hD (show D.TestSeparator j (.e' j') from trivial)⟩
    · obtain ⟨i, hi, hiS⟩ := hcov j
      exact ⟨_, hiS, dist_test_ne hD (show D.TestSeparator j (.v i) from hi)⟩
  -- pairs of test vertices with different indices, via a `w` landmark
  have hHH : ∀ {j j' : β} {x y : Vtx α β γ δ}, j ≠ j' →
      (∀ k b, D.adj (.w k b) x ↔ k ∈ D.codeH j) →
      (∀ k b, D.adj (.w k b) y ↔ k ∈ D.codeH j') → (Graph.vertexSystem D.graph).Separates S x y := by
    intro j j' x y hjj hx hy
    obtain ⟨k, hk | hk⟩ := exists_code_diff hD.codeH_injective hjj
    · obtain ⟨b, hb⟩ := hW k
      exact sep_adj hb ((hx k b).mpr hk.1) (fun h => hk.2 ((hy k b).mp h))
    · obtain ⟨b, hb⟩ := hW k
      exact sep_symm (sep_adj hb ((hy k b).mpr hk.2) (fun h => hk.1 ((hx k b).mp h)))
  cases a with
  | v i =>
    cases b with
    | v i' =>
      have hii : i ≠ i' := fun h => hab (by rw [h])
      obtain ⟨k, hk | hk⟩ := exists_code_diff hD.codeV_injective hii
      · obtain ⟨b, hb⟩ := hU k
        exact sep_adj hb (by simpa [adj] using hk.1) (by simpa [adj] using hk.2)
      · obtain ⟨b, hb⟩ := hU k
        exact sep_symm (sep_adj hb (by simpa [adj] using hk.2) (by simpa [adj] using hk.1))
    | e j =>
      obtain ⟨k, hk⟩ := hD.codeV_ne_full i
      obtain ⟨b, hb⟩ := hU k
      exact sep_symm (sep_adj hb (by simp [adj]) (by simpa [adj] using hk))
    | e' j =>
      obtain ⟨k, hk⟩ := hD.codeV_ne_full i
      obtain ⟨b, hb⟩ := hU k
      exact sep_symm (sep_adj hb (by simp [adj]) (by simpa [adj] using hk))
    | u k b => exact sep_adj hbW (by simp [adj]) (by simp [adj])
    | w k b =>
      obtain ⟨k', hk'⟩ := hD.codeV_nonempty i
      obtain ⟨b', hb'⟩ := hU k'
      exact sep_adj hb' (by simpa [adj] using hk') (by simp [adj])
  | e j =>
    cases b with
    | v i =>
      obtain ⟨k, hk⟩ := hD.codeV_ne_full i
      obtain ⟨b, hb⟩ := hU k
      exact sep_adj hb (by simp [adj]) (by simpa [adj] using hk)
    | e j' =>
      exact hHH (j := j) (j' := j') (fun h => hab (by rw [h])) (fun _ _ => by simp [adj]) (fun _ _ => by simp [adj])
    | e' j' =>
      by_cases hj : j = j'
      · subst hj; exact hP j
      · exact hHH hj (fun _ _ => by simp [adj]) (fun _ _ => by simp [adj])
    | u k b =>
      by_cases hb : Vtx.u k b ∈ S
      · exact sep_symm (sep_mem hD hb (by simp))
      · exact sep_adj (partner_u (hU k) hb) (by simp [adj]) (by simp [adj])
    | w k b => exact sep_adj hbU (by simp [adj]) (by simp [adj])
  | e' j =>
    cases b with
    | v i =>
      obtain ⟨k, hk⟩ := hD.codeV_ne_full i
      obtain ⟨b, hb⟩ := hU k
      exact sep_adj hb (by simp [adj]) (by simpa [adj] using hk)
    | e j' =>
      by_cases hj : j = j'
      · subst hj; exact sep_symm (hP j)
      · exact hHH hj (fun _ _ => by simp [adj]) (fun _ _ => by simp [adj])
    | e' j' =>
      exact hHH (j := j) (j' := j') (fun h => hab (by rw [h])) (fun _ _ => by simp [adj]) (fun _ _ => by simp [adj])
    | u k b =>
      by_cases hb : Vtx.u k b ∈ S
      · exact sep_symm (sep_mem hD hb (by simp))
      · exact sep_adj (partner_u (hU k) hb) (by simp [adj]) (by simp [adj])
    | w k b => exact sep_adj hbU (by simp [adj]) (by simp [adj])
  | u k c =>
    by_cases hc : Vtx.u k c ∈ S
    · exact sep_mem hD hc hab
    have hp := partner_u (hU k) hc
    cases b with
    | v i => exact sep_symm (sep_adj hbW (by simp [adj]) (by simp [adj]))
    | e j => exact sep_symm (sep_adj hp (by simp [adj]) (by simp [adj]))
    | e' j => exact sep_symm (sep_adj hp (by simp [adj]) (by simp [adj]))
    | u k' b' =>
      by_cases hk : k = k'
      · subst hk
        have hb' : b' = !c := by cases c <;> cases b' <;> simp_all
        subst hb'
        exact sep_symm (sep_mem hD hp (by simp))
      · exact sep_symm (sep_adj hp (by simpa [adj] using hk) (by simp [adj]))
    | w k' b' =>
      by_cases hw : Vtx.w k' b' ∈ S
      · exact sep_symm (sep_mem hD hw (by simp))
      · exact sep_symm (sep_adj (partner_w (hW k') hw) (by simp [adj]) (by simp [adj]))
  | w k c =>
    by_cases hc : Vtx.w k c ∈ S
    · exact sep_mem hD hc hab
    have hp := partner_w (hW k) hc
    cases b with
    | v i =>
      obtain ⟨k', hk'⟩ := hD.codeV_nonempty i
      obtain ⟨b', hb'⟩ := hU k'
      exact sep_symm (sep_adj hb' (by simpa [adj] using hk') (by simp [adj]))
    | e j => exact sep_symm (sep_adj hbU (by simp [adj]) (by simp [adj]))
    | e' j => exact sep_symm (sep_adj hbU (by simp [adj]) (by simp [adj]))
    | u k' b' => exact sep_adj hp (by simp [adj]) (by simp [adj])
    | w k' b' =>
      by_cases hk : k = k'
      · subst hk
        have hb' : b' = !c := by cases c <;> cases b' <;> simp_all
        subst hb'
        exact sep_symm (sep_mem hD hp (by simp))
      · exact sep_adj hp (by simp [adj]) (by simp [adj, hk])

/-- The resolving sets of the BDM graph are exactly the sets satisfying
`Criterion`. -/
theorem resolving_iff (hD : D.Valid) (S : Finset (Vtx α β γ δ)) :
    (Graph.vertexSystem D.graph).Resolving S ↔ D.Criterion S := by
  constructor
  · intro hres
    refine ⟨?_, ?_, ?_⟩
    · intro k
      by_contra hk
      push Not at hk
      refine Graph.not_resolving_of_equal_codes _ S (.u k false) (.u k true) (by simp) ?_ hres
      intro s hs
      exact D.dist_u_twins (fun h => hk false (h ▸ hs)) (fun h => hk true (h ▸ hs))
    · intro k
      by_contra hk
      push Not at hk
      refine Graph.not_resolving_of_equal_codes _ S (.w k false) (.w k true) (by simp) ?_ hres
      intro s hs
      exact D.dist_w_twins (fun h => hk false (h ▸ hs)) (fun h => hk true (h ▸ hs))
    · by_contra hT
      push Not at hT
      obtain ⟨hnone, j, hj⟩ := hT
      refine Graph.not_resolving_of_equal_codes _ S (.e j) (.e' j) (by simp) ?_ hres
      intro s hs
      apply dist_test_eq hD
      cases s with
      | v i => exact fun hi => hj i hi hs
      | e j' => exact fun _ => (hnone j').1 hs
      | e' j' => exact fun _ => (hnone j').2 hs
      | u _ _ => exact id
      | w _ _ => exact id
  · intro hS a b hab
    exact separates_of_criterion hD hS a b hab

end Characterization

end Data

/-! ### Counting -/

section Counting

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- The vertex type is a disjoint union of the five families. -/
def Vtx.equivSum : Vtx α β γ δ ≃ α ⊕ (β ⊕ β) ⊕ ((γ × Bool) ⊕ (δ × Bool)) where
  toFun
    | .v i => .inl i
    | .e j => .inr (.inl (.inl j))
    | .e' j => .inr (.inl (.inr j))
    | .u k b => .inr (.inr (.inl (k, b)))
    | .w k b => .inr (.inr (.inr (k, b)))
  invFun
    | .inl i => .v i
    | .inr (.inl (.inl j)) => .e j
    | .inr (.inl (.inr j)) => .e' j
    | .inr (.inr (.inl (k, b))) => .u k b
    | .inr (.inr (.inr (k, b))) => .w k b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | (j | j) | (⟨k, b⟩ | ⟨k, b⟩) <;> rfl

instance : Fintype (Vtx α β γ δ) := Fintype.ofEquiv _ Vtx.equivSum.symm

/-- The number of transversals of a hypergraph. -/
def transversalCount (E : β → Finset α) : ℕ :=
  ((Finset.univ : Finset (Finset α)).filter fun T => ∀ j, ∃ i ∈ E j, i ∈ T).card

/-- A subset, split into its parts in the five families. -/
abbrev Parts (α β γ δ : Type*) :=
  (Finset α × (Finset β × Finset β)) × (Finset (γ × Bool) × Finset (δ × Bool))

/-- Membership in the subset assembled from five parts. -/
def inParts (P : Parts α β γ δ) : Vtx α β γ δ → Bool
  | .v i => decide (i ∈ P.1.1)
  | .e j => decide (j ∈ P.1.2.1)
  | .e' j => decide (j ∈ P.1.2.2)
  | .u k b => decide ((k, b) ∈ P.2.1)
  | .w k b => decide ((k, b) ∈ P.2.2)

section
omit [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
variable (P : Parts α β γ δ)
@[simp] theorem inParts_v (i : α) : inParts P (.v i) = decide (i ∈ P.1.1) := rfl
@[simp] theorem inParts_e (j : β) : inParts P (.e j) = decide (j ∈ P.1.2.1) := rfl
@[simp] theorem inParts_e' (j : β) : inParts P (.e' j) = decide (j ∈ P.1.2.2) := rfl
@[simp] theorem inParts_u (k : γ) (b : Bool) : inParts P (.u k b) = decide ((k, b) ∈ P.2.1) := rfl
@[simp] theorem inParts_w (k : δ) (b : Bool) : inParts P (.w k b) = decide ((k, b) ∈ P.2.2) := rfl
end

/-- Splitting a vertex subset into its five parts is a bijection. -/
def splitEquiv : Finset (Vtx α β γ δ) ≃ Parts α β γ δ where
  toFun S := ((Finset.univ.filter (fun i => Vtx.v i ∈ S),
      (Finset.univ.filter (fun j => Vtx.e j ∈ S), Finset.univ.filter (fun j => Vtx.e' j ∈ S))),
    (Finset.univ.filter (fun p : γ × Bool => Vtx.u p.1 p.2 ∈ S),
      Finset.univ.filter (fun p : δ × Bool => Vtx.w p.1 p.2 ∈ S)))
  invFun P := Finset.univ.filter fun x => inParts P x = true
  left_inv S := by
    ext x
    cases x <;> simp
  right_inv P := by
    obtain ⟨⟨A, B, B'⟩, C, C'⟩ := P
    ext <;> simp

/-- Twin-pair choices: a set of `(position, flag)` pairs meeting every position. -/
theorem card_pairs_meeting {κ : Type*} [Fintype κ] [DecidableEq κ] :
    Fintype.card {C : Finset (κ × Bool) // ∀ k, ∃ b, (k, b) ∈ C} = 3 ^ Fintype.card κ := by
  let e : {C : Finset (κ × Bool) // ∀ k, ∃ b, (k, b) ∈ C} ≃
      (κ → {s : Finset Bool // s.Nonempty}) :=
    { toFun := fun C k => ⟨Finset.univ.filter (fun b => (k, b) ∈ C.1), by
          obtain ⟨b, hb⟩ := C.2 k
          exact ⟨b, by simpa using hb⟩⟩
      invFun := fun f => ⟨Finset.univ.filter (fun p => p.2 ∈ (f p.1).1), by
          intro k
          obtain ⟨b, hb⟩ := (f k).2
          exact ⟨b, by simpa using hb⟩⟩
      left_inv := fun C => by ext ⟨k, b⟩; simp
      right_inv := fun f => by funext k; ext b; simp }
  rw [Fintype.card_congr e, Fintype.card_fun]
  congr 1

omit [DecidableEq β] in
/-- The coupled count of the vertex and test parts. -/
theorem card_core (E : β → Finset α) :
    Fintype.card {P : Finset α × (Finset β × Finset β) //
        (P.2.1.Nonempty ∨ P.2.2.Nonempty) ∨ ∀ j, ∃ i ∈ E j, i ∈ P.1} =
      (2 ^ (2 * Fintype.card β) - 1) * 2 ^ Fintype.card α + transversalCount E := by
  set Q : Finset α × (Finset β × Finset β) → Prop :=
    fun P => (P.2.1.Nonempty ∨ P.2.2.Nonempty) ∨ ∀ j, ∃ i ∈ E j, i ∈ P.1
  -- the complement: no test vertex and not a transversal
  let e : {P // ¬ Q P} ≃ {A : Finset α // ¬ ∀ j, ∃ i ∈ E j, i ∈ A} :=
    { toFun := fun P => ⟨P.1.1, fun h => P.2 (Or.inr h)⟩
      invFun := fun A => ⟨(A.1, (∅, ∅)), by simp [Q, A.2]⟩
      left_inv := fun P => by
        obtain ⟨⟨A, B, B'⟩, hP⟩ := P
        simp only [Q, not_or, Finset.not_nonempty_iff_eq_empty] at hP
        obtain ⟨⟨rfl, rfl⟩, -⟩ := hP
        rfl
      right_inv := fun A => rfl }
  have hcompl := Fintype.card_subtype_compl Q
  rw [Fintype.card_congr e, Fintype.card_subtype_compl] at hcompl
  have htau : Fintype.card {A : Finset α // ∀ j, ∃ i ∈ E j, i ∈ A} = transversalCount E := by
    rw [Fintype.card_subtype]; rfl
  have hle : transversalCount E ≤ 2 ^ Fintype.card α := by
    rw [← htau, ← Fintype.card_finset]; exact Fintype.card_subtype_le _
  have hQle : Fintype.card {P // Q P} ≤ Fintype.card (Finset α × (Finset β × Finset β)) :=
    Fintype.card_subtype_le _
  simp only [Fintype.card_prod, Fintype.card_finset, htau] at hcompl hQle
  have hpow : 2 ^ (2 * Fintype.card β) = 2 ^ Fintype.card β * 2 ^ Fintype.card β := by
    rw [two_mul, pow_add]
  have hone : 1 ≤ 2 ^ (2 * Fintype.card β) := Nat.one_le_two_pow
  set X := 2 ^ Fintype.card α
  set Y := 2 ^ Fintype.card β
  set τ := transversalCount E
  set c := Fintype.card {P // Q P}
  rw [hpow] at hone ⊢
  rw [Nat.sub_one_mul]
  have hXY : X ≤ Y * Y * X := Nat.le_mul_of_pos_left X (by positivity)
  have : X * (Y * Y) = Y * Y * X := by ring
  omega

namespace Data

variable {D : Data α β γ δ}

/-- **The explicit count.** The number of resolving sets of the BDM graph is
`3^(|γ|+|δ|) * ((2^(2|β|) - 1) * 2^|α| + τ(E))`. -/
theorem card_resolving (hD : D.Valid) :
    Nat.card {S : Finset (Vtx α β γ δ) // (Graph.vertexSystem D.graph).Resolving S} =
      3 ^ (Fintype.card γ + Fintype.card δ) *
        ((2 ^ (2 * Fintype.card β) - 1) * 2 ^ Fintype.card α + transversalCount D.edge) := by
  let QA : Finset α × (Finset β × Finset β) → Prop := fun A =>
    (A.2.1.Nonempty ∨ A.2.2.Nonempty) ∨ ∀ j, ∃ i ∈ D.edge j, i ∈ A.1
  let QU : Finset (γ × Bool) → Prop := fun C => ∀ k, ∃ b, (k, b) ∈ C
  let QW : Finset (δ × Bool) → Prop := fun C => ∀ k, ∃ b, (k, b) ∈ C
  let crit : Parts α β γ δ → Prop := fun P => QA P.1 ∧ (QU P.2.1 ∧ QW P.2.2)
  have hcrit : ∀ S, (Graph.vertexSystem D.graph).Resolving S ↔ crit (splitEquiv S) := by
    intro S
    rw [resolving_iff hD]
    simp only [Criterion, crit, QA, QU, QW, splitEquiv, Equiv.coe_fn_mk, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.Nonempty]
    constructor
    · rintro ⟨hU, hW, hT⟩
      refine ⟨?_, hU, hW⟩
      rcases hT with ⟨j, h | h⟩ | h
      · exact Or.inl (Or.inl ⟨j, h⟩)
      · exact Or.inl (Or.inr ⟨j, h⟩)
      · exact Or.inr h
    · rintro ⟨hT, hU, hW⟩
      refine ⟨hU, hW, ?_⟩
      rcases hT with (⟨j, h⟩ | ⟨j, h⟩) | h
      · exact Or.inl ⟨j, Or.inl h⟩
      · exact Or.inl ⟨j, Or.inr h⟩
      · exact Or.inr h
  rw [Nat.card_congr (splitEquiv.subtypeEquiv hcrit)]
  change Nat.card {P : Parts α β γ δ // QA P.1 ∧ (QU P.2.1 ∧ QW P.2.2)} = _
  rw [Nat.card_congr (Equiv.subtypeProdEquivProd (p := QA) (q := fun B : Finset (γ × Bool) × Finset (δ × Bool) => QU B.1 ∧ QW B.2)),
    Nat.card_prod, Nat.card_congr (Equiv.subtypeProdEquivProd (p := QU) (q := QW)), Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    card_core, card_pairs_meeting, card_pairs_meeting]
  ring

open Classical in
/-- The same count as a cardinality of a filtered powerset. -/
theorem card_filter_resolving (hD : D.Valid) :
    ((Finset.univ : Finset (Finset (Vtx α β γ δ))).filter
        (Graph.vertexSystem D.graph).Resolving).card =
      3 ^ (Fintype.card γ + Fintype.card δ) *
        ((2 ^ (2 * Fintype.card β) - 1) * 2 ^ Fintype.card α + transversalCount D.edge) := by
  rw [← card_resolving hD, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The number of transversals is determined by the number of resolving sets. -/
theorem transversalCount_eq (hD : D.Valid) :
    transversalCount D.edge =
      Nat.card {S : Finset (Vtx α β γ δ) // (Graph.vertexSystem D.graph).Resolving S} /
          3 ^ (Fintype.card γ + Fintype.card δ) -
        (2 ^ (2 * Fintype.card β) - 1) * 2 ^ Fintype.card α := by
  rw [card_resolving hD, Nat.mul_div_cancel_left _ (by positivity), Nat.add_sub_cancel_left]

end Data

/-! ### Normalization -/

/-- Append one singleton edge on a fresh vertex for each `k : κ`, and isolated vertices `ι`. -/
def padEdges (E : β → Finset α) (κ ι : Type*) : β ⊕ κ → Finset (α ⊕ (κ ⊕ ι))
  | .inl j => (E j).map Function.Embedding.inl
  | .inr k => {Sum.inr (Sum.inl k)}

omit [DecidableEq β] in
/-- Singleton edges on fresh vertices keep the number of transversals, and each isolated
vertex doubles it. -/
theorem transversalCount_padEdges (E : β → Finset α) (κ ι : Type*)
    [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] :
    transversalCount (padEdges E κ ι) = 2 ^ Fintype.card ι * transversalCount E := by
  let P : Finset α → Prop := fun T => ∀ j, ∃ i ∈ E j, i ∈ T
  let P' : Finset (α ⊕ (κ ⊕ ι)) → Prop := fun T => ∀ j, ∃ i ∈ padEdges E κ ι j, i ∈ T
  have hP' : ∀ T, P' T ↔ P T.toLeft ∧ ∀ k, Sum.inl k ∈ T.toRight := by
    intro T
    simp only [P', P, Sum.forall, padEdges, Finset.mem_map, Function.Embedding.inl_apply,
      Finset.mem_singleton, Finset.mem_toLeft, Finset.mem_toRight]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j => ?_, fun k => ?_⟩
      · obtain ⟨_, ⟨i, hi, rfl⟩, hT⟩ := h1 j
        exact ⟨i, hi, hT⟩
      · obtain ⟨_, rfl, hT⟩ := h2 k
        exact hT
    · rintro ⟨h1, h2⟩
      refine ⟨fun j => ?_, fun k => ⟨_, rfl, h2 k⟩⟩
      obtain ⟨i, hi, hT⟩ := h1 j
      exact ⟨_, ⟨i, hi, rfl⟩, hT⟩
  let e : {T // P' T} ≃ {T // P T} × Finset ι :=
    { toFun := fun T => (⟨T.1.toLeft, ((hP' T.1).1 T.2).1⟩, T.1.toRight.toRight)
      invFun := fun A => ⟨A.1.1.disjSum (Finset.univ.disjSum A.2), by
          rw [hP']
          simpa using A.1.2⟩
      left_inv := fun T => by
        obtain ⟨T, hT⟩ := T
        have hk := ((hP' T).1 hT).2
        apply Subtype.ext
        ext x
        rcases x with a | k | i
        · simp
        · simpa using hk k
        · simp
      right_inv := fun A => by
        obtain ⟨⟨A, hA⟩, I⟩ := A
        simp }
  unfold transversalCount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_finset, mul_comm]

/-- For a graph, the transversals of its edge hypergraph are its vertex covers. -/
theorem transversalCount_edgeList {ε : Type*} [Fintype ε] (H : Hardness.EdgeList α ε) :
    transversalCount (fun g => ({H.src g, H.dst g} : Finset α)) =
      Nat.card {Y : Finset α // H.IsVertexCover Y} := by
  rw [transversalCount, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun T => by
    simp [Hardness.EdgeList.IsVertexCover])

/-! ### A valid instance -/

/-- Unary codes: vertex `i` gets position `some i`, edge `j` gets position `j`. -/
def unaryData (E : β → Finset α) : Data α β (Option α) β where
  edge := E
  codeV i := {some i}
  codeH j := {j}

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem unaryData_valid (E : β → Finset α) [Nonempty α] [Nonempty β] :
    (unaryData E).Valid where
  nonempty_index := inferInstance
  nonempty_edge := inferInstance
  codeV_injective i i' h := by simpa [unaryData] using h
  codeV_nonempty _ := by simp [unaryData]
  codeV_ne_full _ := ⟨none, by simp [unaryData]⟩
  codeH_injective j j' h := by simpa [unaryData] using h
  codeH_nonempty _ := by simp [unaryData]
  codeH_realized k := ⟨k, by simp [unaryData]⟩

/-- The count for the unary instance, with `s` vertices and `m` edges. -/
theorem card_resolving_unary (E : β → Finset α) [Nonempty α] [Nonempty β] :
    Nat.card {S : Finset (Vtx α β (Option α) β) //
        (Graph.vertexSystem (unaryData E).graph).Resolving S} =
      3 ^ (Fintype.card α + 1 + Fintype.card β) *
        ((2 ^ (2 * Fintype.card β) - 1) * 2 ^ Fintype.card α + transversalCount E) := by
  rw [Data.card_resolving (unaryData_valid E), Fintype.card_option]
  rfl

end Counting

end ProbMetricDimProof.BDM
