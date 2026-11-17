import ProbMetricDimProof.Graph.Resolving
import ProbMetricDimProof.Graph.UniversalVertices
import ProbMetricDimProof.Complexity.PairLumping
import ProbMetricDimProof.Complexity.RequiredBlock

/-!
# The vertex-cover gadget graph

From an edge list `src g -- dst g` on a vertex type `α`, indexed by `ε`, and a
number `m` of landmark pairs, build a graph with

* a hub adjacent to every other vertex, so all distances are at most `2`;
* landmark pairs `(inl i, b)`, non-adjacent twins, with distinct pairs
  completely joined;
* two choice vertices `(inr (inl x), b)` for each `x : α`;
* two gadget vertices `(inr (inr g), b)` for each edge `g`; the vertex with
  `b = false` is joined to both choice vertices of `src g`, the one with
  `b = true` to both choice vertices of `dst g`.

Each non-landmark vertex is non-adjacent exactly to the landmark pairs listed
by its code.  Codes are distinct and have at least two entries, except that
both vertices of a gadget share the code of the edge.  A set is resolving iff
it meets every landmark pair and, for every edge, meets the gadget pair or a
choice pair of an endpoint.
-/

namespace ProbMetricDimProof.Hardness

open ProbMetricDimProof.Graph

/-- An edge list without loops; parallel edges are allowed. -/
structure EdgeList (α ε : Type*) where
  src : ε → α
  dst : ε → α
  src_ne_dst : ∀ g, src g ≠ dst g

namespace EdgeList

variable {α ε : Type*}

/-- The endpoint attached to the gadget vertex with the given flag. -/
def endpoint (D : EdgeList α ε) (g : ε) : Bool → α
  | false => D.src g
  | true => D.dst g

@[simp] theorem endpoint_false (D : EdgeList α ε) (g : ε) : D.endpoint g false = D.src g := rfl
@[simp] theorem endpoint_true (D : EdgeList α ε) (g : ε) : D.endpoint g true = D.dst g := rfl

/-- `X` meets every edge. -/
def IsVertexCover (D : EdgeList α ε) (X : Finset α) : Prop :=
  ∀ g, D.src g ∈ X ∨ D.dst g ∈ X

end EdgeList

/-- Landmark codes: the landmark pairs a non-landmark vertex is not adjacent to. -/
structure LandmarkCode (α ε : Type*) (m : Nat) where
  code : (α × Bool) ⊕ ε → Finset (Fin m)
  injective : Function.Injective code
  two_le_card : ∀ k, 2 ≤ (code k).card

/-- Pair labels: landmark pairs, then choice pairs and gadget pairs. -/
abbrev PairLabel (α ε : Type*) (m : Nat) := Fin m ⊕ (α ⊕ ε)

/-- Vertices: the hub `none`, and two vertices `some (p, b)` per pair label. -/
abbrev GadgetVertex (α ε : Type*) (m : Nat) := Option (PairLabel α ε m × Bool)

variable {α ε : Type*} {m : Nat}

/-- Choice vertices have individual codes; both gadget vertices share one. -/
def codeKey : (α ⊕ ε) × Bool → (α × Bool) ⊕ ε
  | (Sum.inl x, b) => Sum.inl (x, b)
  | (Sum.inr g, _) => Sum.inr g

@[simp] theorem codeKey_inl (x : α) (b : Bool) :
    codeKey ((Sum.inl x : α ⊕ ε), b) = Sum.inl (x, b) := rfl
@[simp] theorem codeKey_inr (g : ε) (b : Bool) :
    codeKey ((Sum.inr g : α ⊕ ε), b) = (Sum.inr g : (α × Bool) ⊕ ε) := rfl

/-- Adjacency of the gadget graph. -/
def gadgetAdj (D : EdgeList α ε) (c : LandmarkCode α ε m) :
    GadgetVertex α ε m → GadgetVertex α ε m → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => True
  | some (Sum.inl i, _), some (Sum.inl j, _) => i ≠ j
  | some (Sum.inl i, _), some (Sum.inr q, b) => i ∉ c.code (codeKey (q, b))
  | some (Sum.inr q, b), some (Sum.inl i, _) => i ∉ c.code (codeKey (q, b))
  | some (Sum.inr (Sum.inr g), b), some (Sum.inr (Sum.inl x), _) => D.endpoint g b = x
  | some (Sum.inr (Sum.inl x), _), some (Sum.inr (Sum.inr g), b) => D.endpoint g b = x
  | some (Sum.inr (Sum.inl _), _), some (Sum.inr (Sum.inl _), _) => False
  | some (Sum.inr (Sum.inr _), _), some (Sum.inr (Sum.inr _), _) => False

/-- The gadget graph. -/
def gadgetGraph (D : EdgeList α ε) (c : LandmarkCode α ε m) :
    SimpleGraph (GadgetVertex α ε m) where
  Adj := gadgetAdj D c
  symm := by
    constructor
    intro u v h
    rcases u with _ | ⟨(i | x | g), b⟩ <;> rcases v with _ | ⟨(j | y | g'), b'⟩ <;>
      simp only [gadgetAdj] at h ⊢ <;> first | trivial | exact Ne.symm h
  loopless := by
    constructor
    intro u h
    rcases u with _ | ⟨(i | x | g), b⟩ <;> simp [gadgetAdj] at h

@[simp]
theorem gadgetGraph_adj (D : EdgeList α ε) (c : LandmarkCode α ε m) (u v : GadgetVertex α ε m) :
    (gadgetGraph D c).Adj u v ↔ gadgetAdj D c u v := Iff.rfl

theorem gadget_hub_universal (D : EdgeList α ε) (c : LandmarkCode α ε m) :
    IsUniversalVertex (gadgetGraph D c) none := by
  intro v hv
  rcases v with _ | v
  · exact absurd rfl hv
  · simp [gadgetAdj]

theorem gadgetGraph_connected (D : EdgeList α ε) (c : LandmarkCode α ε m) :
    (gadgetGraph D c).Connected :=
  connected_of_universal_vertex _ (gadget_hub_universal D c)

section Distance

variable {V : Type*} (G : SimpleGraph V) {h : V} (hh : IsUniversalVertex G h)
include hh

open Classical in
/-- With a universal vertex, distance is `0`, `1`, or `2`. -/
theorem dist_eq_of_universal (u v : V) :
    G.dist u v = if u = v then 0 else if G.Adj u v then 1 else 2 := by
  split_ifs with huv hadj
  · subst huv; exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  · have hconn := connected_of_universal_vertex G hh
    have hne0 : G.dist u v ≠ 0 := fun h0 => huv (hconn.dist_eq_zero_iff.mp h0)
    have hne1 : G.dist u v ≠ 1 := fun h1 => hadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
    have hu : u ≠ h := fun hu => hadj (hu ▸ hh v (fun hv => huv (hu.trans hv.symm)))
    have hv : v ≠ h := fun hv => hadj (hv ▸ (hh u hu).symm)
    have hle : G.dist u v ≤ 2 :=
      SimpleGraph.dist_le ((SimpleGraph.Walk.nil.cons (hh v hv)).cons (hh u hu).symm)
    omega

/-- A vertex outside `{x, y}` with the same adjacency to both sees equal distances. -/
theorem dist_eq_of_adj_iff {s x y : V} (hsx : s ≠ x) (hsy : s ≠ y)
    (hadj : G.Adj s x ↔ G.Adj s y) : G.dist s x = G.dist s y := by
  rw [dist_eq_of_universal G hh, dist_eq_of_universal G hh, if_neg hsx, if_neg hsy]
  by_cases hx : G.Adj s x
  · rw [if_pos hx, if_pos (hadj.mp hx)]
  · rw [if_neg hx, if_neg (fun hy => hx (hadj.mpr hy))]

end Distance

variable (D : EdgeList α ε) (c : LandmarkCode α ε m)

open Classical in
theorem gadget_dist (u v : GadgetVertex α ε m) :
    (gadgetGraph D c).dist u v = if u = v then 0 else if gadgetAdj D c u v then 1 else 2 := by
  convert dist_eq_of_universal _ (gadget_hub_universal D c) u v using 3
  exact Iff.rfl

/-! ### Distances from a landmark -/

theorem landmark_dist_hub (i : Fin m) (b : Bool) :
    (gadgetGraph D c).dist (some (Sum.inl i, b)) none = 1 := by
  rw [gadget_dist]; simp [gadgetAdj]

theorem landmark_dist_landmark (i j : Fin m) (b b' : Bool) :
    (gadgetGraph D c).dist (some (Sum.inl i, b)) (some (Sum.inl j, b')) =
      if i = j then (if b = b' then 0 else 2) else 1 := by
  rw [gadget_dist]
  by_cases hij : i = j
  · subst hij; by_cases hb : b = b' <;> simp [gadgetAdj, hb]
  · simp [gadgetAdj, hij]

theorem landmark_dist_other (i : Fin m) (b : Bool) (q : α ⊕ ε) (b' : Bool) :
    (gadgetGraph D c).dist (some (Sum.inl i, b)) (some (Sum.inr q, b')) =
      if i ∈ c.code (codeKey (q, b')) then 2 else 1 := by
  rw [gadget_dist]
  by_cases hi : i ∈ c.code (codeKey (q, b')) <;> simp [gadgetAdj, hi]

/-- Landmarks distinguish every pair of vertices except the two vertices of a
gadget. -/
theorem eq_or_gadget_twins_of_landmarks (sel : Fin m → Bool) (x y : GadgetVertex α ε m)
    (h : ∀ i, (gadgetGraph D c).dist (some (Sum.inl i, sel i)) x =
      (gadgetGraph D c).dist (some (Sum.inl i, sel i)) y) :
    x = y ∨ ∃ g b, x = some (Sum.inr (Sum.inr g), b) ∧ y = some (Sum.inr (Sum.inr g), !b) := by
  have hcode : ∀ k, (c.code k).Nonempty := fun k =>
    Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) (c.two_le_card k))
  have hcode2 : ∀ k (j : Fin m), ∃ i ∈ c.code k, i ≠ j := fun k j =>
    Finset.exists_mem_ne (lt_of_lt_of_le (by norm_num) (c.two_le_card k)) j
  -- a landmark vertex against a non-landmark vertex
  have hland_other : ∀ (j : Fin m) (b : Bool) (q : α ⊕ ε) (b' : Bool),
      ¬ ∀ i, (gadgetGraph D c).dist (some (Sum.inl i, sel i)) (some (Sum.inl j, b)) =
        (gadgetGraph D c).dist (some (Sum.inl i, sel i)) (some (Sum.inr q, b')) := by
    intro j b q b' hall
    obtain ⟨i, hi, hij⟩ := hcode2 (codeKey (q, b')) j
    have := hall i
    rw [landmark_dist_landmark, landmark_dist_other, if_neg hij, if_pos hi] at this
    omega
  have hhub_land : ∀ (j : Fin m) (b : Bool),
      ¬ ∀ i, (gadgetGraph D c).dist (some (Sum.inl i, sel i)) none =
        (gadgetGraph D c).dist (some (Sum.inl i, sel i)) (some (Sum.inl j, b)) := by
    intro j b hall
    have := hall j
    rw [landmark_dist_hub, landmark_dist_landmark, if_pos rfl] at this
    split_ifs at this; omega
  have hhub_other : ∀ (q : α ⊕ ε) (b : Bool),
      ¬ ∀ i, (gadgetGraph D c).dist (some (Sum.inl i, sel i)) none =
        (gadgetGraph D c).dist (some (Sum.inl i, sel i)) (some (Sum.inr q, b)) := by
    intro q b hall
    obtain ⟨i, hi⟩ := hcode (codeKey (q, b))
    have := hall i
    rw [landmark_dist_hub, landmark_dist_other, if_pos hi] at this
    omega
  rcases x with _ | ⟨(j | q), b⟩ <;> rcases y with _ | ⟨(j' | q'), b'⟩
  · exact Or.inl rfl
  · exact absurd h (hhub_land j' b')
  · exact absurd h (hhub_other q' b')
  · exact absurd (fun i => (h i).symm) (hhub_land j b)
  · -- two landmarks
    by_cases hjj : j = j'
    · subst hjj
      by_cases hbb : b = b'
      · exact Or.inl (by rw [hbb])
      · have := h j
        rw [landmark_dist_landmark, landmark_dist_landmark, if_pos rfl, if_pos rfl] at this
        cases b <;> cases b' <;> cases hs : sel j <;> simp [hs] at this hbb
    · have := h j
      rw [landmark_dist_landmark, landmark_dist_landmark, if_pos rfl, if_neg hjj] at this
      split_ifs at this; omega
  · exact absurd h (hland_other j b q' b')
  · exact absurd (fun i => (h i).symm) (hhub_other q b)
  · exact absurd (fun i => (h i).symm) (hland_other j' b' q b)
  · -- two non-landmark vertices: equal codes
    have hcodes : c.code (codeKey (q, b)) = c.code (codeKey (q', b')) := by
      ext i
      have := h i
      rw [landmark_dist_other, landmark_dist_other] at this
      by_cases h1 : i ∈ c.code (codeKey (q, b)) <;> by_cases h2 : i ∈ c.code (codeKey (q', b'))
      · exact iff_of_true h1 h2
      · rw [if_pos h1, if_neg h2] at this; omega
      · rw [if_neg h1, if_pos h2] at this; omega
      · exact iff_of_false h1 h2
    have hkey := c.injective hcodes
    rcases q with x | g <;> rcases q' with x' | g'
    · simp only [codeKey_inl, Sum.inl.injEq, Prod.mk.injEq] at hkey
      obtain ⟨rfl, rfl⟩ := hkey
      exact Or.inl rfl
    · simp at hkey
    · simp at hkey
    · simp only [codeKey_inr, Sum.inr.injEq] at hkey
      subst hkey
      by_cases hbb : b = b'
      · exact Or.inl (by rw [hbb])
      · refine Or.inr ⟨g, b, rfl, ?_⟩
        cases b <;> cases b' <;> first | rfl | exact absurd rfl hbb

/-! ### The resolving criterion -/

/-- The pair label of a vertex; the hub has none. -/
def pairOf : GadgetVertex α ε m → Option (PairLabel α ε m) := Option.map Prod.fst

theorem pairOf_eq_some (v : GadgetVertex α ε m) (p : PairLabel α ε m) :
    pairOf v = some p ↔ ∃ b, v = some (p, b) := by
  rcases v with _ | ⟨p', b⟩
  · simp [pairOf]
  · simp only [pairOf, Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro rfl; exact ⟨b, rfl, rfl⟩
    · rintro ⟨_, rfl, rfl⟩; rfl

theorem mem_blocksHit_pairOf [Fintype α] [Fintype ε] [DecidableEq α] [DecidableEq ε]
    (S : Finset (GadgetVertex α ε m)) (p : PairLabel α ε m) :
    p ∈ blocksHit pairOf S ↔ ∃ b, some (p, b) ∈ S := by
  rw [mem_blocksHit]
  constructor
  · rintro ⟨v, hv, hvp⟩
    obtain ⟨b, rfl⟩ := (pairOf_eq_some v p).mp hvp
    exact ⟨b, hv⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, hb, (pairOf_eq_some _ p).mpr ⟨b, rfl⟩⟩

/-- Every edge has its gadget pair or an endpoint choice pair chosen. -/
def coverConstraint (U : Finset (α ⊕ ε)) : Prop :=
  ∀ g, Sum.inr g ∈ U ∨ Sum.inl (D.src g) ∈ U ∨ Sum.inl (D.dst g) ∈ U

theorem coverConstraint_upwardClosed : UpwardClosed (coverConstraint D) := by
  intro U W hUW hU g
  rcases hU g with h | h | h
  · exact Or.inl (hUW h)
  · exact Or.inr (Or.inl (hUW h))
  · exact Or.inr (Or.inr (hUW h))

theorem coverConstraint_univ [Fintype α] [Fintype ε] :
    coverConstraint D Finset.univ := fun _ => Or.inl (Finset.mem_univ _)

open Classical in
/-- Distances to the two vertices of a gadget from a choice vertex. -/
theorem choice_dist_gadget (x : α) (b : Bool) (g : ε) (b' : Bool) :
    (gadgetGraph D c).dist (some (Sum.inr (Sum.inl x), b)) (some (Sum.inr (Sum.inr g), b')) =
      if D.endpoint g b' = x then 1 else 2 := by
  rw [gadget_dist]
  by_cases hx : D.endpoint g b' = x <;> simp [gadgetAdj, hx]

theorem gadget_resolving_iff_explicit [Fintype α] [Fintype ε]
    (S : Finset (GadgetVertex α ε m)) :
    (vertexSystem (gadgetGraph D c)).Resolving S ↔
      (∀ i, ∃ b, some (Sum.inl i, b) ∈ S) ∧
        ∀ g, (∃ b, some (Sum.inr (Sum.inr g), b) ∈ S) ∨
          (∃ b, some (Sum.inr (Sum.inl (D.src g)), b) ∈ S) ∨
            (∃ b, some (Sum.inr (Sum.inl (D.dst g)), b) ∈ S) := by
  have hu := gadget_hub_universal D c
  have hconn := gadgetGraph_connected D c
  constructor
  · intro hres
    constructor
    · intro i
      by_contra hno
      push Not at hno
      obtain ⟨s, hs, hsep⟩ := hres (some (Sum.inl i, false)) (some (Sum.inl i, true))
        (by simp)
      apply hsep
      have hsx : s ≠ some (Sum.inl i, false) := fun he => hno false (he ▸ hs)
      have hsy : s ≠ some (Sum.inl i, true) := fun he => hno true (he ▸ hs)
      apply dist_eq_of_adj_iff _ hu hsx hsy
      rcases s with _ | ⟨(j | q), b⟩ <;> simp [gadgetAdj]
    · intro g
      by_contra hno
      push Not at hno
      obtain ⟨hg, hsrc, hdst⟩ := hno
      obtain ⟨s, hs, hsep⟩ := hres (some (Sum.inr (Sum.inr g), false))
        (some (Sum.inr (Sum.inr g), true)) (by simp)
      apply hsep
      have hsx : s ≠ some (Sum.inr (Sum.inr g), false) := fun he => hg false (he ▸ hs)
      have hsy : s ≠ some (Sum.inr (Sum.inr g), true) := fun he => hg true (he ▸ hs)
      apply dist_eq_of_adj_iff _ hu hsx hsy
      rcases s with _ | ⟨(j | x | g'), b⟩
      · simp [gadgetAdj]
      · simp [gadgetAdj]
      · have h1 : D.src g ≠ x := fun he => hsrc b (he ▸ hs)
        have h2 : D.dst g ≠ x := fun he => hdst b (he ▸ hs)
        simp [gadgetAdj, h1, h2]
      · simp [gadgetAdj]
  · rintro ⟨hland, hcover⟩ x y hxy
    choose sel hsel using hland
    by_contra hnone
    have hall : ∀ s ∈ S, (gadgetGraph D c).dist s x = (gadgetGraph D c).dist s y := by
      intro s hs
      by_contra hne
      exact hnone ⟨s, hs, hne⟩
    rcases eq_or_gadget_twins_of_landmarks D c sel x y
        (fun i => hall _ (hsel i)) with hxy' | ⟨g, b, rfl, rfl⟩
    · exact hxy hxy'
    rcases hcover g with ⟨b', hb'⟩ | ⟨b', hb'⟩ | ⟨b', hb'⟩
    · have := hall _ hb'
      cases b <;> cases b' <;> simp [SimpleGraph.dist_self, hconn.dist_eq_zero_iff] at this
        <;> exact absurd (hconn.dist_eq_zero_iff.mp this.symm) (by simp)
    · have := hall _ hb'
      rw [choice_dist_gadget, choice_dist_gadget] at this
      have hne := D.src_ne_dst g
      cases b <;> simp [hne.symm] at this
    · have := hall _ hb'
      rw [choice_dist_gadget, choice_dist_gadget] at this
      have hne := D.src_ne_dst g
      cases b <;> simp [hne] at this

instance [Fintype α] [Fintype ε] [DecidableEq α] [DecidableEq ε] :
    DecidablePred (coverConstraint D) := fun U => by
  unfold coverConstraint
  infer_instance

theorem gadget_resolving_iff [Fintype α] [Fintype ε] [DecidableEq α] [DecidableEq ε]
    (S : Finset (GadgetVertex α ε m)) :
    (vertexSystem (gadgetGraph D c)).Resolving S ↔
      requireLeft m (coverConstraint D) (blocksHit pairOf S) := by
  rw [gadget_resolving_iff_explicit]
  unfold requireLeft coverConstraint
  simp only [Finset.mem_toRight, mem_blocksHit_pairOf]

end ProbMetricDimProof.Hardness
