import ProbMetricDimProof.Complexity.GadgetGraph
import ProbMetricDimProof.Graph.LeafPairs
import Mathlib.Tactic.DeriveFintype

/-! The shared graph for vertex, edge, and mixed resolution. Each source edge
has two test vertices. Unused centres can be added at the hub for padding. -/

namespace ProbMetricDimProof.Hardness.Unified

open ProbMetricDimProof.Graph SimpleGraph

inductive Centre (α ε : Type*) (m : Nat) where
  | anchor (x : α) (b : Bool)
  | shield (x : α)
  | test (g : ε)
  | spare (i : Fin (m + 2))
  deriving DecidableEq, Fintype

inductive Core (α ε : Type*) (m : Nat) where
  | hub
  | centre (c : Centre α ε m)
  | choice (x : α)
  | probe (g : ε) (b : Bool)
  deriving DecidableEq, Fintype

abbrev Vertex (α ε : Type*) (m : Nat) := Core α ε m ⊕ (Centre α ε m × Bool)

variable {α ε : Type*} {m : Nat}

instance : Nonempty (Core α ε m) := ⟨.hub⟩

theorem exists_other_spare (c : Centre α ε m) :
    ∃ i : Fin (m + 2), (Centre.spare i : Centre α ε m) ≠ c := by
  let i₀ : Fin (m + 2) := ⟨0, by omega⟩
  let i₁ : Fin (m + 2) := ⟨1, by omega⟩
  by_cases h : Centre.spare i₀ = c
  · refine ⟨i₁, fun h' => ?_⟩
    have he : i₀ = i₁ := Centre.spare.inj (h.trans h'.symm)
    simp [i₀, i₁] at he
  · exact ⟨i₀, h⟩

abbrev hub : Vertex α ε m := .inl .hub
abbrev centre (c : Centre α ε m) : Vertex α ε m := .inl (.centre c)
abbrev choice (x : α) : Vertex α ε m := .inl (.choice x)
abbrev probe (g : ε) (b : Bool) : Vertex α ε m := .inl (.probe g b)
abbrev leaf (c : Centre α ε m) (b : Bool) : Vertex α ε m := .inr (c, b)

/-- An indexed incidence family with two distinguished vertices in each edge. The
indices allow repeated edges, including repeated test gadgets for one source edge. -/
structure Source (α ε : Type*) extends EdgeList α ε where
  incident : ε → α → Prop
  src_incident : ∀ g, incident g (src g)
  dst_incident : ∀ g, incident g (dst g)

/-- Ordinary source edges, viewed as two-element incidence sets. -/
def Source.ofEdgeList (D : EdgeList α ε) : Source α ε where
  toEdgeList := D
  incident g x := x = D.src g ∨ x = D.dst g
  src_incident _ := Or.inl rfl
  dst_incident _ := Or.inr rfl

/-- A copy of each choice for each value of the flag. An original edge is hit
whenever a copy of one of its endpoints is chosen. -/
def Source.paired (D : EdgeList α ε) : Source (α × Bool) ε where
  src g := (D.src g, false)
  dst g := (D.dst g, false)
  src_ne_dst g h := D.src_ne_dst g (congrArg Prod.fst h)
  incident g x := x.1 = D.src g ∨ x.1 = D.dst g
  src_incident _ := Or.inl rfl
  dst_incident _ := Or.inr rfl

theorem Source.exists_incident_ne (D : Source α ε) (g : ε) (x : α) :
    ∃ y, y ≠ x ∧ D.incident g y := by
  by_cases h : D.src g = x
  · exact ⟨D.dst g, fun he => D.src_ne_dst g (h.trans he.symm), D.dst_incident g⟩
  · exact ⟨D.src g, h, D.src_incident g⟩

variable (D : Source α ε)

def coreSpoke : Core α ε m → Core α ε m → Prop
  | .hub, .centre _ => True
  | .choice x, .centre (.anchor y _) => x = y
  | .centre (.shield x), .centre (.anchor y _) => x = y
  | .probe g _, .centre (.test h) => g = h
  | .probe g _, .centre (.shield x) => D.incident g x
  | .probe g true, .choice x => D.incident g x
  | _, _ => False

def spoke : Vertex α ε m → Vertex α ε m → Prop
  | .inl u, .inl v => coreSpoke D u v
  | .inl (.centre c), .inr (d, _) => c = d
  | _, _ => False

def graph : SimpleGraph (Vertex α ε m) where
  Adj u v := spoke D u v ∨ spoke D v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    rintro (u | ⟨c, b⟩)
    · cases u with
      | centre c => cases c <;> simp [spoke, coreSpoke]
      | probe g b => cases b <;> simp [spoke, coreSpoke]
      | hub | choice => simp [spoke, coreSpoke]
    · simp [spoke]⟩

@[simp] theorem hub_centre_adj (c : Centre α ε m) :
    (graph D).Adj hub (centre c) := Or.inl trivial

@[simp] theorem choice_anchor_adj (x : α) (b : Bool) :
    (graph (m := m) D).Adj (choice x) (centre (.anchor x b)) := Or.inl rfl

@[simp] theorem probe_centre_adj (g : ε) (b : Bool) :
    (graph (m := m) D).Adj (probe g b) (centre (.test g)) := Or.inl rfl

@[simp] theorem probe_shield_adj (g : ε) (b : Bool) (x : α) :
    (graph (m := m) D).Adj (probe g b) (centre (.shield x)) ↔ D.incident g x := by
  cases b <;> simp [graph, spoke, coreSpoke]

@[simp] theorem probe_choice_adj (g : ε) (b : Bool) (x : α) :
    (graph (m := m) D).Adj (probe g b) (choice x) ↔ b = true ∧ D.incident g x := by
  cases b <;> simp [graph, spoke, coreSpoke]

@[simp] theorem leaf_adj_iff (c : Centre α ε m) (b : Bool) (v : Vertex α ε m) :
    (graph D).Adj (leaf c b) v ↔ v = centre c := by
  rcases v with (v | ⟨d, dflag⟩)
  · cases v <;> simp [graph, spoke, eq_comm]
  · simp [graph, spoke]

theorem leaf_centre_adj (c : Centre α ε m) (b : Bool) :
    (graph D).Adj (leaf c b) (centre c) := (leaf_adj_iff D c b _).mpr rfl

theorem connected : (graph (m := m) D).Connected := by
  have h : ∀ u : Vertex α ε m, (graph D).Reachable hub u := by
    rintro (u | ⟨c, b⟩)
    · cases u with
      | hub => exact .rfl
      | centre c => exact (hub_centre_adj D c).reachable
      | choice x =>
        exact (hub_centre_adj D (.anchor x false)).reachable.trans
          (choice_anchor_adj D x false).symm.reachable
      | probe g b =>
        exact (hub_centre_adj D (.test g)).reachable.trans
          (probe_centre_adj D g b).symm.reachable
    · exact (hub_centre_adj D c).reachable.trans (leaf_centre_adj D c b).symm.reachable
  exact ⟨fun x y => (h x).symm.trans (h y)⟩

/-- The extra neighbours of the first test vertex are exactly the endpoints. -/
theorem probe_true_adj_iff (g : ε) (v : Vertex α ε m) :
    (graph D).Adj (probe g true) v ↔
      (graph D).Adj (probe g false) v ∨ ∃ x, v = choice x ∧ D.incident g x := by
  rcases v with (v | ⟨c, b⟩)
  · cases v with
    | centre c => cases c <;> simp [graph, spoke, coreSpoke]
    | hub | choice | probe => simp [graph, spoke, coreSpoke]
  · simp [graph, spoke]

/-- Every neighbour of a choice vertex is also adjacent to its shield. -/
theorem choice_neighbour_adj_shield (x : α) (v : Vertex α ε m)
    (h : (graph D).Adj (choice x) v) : (graph D).Adj v (centre (.shield x)) := by
  rcases v with (v | ⟨c, b⟩)
  · cases v with
    | centre c =>
        cases c <;> simp_all [graph, spoke, coreSpoke]
    | probe g b => cases b <;> simp_all [graph, spoke, coreSpoke]
    | hub | choice => simp [graph, spoke, coreSpoke] at h
  · simp [graph, spoke] at h

/-- The centres adjacent to both test vertices are the test centre and the two
endpoint shields. Neither kind is adjacent to a choice of an endpoint. -/
theorem probe_neighbour_not_adj_choice (g : ε) (x : α) (v : Vertex α ε m)
    (h : (graph D).Adj (probe g false) v) : ¬ (graph D).Adj (choice x) v := by
  rcases v with (v | ⟨c, b⟩)
  · cases v with
    | centre c => cases c <;> simp_all [graph, spoke, coreSpoke]
    | hub | choice | probe => simp [graph, spoke, coreSpoke] at h
  · simp [graph, spoke] at h

private theorem next_step {V : Type*} (G : SimpleGraph V) (hc : G.Connected) {u v : V}
    (hne : u ≠ v) : ∃ w, G.Adj u w ∧ G.dist w v + 1 = G.dist u v := by
  obtain ⟨p, _, hp⟩ := hc.exists_path_of_dist u v
  have hn : ¬ p.Nil := Walk.not_nil_of_ne hne
  refine ⟨p.snd, p.adj_snd hn, ?_⟩
  have htail : p.tail.length = G.dist p.snd v := length_eq_dist_of_subwalk hp
    ((p.isSubwalk_drop 1) : p.tail.IsSubwalk p)
  rw [← htail, p.length_tail_add_one hn, hp]

private theorem shield_dist_le (x : α) (w : Vertex α ε m) (hne : w ≠ choice x) :
    (graph D).dist w (centre (.shield x)) ≤ (graph D).dist w (choice x) := by
  obtain ⟨u, hu, he⟩ := next_step (graph D) (connected D) hne.symm
  have hshield := choice_neighbour_adj_shield D x u hu
  have htri := (connected D).dist_triangle (u := w) (v := u) (w := centre (.shield x))
  rw [dist_eq_one_iff_adj.mpr hshield, SimpleGraph.dist_comm (u := w) (v := u), he,
    SimpleGraph.dist_comm (u := choice x) (v := w)] at htri
  exact htri

/-- A vertex other than a test vertex or an endpoint sees equal test distances. -/
theorem probe_dist_eq (g : ε) (w : Vertex α ε m)
    (ha : w ≠ probe g true) (hb : w ≠ probe g false)
    (hx : ∀ x, D.incident g x → w ≠ choice x) :
    (graph D).dist w (probe g true) = (graph D).dist w (probe g false) := by
  have hdist (v u : Vertex α ε m) (hv : (graph D).Adj v u) :
      (graph D).dist w v ≤ (graph D).dist w u + 1 := by
    have hh := (connected D).dist_triangle (u := w) (v := u) (w := v)
    simpa only [dist_eq_one_iff_adj.mpr hv.symm] using hh
  have hfirst : (graph D).dist w (probe g true) ≤ (graph D).dist w (probe g false) := by
    obtain ⟨u, hu, he⟩ := next_step (graph D) (connected D) hb.symm
    rw [SimpleGraph.dist_comm (u := w) (v := probe g false), ← he,
      SimpleGraph.dist_comm (u := u) (v := w)]
    exact hdist _ _ ((probe_true_adj_iff D g u).mpr (Or.inl hu))
  have hsecond : (graph D).dist w (probe g false) ≤ (graph D).dist w (probe g true) := by
    obtain ⟨u, hu, he⟩ := next_step (graph D) (connected D) ha.symm
    rw [SimpleGraph.dist_comm (u := w) (v := probe g true), ← he,
      SimpleGraph.dist_comm (u := u) (v := w)]
    rcases (probe_true_adj_iff D g u).mp hu with hu | ⟨x, rfl, hi⟩
    · exact hdist _ _ hu
    · exact (hdist _ _ ((probe_shield_adj D g false x).mpr hi)).trans
        (Nat.add_le_add_right (shield_dist_le D x w (hx x hi)) 1)
  exact le_antisymm hfirst hsecond

end ProbMetricDimProof.Hardness.Unified
