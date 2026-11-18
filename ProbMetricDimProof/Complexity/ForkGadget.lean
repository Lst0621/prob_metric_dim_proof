import ProbMetricDimProof.Complexity.GadgetGraph
import ProbMetricDimProof.Graph.LeafPairs

set_option backward.isDefEq.respectTransparency true

/-!
# Shared graph construction for edge and mixed counting reductions

Landmarks are independent and have two pendant leaves each. Each source edge
has two arms and a center. The two arm-center edges share a color; attachment
edges have private colors. Private vertex coordinates and incidence colors
determine the landmark adjacency code. Three spare coordinates guarantee
connectivity and leave room for padding.

This module proves the construction and its required leaf coupons. The full
characterizations are in `ForkEdgeResolving` and `ForkMixedResolving`, and
`EdgeMixedCompleteness` supplies the resulting counting complexity theorems.
-/

namespace ProbMetricDimProof.Hardness

open ProbMetricDimProof.Graph

attribute [local instance] Classical.propDecidable

abbrev ForkCore (α ε : Type*) := (α × Bool) ⊕ ((ε × Bool) ⊕ ε)
abbrev ForkColour (ε : Type*) := ε ⊕ (ε × Bool × Bool)
abbrev ForkCoordinate (α ε : Type*) (m : Nat) :=
  Option (ForkCore α ε ⊕ (ForkColour ε ⊕ Fin (m + 3)))
abbrev ForkVertex (α ε : Type*) (m : Nat) :=
  Option ((ForkCoordinate α ε m × Option Bool) ⊕ ForkCore α ε)

variable {α ε : Type*} {m : Nat}

abbrev forkConnector : ForkVertex α ε m := none
abbrev forkLandmark (i : ForkCoordinate α ε m) : ForkVertex α ε m := some (.inl (i, none))
abbrev forkLeaf (i : ForkCoordinate α ε m) (b : Bool) : ForkVertex α ε m :=
  some (.inl (i, some b))
abbrev forkCoreVertex (v : ForkCore α ε) : ForkVertex α ε m := some (.inr v)

abbrev forkChoice (a : α) (b : Bool) : ForkCore α ε := .inl (a, b)
abbrev forkArm (g : ε) (b : Bool) : ForkCore α ε := .inr (.inl (g, b))
abbrev forkCentre (g : ε) : ForkCore α ε := .inr (.inr g)

def forkColourIncident (D : EdgeList α ε) (c : ForkColour ε) (v : ForkCore α ε) : Prop :=
  match c with
  | .inl g => v = forkArm g false ∨ v = forkArm g true ∨ v = forkCentre g
  | .inr (g, b, t) => v = forkArm g b ∨ v = forkChoice (D.endpoint g b) t

def forkMissing (D : EdgeList α ε) (i : ForkCoordinate α ε m) (v : ForkCore α ε) : Prop :=
  match i with
  | none => True
  | some (.inl w) => v = w
  | some (.inr (.inl c)) => forkColourIncident D c v
  | some (.inr (.inr _)) => False

/-- Private coordinates distinguish every two core vertices. -/
theorem fork_core_eq_of_missing_iff (D : EdgeList α ε) (u v : ForkCore α ε)
    (h : ∀ i : ForkCoordinate α ε m, forkMissing D i u ↔ forkMissing D i v) : u = v := by
  exact ((h (some (.inl u))).mp rfl).symm

/-- The two arm-center edges have the same landmark adjacency signature.
This is a statement about codes; no distance or resolving characterization is
inferred from it alone. -/
theorem fork_centre_arm_missing (D : EdgeList α ε) (g : ε) (b : Bool)
    (i : ForkCoordinate α ε m) :
    (forkMissing D i (forkCentre g) ∧ forkMissing D i (forkArm g b)) ↔
      i = none ∨ i = some (.inr (.inl (.inl g))) := by
  rcases i with _ | (v | ((h | ⟨h, t, c⟩) | j))
  · simp [forkMissing]
  · rcases v with ⟨a, t⟩ | ⟨h, t⟩ | h <;>
      simp [forkMissing, forkCentre, forkArm]
  · cases b <;> simp [forkMissing, forkColourIncident, forkCentre, forkArm, eq_comm]
  · simp [forkMissing, forkColourIncident, forkCentre, forkArm, forkChoice]
  · simp [forkMissing]

def forkCoreSpoke (D : EdgeList α ε) : ForkCore α ε → ForkCore α ε → Prop
  | .inr (.inl (g, _)), .inr (.inr h) => g = h
  | .inr (.inl (g, b)), .inl (a, _) => D.endpoint g b = a
  | _, _ => False

def forkSpoke (D : EdgeList α ε) : ForkVertex α ε m → ForkVertex α ε m → Prop
  | none, some (.inl (_, none)) => True
  | some (.inl (i, none)), some (.inl (j, some _)) => i = j
  | some (.inl (i, none)), some (.inr v) => ¬ forkMissing D i v
  | some (.inr u), some (.inr v) => forkCoreSpoke D u v
  | _, _ => False

def forkGraph (D : EdgeList α ε) (m : Nat) : SimpleGraph (ForkVertex α ε m) where
  Adj u v := forkSpoke D u v ∨ forkSpoke D v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro u
    rcases u with _ | (⟨i, b⟩ | v)
    · simp [forkSpoke]
    · cases b <;> simp [forkSpoke]
    · rcases v with ⟨a, b⟩ | ⟨g, b⟩ | g <;> simp [forkSpoke, forkCoreSpoke]⟩

@[simp] theorem fork_connector_landmark (D : EdgeList α ε) (i : ForkCoordinate α ε m) :
    (forkGraph D m).Adj forkConnector (forkLandmark i) := Or.inl trivial

@[simp] theorem fork_landmark_leaf (D : EdgeList α ε) (i : ForkCoordinate α ε m) (b : Bool) :
    (forkGraph D m).Adj (forkLandmark i) (forkLeaf i b) := Or.inl rfl

@[simp] theorem fork_spare_core (D : EdgeList α ε) (j : Fin (m + 3)) (v : ForkCore α ε) :
    (forkGraph D m).Adj (forkLandmark (some (.inr (.inr j)))) (forkCoreVertex v) := by
  exact Or.inl (by simp [forkSpoke, forkMissing])

theorem forkGraph_connected (D : EdgeList α ε) (m : Nat) : (forkGraph D m).Connected := by
  have h : ∀ v : ForkVertex α ε m, (forkGraph D m).Reachable forkConnector v := by
    intro v
    rcases v with _ | (⟨i, b⟩ | v)
    · exact .rfl
    · cases b with
      | none => exact (fork_connector_landmark D i).reachable
      | some b =>
        exact (fork_connector_landmark D i).reachable.trans
          (fork_landmark_leaf D i b).reachable
    · let j : Fin (m + 3) := ⟨0, by omega⟩
      exact (fork_connector_landmark D (some (.inr (.inr j)))).reachable.trans
        (fork_spare_core D j v).reachable
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

theorem fork_leaf_adj_iff (D : EdgeList α ε) (i : ForkCoordinate α ε m) (b : Bool)
    (v : ForkVertex α ε m) : (forkGraph D m).Adj (forkLeaf i b) v ↔ v = forkLandmark i := by
  rcases v with _ | (⟨j, t⟩ | v)
  · simp [forkGraph, forkSpoke, forkLeaf, forkLandmark]
  · cases t <;> simp [forkGraph, forkSpoke, forkLeaf, forkLandmark]
  · simp [forkGraph, forkSpoke, forkLeaf, forkLandmark]

section Finite

variable [Fintype α] [Fintype ε] [DecidableEq α] [DecidableEq ε]

omit [DecidableEq α] [DecidableEq ε] in
theorem fork_leaf_degree (D : EdgeList α ε) (i : ForkCoordinate α ε m) (b : Bool) :
    (forkGraph D m).degree (forkLeaf i b) = 1 := by
  classical
  apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
  exact ⟨forkLandmark i, (fork_landmark_leaf D i b).symm,
    fun v hv => (fork_leaf_adj_iff D i b v).mp hv⟩

theorem fork_mixed_contains_leaves (D : EdgeList α ε) (S : Finset (ForkVertex α ε m))
    (hS : (mixedSystem (forkGraph D m)).Resolving S) : ∀ i b, forkLeaf i b ∈ S := by
  classical
  intro i b
  exact leaf_mem_of_mixedResolving _ (forkGraph_connected D m) hS (fork_leaf_degree D i b)

theorem fork_edge_hits_leaf_pairs (D : EdgeList α ε) (S : Finset (ForkVertex α ε m))
    (hS : (edgeSystem (forkGraph D m)).Resolving S) :
    ∀ i, forkLeaf i false ∈ S ∨ forkLeaf i true ∈ S := by
  classical
  intro i
  exact edge_resolving_hits_leaf_pair _ (forkGraph_connected D m)
    (by simp [forkLeaf]) (fork_leaf_degree D i false) (fork_leaf_degree D i true)
    (fork_landmark_leaf D i false).symm (fork_landmark_leaf D i true).symm hS

omit [DecidableEq α] [DecidableEq ε] in
theorem card_forkCoordinate :
    Fintype.card (ForkCoordinate α ε m) = 2 * Fintype.card α + 8 * Fintype.card ε + m + 4 := by
  simp [ForkCoordinate, ForkCore, ForkColour, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_option]
  omega

omit [DecidableEq α] [DecidableEq ε] in
theorem card_forkVertex :
    Fintype.card (ForkVertex α ε m) =
      3 * (2 * Fintype.card α + 8 * Fintype.card ε + m + 4) +
        2 * Fintype.card α + 3 * Fintype.card ε + 1 := by
  simp [ForkVertex, ForkCoordinate, ForkCore, ForkColour]
  omega

end Finite

end ProbMetricDimProof.Hardness
