import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs

/-!
# Basic resolving-family definitions

This file keeps the graph-specific layer out of the probabilistic argument.
A resolving notion is represented by an object type `Obj`, a finite vertex type
`V`, and a distance function from vertices to objects.
-/

namespace ProbMetricDimProof

open scoped BigOperators

/-- A finite metric-observation system.  For ordinary metric dimension, `Obj`
is the vertex type.  For edge metric dimension, `Obj` is the edge type.  For
mixed metric dimension, `Obj` is the disjoint sum of vertices and edges. -/
structure ResolverSystem (V Obj : Type*) where
  dist : V -> Obj -> Nat

namespace ResolverSystem

variable {V Obj : Type*} [DecidableEq V]

/-- A finite set of vertices separates two objects if some chosen vertex sees
different distances to them. -/
def Separates (M : ResolverSystem V Obj) (S : Finset V) (x y : Obj) : Prop :=
  ∃ s, s ∈ S ∧ M.dist s x ≠ M.dist s y

/-- A finite set of vertices resolves all distinct objects. -/
def Resolving (M : ResolverSystem V Obj) (S : Finset V) : Prop :=
  ∀ x y : Obj, x ≠ y -> Separates M S x y

omit [DecidableEq V] in
theorem resolving_mono (M : ResolverSystem V Obj) {S T : Finset V}
    (hST : S ⊆ T) (hS : M.Resolving S) : M.Resolving T := by
  intro x y hxy
  rcases hS x y hxy with ⟨s, hsS, hsneq⟩
  exact ⟨s, hST hsS, hsneq⟩

/-- Generic mixed object type, once the edge type has already been chosen. -/
inductive MixedObj (V E : Type*) where
  | vertex : V -> MixedObj V E
  | edge : E -> MixedObj V E
deriving DecidableEq

/-- Build a mixed resolver system from vertex-object and edge-object distances. -/
def mixedSystem (V E : Type*) (vertexDist : V -> V -> Nat)
    (edgeDist : V -> E -> Nat) : ResolverSystem V (MixedObj V E) where
  dist s
    | MixedObj.vertex v => vertexDist s v
    | MixedObj.edge e => edgeDist s e

end ResolverSystem

/-- Upward-closed families are the abstract resolving families used by the
coupon-collector formula. -/
def UpwardClosed {V : Type*} (A : Finset V -> Prop) : Prop :=
  ∀ {S T : Finset V}, S ⊆ T -> A S -> A T

namespace ResolverSystem

variable {V Obj : Type*}

theorem resolving_upwardClosed (M : ResolverSystem V Obj) :
    UpwardClosed M.Resolving := by
  intro S T hST hS
  exact resolving_mono M hST hS

end ResolverSystem

/-- Non-resolving `k`-subsets for an abstract absorbing/resolving family. -/
noncomputable def nonResolvingSubsets (V : Type*) [Fintype V] [DecidableEq V]
    (A : Finset V -> Prop) [DecidablePred A] (k : Nat) : Finset (Finset V) :=
  ((Finset.univ : Finset V).powersetCard k).filter fun S => ¬ A S

/-- The number `N_k` of non-resolving `k`-subsets. -/
noncomputable def nonResolvingCount (V : Type*) [Fintype V] [DecidableEq V]
    (A : Finset V -> Prop) [DecidablePred A] (k : Nat) : Nat :=
  (nonResolvingSubsets V A k).card

/-- The with-replacement coupon-collector weight at level `k`. -/
noncomputable def couponWeight (n k : Nat) : Rat :=
  (n : Rat) / ((n - k : Nat) : Rat)

/-- The closed-form right-hand side for probabilistic dimension with replacement.

The sum runs over `k = 0, ..., n - 1`, where `n = Fintype.card V`.
-/
noncomputable def pdimClosedForm (V : Type*) [Fintype V] [DecidableEq V]
    (A : Finset V -> Prop) [DecidablePred A] : Rat :=
  let n := Fintype.card V
  Finset.sum (Finset.range n) fun k =>
    couponWeight n k *
      ((nonResolvingCount V A k : Nat) : Rat) /
        ((Nat.choose n k : Nat) : Rat)

theorem pdimClosedForm_congr
    {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Finset V -> Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ S, A S ↔ B S) :
    pdimClosedForm V A = pdimClosedForm V B := by
  unfold pdimClosedForm nonResolvingCount nonResolvingSubsets
  apply Finset.sum_congr rfl
  intro j _hj
  have hsets :
      ((Finset.univ : Finset V).powersetCard j).filter (fun S => ¬ A S) =
        ((Finset.univ : Finset V).powersetCard j).filter (fun S => ¬ B S) := by
    ext S
    simp [h S]
  rw [hsets]

end ProbMetricDimProof
