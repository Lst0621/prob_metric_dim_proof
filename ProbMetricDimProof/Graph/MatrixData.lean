import ProbMetricDimProof.Graph.Resolving
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Finite data for certified resolving matrices

Rows enumerate the vertices first, then the edges; columns enumerate the
possible landmark vertices. The certificate consists entirely of finite
checks on adjacency and natural-number entries, so it can be checked by
kernel computation without computing graph distances directly.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph

variable {n m : Nat}

/-- The complete vertex/edge observation table, with objects as rows. -/
def matrixSystem (D : Fin (n + m) → Fin n → Nat) :
    ResolverSystem (Fin n) (Fin (n + m)) := ⟨fun s x => D x s⟩

def vertexMatrixSystem (D : Fin (n + m) → Fin n → Nat) :
    ResolverSystem (Fin n) (Fin n) := ⟨fun s x => D (Fin.castAdd m x) s⟩

def edgeMatrixSystem (D : Fin (n + m) → Fin n → Nat) :
    ResolverSystem (Fin n) (Fin m) := ⟨fun s e => D (Fin.natAdd n e) s⟩

def matrixResolves (D : Fin (n + m) → Fin n → Nat) (S : Finset (Fin n)) : Prop :=
  (matrixSystem D).Resolving S

def vertexMatrixResolves (D : Fin (n + m) → Fin n → Nat) (S : Finset (Fin n)) : Prop :=
  (vertexMatrixSystem D).Resolving S

def edgeMatrixResolves (D : Fin (n + m) → Fin n → Nat) (S : Finset (Fin n)) : Prop :=
  (edgeMatrixSystem D).Resolving S

instance matrixResolves_decidable (D : Fin (n + m) → Fin n → Nat) :
    DecidablePred (matrixResolves D) := fun S =>
  inferInstanceAs (Decidable (∀ x y : Fin (n + m), x ≠ y → ∃ s ∈ S, D x s ≠ D y s))

instance vertexMatrixResolves_decidable (D : Fin (n + m) → Fin n → Nat) :
    DecidablePred (vertexMatrixResolves D) := fun S =>
  inferInstanceAs (Decidable (∀ x y : Fin n, x ≠ y →
    ∃ s ∈ S, D (Fin.castAdd m x) s ≠ D (Fin.castAdd m y) s))

instance edgeMatrixResolves_decidable (D : Fin (n + m) → Fin n → Nat) :
    DecidablePred (edgeMatrixResolves D) := fun S =>
  inferInstanceAs (Decidable (∀ x y : Fin m, x ≠ y →
    ∃ s ∈ S, D (Fin.natAdd n x) s ≠ D (Fin.natAdd n y) s))

/-- A canonical way to list claimed landmark subsets as finite bit masks. -/
def subsetOfMask (n mask : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun v => mask.testBit v.val

/-- Sufficient finite checks to identify the entire table with the actual
vertex and edge distances of `G`, including complete, unique edge labels. -/
structure DistanceMatrixCertificate (G : SimpleGraph (Fin n))
    (ends : Fin m → Fin n × Fin n) (D : Fin (n + m) → Fin n → Nat) : Prop where
  positive : 0 < n
  zero : ∀ u v, D (Fin.castAdd m u) v = 0 ↔ u = v
  predecessor : ∀ u v, u ≠ v → ∃ w, G.Adj u w ∧
    D (Fin.castAdd m w) v + 1 = D (Fin.castAdd m u) v
  edge_lipschitz : ∀ u w v, G.Adj u w →
    D (Fin.castAdd m u) v ≤ D (Fin.castAdd m w) v + 1
  edge_valid : ∀ e, G.Adj (ends e).1 (ends e).2
  edge_complete : ∀ u v, G.Adj u v →
    ∃ e, s(u, v) = s((ends e).1, (ends e).2)
  edge_unique : ∀ e f, s((ends e).1, (ends e).2) = s((ends f).1, (ends f).2) → e = f
  edge_distances : ∀ e s, D (Fin.natAdd n e) s =
    min (D (Fin.castAdd m (ends e).1) s) (D (Fin.castAdd m (ends e).2) s)

end ProbMetricDimProof.Graph
