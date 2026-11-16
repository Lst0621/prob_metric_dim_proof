import ProbMetricDimProof.PDim.Basic
import ProbMetricDimProof.PDim.ResolvingPolynomial
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Graph-distance systems for standard, edge and mixed resolution

Edges are unordered adjacent pairs, so orientation is absent from the object
type.  The natural-number distance API is used on connected graphs.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph

variable {V : Type*}

/-- The edge joining two adjacent vertices, as an element of the edge set. -/
def edgeOfAdj (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : G.edgeSet :=
  ⟨s(u, v), h⟩

/-- Distance to an unordered edge is the minimum of the endpoint distances. -/
noncomputable def edgeDist (G : SimpleGraph V) (s : V) (e : G.edgeSet) : Nat :=
  Sym2.lift ⟨fun u v => min (G.dist s u) (G.dist s v), fun _ _ => min_comm _ _⟩ e.val

@[simp]
theorem edgeDist_edgeOfAdj (G : SimpleGraph V) (s : V) {u v : V} (h : G.Adj u v) :
    edgeDist G s (edgeOfAdj G h) = min (G.dist s u) (G.dist s v) := rfl

theorem exists_edge_endpoints (G : SimpleGraph V) (e : G.edgeSet) :
    ∃ u v, ∃ h : G.Adj u v, e = edgeOfAdj G h := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf u v => exact ⟨u, v, he, rfl⟩

noncomputable def vertexSystem (G : SimpleGraph V) : ResolverSystem V V :=
  ⟨G.dist⟩

noncomputable def edgeSystem (G : SimpleGraph V) : ResolverSystem V G.edgeSet :=
  ⟨edgeDist G⟩

noncomputable def mixedSystem (G : SimpleGraph V) :
    ResolverSystem V (ResolverSystem.MixedObj V G.edgeSet) :=
  ResolverSystem.mixedSystem V G.edgeSet G.dist (edgeDist G)

abbrev MixedObject (G : SimpleGraph V) := ResolverSystem.MixedObj V G.edgeSet

def MixedResolving (G : SimpleGraph V) (S : Finset V) : Prop :=
  (mixedSystem G).Resolving S

noncomputable def mixedPDimClosedForm [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Rat := by
  classical
  exact pdimClosedForm V (MixedResolving G)

noncomputable def mixedResolvingPolynomial [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Polynomial Int := by
  classical
  exact resolvingPolynomial V (MixedResolving G)

@[simp]
theorem mixed_dist_vertex (G : SimpleGraph V) (s v : V) :
    (mixedSystem G).dist s (.vertex v) = G.dist s v := rfl

@[simp]
theorem mixed_dist_edge (G : SimpleGraph V) (s : V) (e : G.edgeSet) :
    (mixedSystem G).dist s (.edge e) = edgeDist G s e := rfl

/-- Distances from all vertices distinguish all vertex and edge objects. -/
theorem mixed_codes_injective (G : SimpleGraph V) (hconn : G.Connected)
    {X Y : MixedObject G}
    (h : ∀ s, (mixedSystem G).dist s X = (mixedSystem G).dist s Y) : X = Y := by
  cases X with
  | vertex x =>
    cases Y with
    | vertex y =>
      have hxy := h x
      simp only [mixed_dist_vertex, SimpleGraph.dist_self] at hxy
      exact congrArg ResolverSystem.MixedObj.vertex (hconn.dist_eq_zero_iff.mp hxy.symm)
    | edge e =>
      obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
      have hu := h u
      have hv := h v
      simp only [mixed_dist_vertex, mixed_dist_edge, edgeDist_edgeOfAdj,
        SimpleGraph.dist_self, Nat.zero_min, Nat.min_zero] at hu hv
      have hux : u = x := hconn.dist_eq_zero_iff.mp hu
      have hvx : v = x := hconn.dist_eq_zero_iff.mp hv
      exact False.elim (huv.ne (hux.trans hvx.symm))
  | edge e =>
    cases Y with
    | vertex y =>
      obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
      have hu := h u
      have hv := h v
      simp only [mixed_dist_vertex, mixed_dist_edge, edgeDist_edgeOfAdj,
        SimpleGraph.dist_self, Nat.zero_min, Nat.min_zero] at hu hv
      have huy : u = y := hconn.dist_eq_zero_iff.mp hu.symm
      have hvy : v = y := hconn.dist_eq_zero_iff.mp hv.symm
      exact False.elim (huv.ne (huy.trans hvy.symm))
    | edge f =>
      obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
      obtain ⟨a, b, hab, rfl⟩ := exists_edge_endpoints G f
      have hu := h u
      have hv := h v
      simp only [mixed_dist_edge, edgeDist_edgeOfAdj,
        SimpleGraph.dist_self, Nat.zero_min, Nat.min_zero] at hu hv
      have hua : u = a ∨ u = b := by
        simpa only [Nat.min_eq_zero_iff, hconn.dist_eq_zero_iff] using hu.symm
      have hva : v = a ∨ v = b := by
        simpa only [Nat.min_eq_zero_iff, hconn.dist_eq_zero_iff] using hv.symm
      apply congrArg ResolverSystem.MixedObj.edge
      apply Subtype.ext
      apply Sym2.eq_iff.mpr
      rcases hua with hua | hub <;> rcases hva with hva | hvb
      · exact False.elim (huv.ne (hua.trans hva.symm))
      · exact Or.inl ⟨hua, hvb⟩
      · exact Or.inr ⟨hub, hva⟩
      · exact False.elim (huv.ne (hub.trans hvb.symm))

/-- Distance to a mixed object satisfies the usual triangle inequality. -/
theorem mixed_dist_triangle (G : SimpleGraph V) (hconn : G.Connected)
    (s x : V) (X : MixedObject G) :
    (mixedSystem G).dist s X ≤ G.dist s x + (mixedSystem G).dist x X := by
  cases X with
  | vertex v => exact hconn.dist_triangle
  | edge e =>
    obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
    simp only [mixed_dist_edge, edgeDist_edgeOfAdj]
    have hu : G.dist s u ≤ G.dist s x + G.dist x u := hconn.dist_triangle
    have hv : G.dist s v ≤ G.dist s x + G.dist x v := hconn.dist_triangle
    omega

theorem full_mixed_resolving [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) :
    MixedResolving G Finset.univ := by
  classical
  intro X Y hXY
  by_contra hsep
  apply hXY
  apply mixed_codes_injective G hconn
  intro s
  by_contra hdist
  exact hsep ⟨s, Finset.mem_univ s, hdist⟩

theorem full_vertex_resolving [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) :
    (vertexSystem G).Resolving Finset.univ := by
  intro x y hxy
  exact full_mixed_resolving G hconn (.vertex x) (.vertex y)
    (fun heq => hxy (ResolverSystem.MixedObj.vertex.inj heq))

theorem full_edge_resolving [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) :
    (edgeSystem G).Resolving Finset.univ := by
  intro e f hef
  exact full_mixed_resolving G hconn (.edge e) (.edge f)
    (fun heq => hef (ResolverSystem.MixedObj.edge.inj heq))

end ProbMetricDimProof.Graph
