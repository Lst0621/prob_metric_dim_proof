import ProbMetricDimProof.Graph.Resolving
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finset.Sum

/-!
# Extended graph observations and blockwise resolution

Unlike the natural-distance interface, these systems retain infinity between
components. All three systems below use Mathlib's shortest-walk `edist`.
-/
namespace ProbMetricDimProof

/-- Observations that retain infinity for unreachable objects. -/
@[ext]
structure ExtendedResolverSystem (V Obj : Type*) where
  dist : V → Obj → ℕ∞

namespace ExtendedResolverSystem

variable {V Obj : Type*}

def Resolving (M : ExtendedResolverSystem V Obj) (S : Finset V) : Prop :=
  ∀ x y : Obj, x ≠ y → ∃ s ∈ S, M.dist s x ≠ M.dist s y

theorem resolving_upwardClosed (M : ExtendedResolverSystem V Obj) :
    UpwardClosed M.Resolving := by
  intro S T hST hS x y hxy
  obtain ⟨s, hs, hd⟩ := hS x y hxy
  exact ⟨s, hST hs, hd⟩

/-- The local condition on a component, using precisely the landmarks in it. -/
def BlockResolving {I : Type*} (M : ExtendedResolverSystem V Obj)
    (vertexBlock : V → I) (objectBlock : Obj → I) (S : Finset V) (i : I) : Prop :=
  ∀ x y, objectBlock x = i → objectBlock y = i → x ≠ y →
    ∃ s ∈ S, vertexBlock s = i ∧ M.dist s x ≠ M.dist s y

/-- A block has exactly one object to distinguish. Empty edge blocks are excluded. -/
def TrivialBlock {I : Type*} (objectBlock : Obj → I) (i : I) : Prop :=
  ∃ x, objectBlock x = i ∧ ∀ y, objectBlock y = i → y = x

/-- At most one trivial block is missed by the landmarks. -/
def AtMostOneMissedTrivial {I : Type*} (vertexBlock : V → I)
    (objectBlock : Obj → I) (S : Finset V) : Prop :=
  ∀ i j, TrivialBlock objectBlock i → TrivialBlock objectBlock j →
    (∀ s ∈ S, vertexBlock s ≠ i) → (∀ s ∈ S, vertexBlock s ≠ j) → i = j

/-- Lemma 5.1. The only geometric hypothesis says exactly which observations
are finite; it will be proved for each actual graph observation system below. -/
theorem resolving_iff_blockwise {I : Type*} (M : ExtendedResolverSystem V Obj)
    (vertexBlock : V → I) (objectBlock : Obj → I)
    (hfinite : ∀ s x, M.dist s x ≠ ⊤ ↔ vertexBlock s = objectBlock x)
    (S : Finset V) :
    M.Resolving S ↔
      (∀ i, M.BlockResolving vertexBlock objectBlock S i) ∧
        AtMostOneMissedTrivial vertexBlock objectBlock S := by
  classical
  have htop (s : V) (x : Obj) (h : vertexBlock s ≠ objectBlock x) :
      M.dist s x = ⊤ := by simpa using not_congr (hfinite s x) |>.mpr h
  constructor
  · intro h
    constructor
    · intro i x y hx hy hxy
      obtain ⟨s, hs, hd⟩ := h x y hxy
      refine ⟨s, hs, ?_, hd⟩
      by_contra hsi
      exact hd ((htop s x (by simpa [hx] using hsi)).trans
        (htop s y (by simpa [hy] using hsi)).symm)
    · intro i j hi hj hSi hSj
      obtain ⟨x, hx, _⟩ := hi
      obtain ⟨y, hy, _⟩ := hj
      by_contra hij
      have hxy : x ≠ y := by intro hxy; exact hij (hx.symm.trans (hxy ▸ hy))
      obtain ⟨s, hs, hd⟩ := h x y hxy
      exact hd ((htop s x (by simpa [hx] using hSi s hs)).trans
        (htop s y (by simpa [hy] using hSj s hs)).symm)
  · rintro ⟨hlocal, hmiss⟩ x y hxy
    by_cases hblock : objectBlock x = objectBlock y
    · obtain ⟨s, hs, _, hd⟩ :=
        hlocal (objectBlock x) x y rfl hblock.symm hxy
      exact ⟨s, hs, hd⟩
    · by_cases hxhit : ∃ s ∈ S, vertexBlock s = objectBlock x
      · obtain ⟨s, hs, hsb⟩ := hxhit
        exact ⟨s, hs, fun hd => (hfinite s x).mpr hsb
          (hd.trans (htop s y (by exact fun h => hblock (hsb.symm.trans h))))⟩
      · by_cases hyhit : ∃ s ∈ S, vertexBlock s = objectBlock y
        · obtain ⟨s, hs, hsb⟩ := hyhit
          refine ⟨s, hs, ?_⟩
          intro hd
          exact (hfinite s y).mpr hsb
            (hd.symm.trans (htop s x (by exact fun h => hblock (h.symm.trans hsb))))
        · have hxmiss : ∀ s ∈ S, vertexBlock s ≠ objectBlock x := by simpa using hxhit
          have hymiss : ∀ s ∈ S, vertexBlock s ≠ objectBlock y := by simpa using hyhit
          have htriv (z : Obj) (hzmiss : ∀ s ∈ S, vertexBlock s ≠ objectBlock z) :
              TrivialBlock objectBlock (objectBlock z) := by
            refine ⟨z, rfl, ?_⟩
            intro w hw
            by_contra hwz
            obtain ⟨s, hs, hsz, _⟩ := hlocal (objectBlock z) w z hw rfl hwz
            exact hzmiss s hs hsz
          exact False.elim (hblock (hmiss _ _ (htriv x hxmiss) (htriv y hymiss)
            hxmiss hymiss))

/-- Every object has a finite observation from the chosen landmarks. -/
def AllSeen (M : ExtendedResolverSystem V Obj) (S : Finset V) : Prop :=
  ∀ x, ∃ s ∈ S, M.dist s x ≠ ⊤

/-- A resolving set misses no object-containing block if no block is trivial. -/
theorem allSeen_of_resolving_no_trivial {I : Type*}
    (M : ExtendedResolverSystem V Obj) (vertexBlock : V → I) (objectBlock : Obj → I)
    (hfinite : ∀ s x, M.dist s x ≠ ⊤ ↔ vertexBlock s = objectBlock x)
    (htriv : ∀ i, ¬ TrivialBlock objectBlock i)
    {S : Finset V} (hS : M.Resolving S) : M.AllSeen S := by
  classical
  have hlocal := ((M.resolving_iff_blockwise vertexBlock objectBlock hfinite S).mp hS).1
  intro x
  by_contra h
  have hmiss : ∀ s ∈ S, vertexBlock s ≠ objectBlock x := by
    simpa only [AllSeen, not_exists, not_and, not_not, hfinite] using h
  apply htriv (objectBlock x)
  refine ⟨x, rfl, ?_⟩
  intro y hy
  by_contra hyx
  obtain ⟨s, hs, hsb, _⟩ := hlocal (objectBlock x) y x hy rfl hyx
  exact hmiss s hs hsb

end ExtendedResolverSystem

namespace Graph

open SimpleGraph

variable {V : Type*}

noncomputable def extendedEdgeDist (G : SimpleGraph V) (s : V) (e : G.edgeSet) : ℕ∞ :=
  Sym2.lift ⟨fun u v => min (G.edist s u) (G.edist s v), fun _ _ => min_comm _ _⟩ e.val

@[simp] theorem extendedEdgeDist_edgeOfAdj (G : SimpleGraph V) (s : V)
    {u v : V} (h : G.Adj u v) :
    extendedEdgeDist G s (edgeOfAdj G h) = min (G.edist s u) (G.edist s v) := rfl

noncomputable def extendedVertexSystem (G : SimpleGraph V) : ExtendedResolverSystem V V :=
  ⟨G.edist⟩

noncomputable def extendedEdgeSystem (G : SimpleGraph V) :
    ExtendedResolverSystem V G.edgeSet := ⟨extendedEdgeDist G⟩

noncomputable def extendedMixedSystem (G : SimpleGraph V) :
    ExtendedResolverSystem V (MixedObject G) where
  dist s x := match x with
    | .vertex v => G.edist s v
    | .edge e => extendedEdgeDist G s e

/-- The connected component containing an edge (both endpoints give the same value). -/
noncomputable def edgeComponent (G : SimpleGraph V) (e : G.edgeSet) :
    G.ConnectedComponent :=
  (exists_edge_endpoints G e).choose |> G.connectedComponentMk

@[simp] theorem edgeComponent_edgeOfAdj (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    edgeComponent G (edgeOfAdj G h) = G.connectedComponentMk u := by
  let hex := exists_edge_endpoints G (edgeOfAdj G h)
  have hab := hex.choose_spec.choose_spec.choose
  have he := hex.choose_spec.choose_spec.choose_spec
  change G.connectedComponentMk hex.choose = G.connectedComponentMk u
  have hval := congrArg Subtype.val he
  rcases Sym2.eq_iff.mp hval with hpair | hpair
  · exact congrArg G.connectedComponentMk hpair.1.symm
  · exact (ConnectedComponent.sound hab.reachable).trans
      (congrArg G.connectedComponentMk hpair.1.symm)

noncomputable def mixedComponent (G : SimpleGraph V) : MixedObject G → G.ConnectedComponent
  | .vertex v => G.connectedComponentMk v
  | .edge e => edgeComponent G e

 theorem extendedVertex_finite_iff (G : SimpleGraph V) (s x : V) :
    (extendedVertexSystem G).dist s x ≠ ⊤ ↔
      G.connectedComponentMk s = G.connectedComponentMk x := by
  exact G.edist_ne_top_iff_reachable.trans ConnectedComponent.eq.symm

 theorem extendedEdge_finite_iff (G : SimpleGraph V) (s : V) (e : G.edgeSet) :
    (extendedEdgeSystem G).dist s e ≠ ⊤ ↔
      G.connectedComponentMk s = edgeComponent G e := by
  obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
  have hc := ConnectedComponent.sound huv.reachable
  simp only [extendedEdgeSystem, extendedEdgeDist_edgeOfAdj, ne_eq,
    min_eq_top, not_and_or, edgeComponent_edgeOfAdj]
  change (G.edist s u ≠ ⊤ ∨ G.edist s v ≠ ⊤) ↔ _
  rw [edist_ne_top_iff_reachable, edist_ne_top_iff_reachable,
    ← ConnectedComponent.eq, ← ConnectedComponent.eq, ← hc, or_self]

 theorem extendedMixed_finite_iff (G : SimpleGraph V) (s : V) (x : MixedObject G) :
    (extendedMixedSystem G).dist s x ≠ ⊤ ↔
      G.connectedComponentMk s = mixedComponent G x := by
  cases x with
  | vertex v => exact extendedVertex_finite_iff G s v
  | edge e => exact extendedEdge_finite_iff G s e

/-- Lemma 5.1 for actual shortest-path vertex distances on an arbitrary graph. -/
theorem extendedVertex_resolving_iff_blockwise (G : SimpleGraph V) (S : Finset V) :
    (extendedVertexSystem G).Resolving S ↔
      (∀ c, (extendedVertexSystem G).BlockResolving G.connectedComponentMk
        G.connectedComponentMk S c) ∧
      ExtendedResolverSystem.AtMostOneMissedTrivial G.connectedComponentMk
        G.connectedComponentMk S :=
  ExtendedResolverSystem.resolving_iff_blockwise _ _ _ (extendedVertex_finite_iff G) S

/-- Lemma 5.1 for actual shortest-path edge distances; isolated vertices have no edge objects. -/
theorem extendedEdge_resolving_iff_blockwise (G : SimpleGraph V) (S : Finset V) :
    (extendedEdgeSystem G).Resolving S ↔
      (∀ c, (extendedEdgeSystem G).BlockResolving G.connectedComponentMk
        (edgeComponent G) S c) ∧
      ExtendedResolverSystem.AtMostOneMissedTrivial G.connectedComponentMk
        (edgeComponent G) S :=
  ExtendedResolverSystem.resolving_iff_blockwise _ _ _ (extendedEdge_finite_iff G) S

/-- Lemma 5.1 for actual shortest-path mixed distances. -/
theorem extendedMixed_resolving_iff_blockwise (G : SimpleGraph V) (S : Finset V) :
    (extendedMixedSystem G).Resolving S ↔
      (∀ c, (extendedMixedSystem G).BlockResolving G.connectedComponentMk
        (mixedComponent G) S c) ∧
      ExtendedResolverSystem.AtMostOneMissedTrivial G.connectedComponentMk
        (mixedComponent G) S :=
  ExtendedResolverSystem.resolving_iff_blockwise _ _ _ (extendedMixed_finite_iff G) S

/-- Distances from all vertices distinguish all vertex and edge objects. -/
theorem extendedMixed_codes_injective (G : SimpleGraph V)
    {X Y : MixedObject G}
    (h : ∀ s, (extendedMixedSystem G).dist s X = (extendedMixedSystem G).dist s Y) : X = Y := by
  cases X with
  | vertex x =>
    cases Y with
    | vertex y =>
      have hxy := h x
      simp only [extendedMixedSystem, SimpleGraph.edist_self] at hxy
      exact congrArg ResolverSystem.MixedObj.vertex (SimpleGraph.edist_eq_zero_iff.mp hxy.symm)
    | edge e =>
      obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
      have hu := h u
      have hv := h v
      simp only [extendedMixedSystem, extendedEdgeDist_edgeOfAdj,
        SimpleGraph.edist_self, zero_min, min_zero] at hu hv
      have hux : u = x := SimpleGraph.edist_eq_zero_iff.mp hu
      have hvx : v = x := SimpleGraph.edist_eq_zero_iff.mp hv
      exact False.elim (huv.ne (hux.trans hvx.symm))
  | edge e =>
    cases Y with
    | vertex y =>
      obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
      have hu := h u
      have hv := h v
      simp only [extendedMixedSystem, extendedEdgeDist_edgeOfAdj,
        SimpleGraph.edist_self, zero_min, min_zero] at hu hv
      have huy : u = y := SimpleGraph.edist_eq_zero_iff.mp hu.symm
      have hvy : v = y := SimpleGraph.edist_eq_zero_iff.mp hv.symm
      exact False.elim (huv.ne (huy.trans hvy.symm))
    | edge f =>
      obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
      obtain ⟨a, b, hab, rfl⟩ := exists_edge_endpoints G f
      have hu := h u
      have hv := h v
      simp only [extendedMixedSystem, extendedEdgeDist_edgeOfAdj,
        SimpleGraph.edist_self, zero_min, min_zero] at hu hv
      have hua : u = a ∨ u = b := by
        have hz : min (G.edist u a) (G.edist u b) = (⊥ : ℕ∞) := hu.symm
        simpa only [show (⊥ : ℕ∞) = 0 from rfl, SimpleGraph.edist_eq_zero_iff] using
          min_eq_bot.mp hz
      have hva : v = a ∨ v = b := by
        have hz : min (G.edist v a) (G.edist v b) = (⊥ : ℕ∞) := hv.symm
        simpa only [show (⊥ : ℕ∞) = 0 from rfl, SimpleGraph.edist_eq_zero_iff] using
          min_eq_bot.mp hz
      apply congrArg ResolverSystem.MixedObj.edge
      apply Subtype.ext
      apply Sym2.eq_iff.mpr
      rcases hua with hua | hub <;> rcases hva with hva | hvb
      · exact False.elim (huv.ne (hua.trans hva.symm))
      · exact Or.inl ⟨hua, hvb⟩
      · exact Or.inr ⟨hub, hva⟩
      · exact False.elim (huv.ne (hub.trans hvb.symm))


/-- Every finite graph, including a disconnected one, is resolved by all vertices. -/
theorem full_extendedMixed_resolving [Fintype V] (G : SimpleGraph V) :
    (extendedMixedSystem G).Resolving Finset.univ := by
  classical
  intro X Y hXY
  by_contra hsep
  apply hXY
  apply extendedMixed_codes_injective G
  intro s
  by_contra hdist
  exact hsep ⟨s, Finset.mem_univ s, hdist⟩

theorem full_extendedVertex_resolving [Fintype V] (G : SimpleGraph V) :
    (extendedVertexSystem G).Resolving Finset.univ := by
  intro x y hxy
  exact full_extendedMixed_resolving G (.vertex x) (.vertex y)
    (fun heq => hxy (ResolverSystem.MixedObj.vertex.inj heq))

theorem full_extendedEdge_resolving [Fintype V] (G : SimpleGraph V) :
    (extendedEdgeSystem G).Resolving Finset.univ := by
  intro x y hxy
  exact full_extendedMixed_resolving G (.edge x) (.edge y)
    (fun heq => hxy (ResolverSystem.MixedObj.edge.inj heq))

/-- An extended system whose observations are casts of natural observations
resolves exactly the same sets. -/
theorem extendedResolving_iff_of_dist_eq_coe {Obj : Type*}
    (E : ExtendedResolverSystem V Obj) (M : ResolverSystem V Obj)
    (h : ∀ s x, E.dist s x = M.dist s x) (S : Finset V) :
    E.Resolving S ↔ M.Resolving S := by
  simp only [ExtendedResolverSystem.Resolving, ResolverSystem.Resolving,
    ResolverSystem.Separates, h, ne_eq, Nat.cast_inj]

theorem extendedVertexSystem_dist_of_connected (G : SimpleGraph V) (hc : G.Connected)
    (s x : V) : (extendedVertexSystem G).dist s x = (vertexSystem G).dist s x :=
  (hc s x).coe_dist_eq_edist.symm

theorem extendedEdgeSystem_dist_of_connected (G : SimpleGraph V) (hc : G.Connected)
    (s : V) (e : G.edgeSet) :
    (extendedEdgeSystem G).dist s e = (edgeSystem G).dist s e := by
  obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
  change min (G.edist s u) (G.edist s v) = ((min (G.dist s u) (G.dist s v) : ℕ) : ℕ∞)
  rw [← (hc s u).coe_dist_eq_edist, ← (hc s v).coe_dist_eq_edist]
  exact (Nat.mono_cast.map_min).symm

theorem extendedMixedSystem_dist_of_connected (G : SimpleGraph V) (hc : G.Connected)
    (s : V) (x : MixedObject G) :
    (extendedMixedSystem G).dist s x = (mixedSystem G).dist s x := by
  cases x with
  | vertex v => exact extendedVertexSystem_dist_of_connected G hc s v
  | edge e => exact extendedEdgeSystem_dist_of_connected G hc s e

/-- On a connected graph, extended and natural vertex distances resolve the same sets. -/
theorem extendedVertex_resolving_iff_connected (G : SimpleGraph V) (hc : G.Connected)
    (S : Finset V) : (extendedVertexSystem G).Resolving S ↔ (vertexSystem G).Resolving S :=
  extendedResolving_iff_of_dist_eq_coe _ _ (extendedVertexSystem_dist_of_connected G hc) S

/-- On a connected graph, extended and natural edge distances resolve the same sets. -/
theorem extendedEdge_resolving_iff_connected (G : SimpleGraph V) (hc : G.Connected)
    (S : Finset V) : (extendedEdgeSystem G).Resolving S ↔ (edgeSystem G).Resolving S :=
  extendedResolving_iff_of_dist_eq_coe _ _ (extendedEdgeSystem_dist_of_connected G hc) S

/-- On a connected graph, extended and natural mixed distances resolve the same sets. -/
theorem extendedMixed_resolving_iff_connected (G : SimpleGraph V) (hc : G.Connected)
    (S : Finset V) : (extendedMixedSystem G).Resolving S ↔ MixedResolving G S :=
  extendedResolving_iff_of_dist_eq_coe _ _ (extendedMixedSystem_dist_of_connected G hc) S

end Graph
end ProbMetricDimProof
