import ProbMetricDimProof.Graph.DisjointUnion

/-!
# Lemma 5.1 with each component as its own graph

`UnionNotion.resolving_iff_blockwise` states the blockwise condition with
distances in the whole graph. Here each block is identified with resolution in
the induced component graph `C.toSimpleGraph`, using the natural distances of
that connected graph, as in the manuscript.
-/

namespace ProbMetricDimProof

namespace ExtendedResolverSystem

variable {V Obj V' Obj' I : Type*}

/-- A block is resolved exactly when a system that embeds onto that block, with the same
distances, resolves the corresponding landmarks. -/
theorem blockResolving_iff_of_embedding (M : ExtendedResolverSystem V Obj)
    (M' : ExtendedResolverSystem V' Obj') (vertexBlock : V → I) (objectBlock : Obj → I) (i : I)
    (g : V' → V) (hg : ∀ v, vertexBlock v = i ↔ ∃ v', g v' = v)
    (f : Obj' → Obj) (hf : Function.Injective f) (hfr : ∀ x, objectBlock x = i ↔ ∃ x', f x' = x)
    (hdist : ∀ s x, M'.dist s x = M.dist (g s) (f x))
    (S : Finset V) (T : Finset V') (hT : ∀ s, s ∈ T ↔ g s ∈ S) :
    M.BlockResolving vertexBlock objectBlock S i ↔ M'.Resolving T := by
  constructor
  · intro h x y hxy
    obtain ⟨s, hs, hsi, hd⟩ :=
      h (f x) (f y) ((hfr _).mpr ⟨x, rfl⟩) ((hfr _).mpr ⟨y, rfl⟩) (hf.ne hxy)
    obtain ⟨s', rfl⟩ := (hg s).mp hsi
    exact ⟨s', (hT s').mpr hs, by rwa [hdist, hdist]⟩
  · intro h x y hx hy hxy
    obtain ⟨x', rfl⟩ := (hfr x).mp hx
    obtain ⟨y', rfl⟩ := (hfr y).mp hy
    obtain ⟨s', hs', hd⟩ := h x' y' (fun h' => hxy (congrArg f h'))
    exact ⟨g s', (hT s').mp hs', (hg _).mpr ⟨s', rfl⟩, by rwa [hdist, hdist] at hd⟩

end ExtendedResolverSystem

namespace Graph

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem exists_lift_walk (C : G.ConnectedComponent) {u v : V} (p : G.Walk u v)
    (hu : u ∈ C) (hv : v ∈ C) :
    ∃ q : C.toSimpleGraph.Walk ⟨u, hu⟩ ⟨v, hv⟩, q.length = p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons a w b h p ih =>
    have hw : w ∈ C := C.mem_supp_of_adj_mem_supp hu h
    obtain ⟨q, hq⟩ := ih hw hv
    exact ⟨Walk.cons (show C.toSimpleGraph.Adj ⟨a, hu⟩ ⟨w, hw⟩ from h) q, by simp [hq]⟩

/-- Distances inside a connected component agree with distances in the whole graph. -/
theorem toSimpleGraph_edist (C : G.ConnectedComponent) (u v : C) :
    C.toSimpleGraph.edist u v = G.edist u v := by
  apply le_antisymm
  · by_cases h : G.edist u v = ⊤
    · rw [h]
      exact le_top
    · obtain ⟨p, hp⟩ := (edist_ne_top_iff_reachable.mp h).exists_walk_length_eq_edist
      obtain ⟨q, hq⟩ := exists_lift_walk C p u.2 v.2
      calc C.toSimpleGraph.edist u v ≤ q.length := edist_le q
        _ = G.edist u v := by rw [hq, hp]
  · obtain ⟨q, hq⟩ := (C.connected_toSimpleGraph.preconnected u v).exists_walk_length_eq_edist
    calc G.edist u v ≤ (q.map C.toSimpleGraph_hom).length := edist_le _
      _ = C.toSimpleGraph.edist u v := by rw [Walk.length_map, hq]

private theorem vertex_range (C : G.ConnectedComponent) (v : V) :
    G.connectedComponentMk v = C ↔ ∃ v' : C, v'.val = v :=
  ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨v', hv'⟩ => hv' ▸ v'.2⟩

/-- The edges of the component graph, as edges of the whole graph. -/
def componentEdge (C : G.ConnectedComponent) : C.toSimpleGraph.edgeSet → G.edgeSet :=
  C.toSimpleGraph_hom.mapEdgeSet

theorem componentEdge_injective (C : G.ConnectedComponent) :
    Function.Injective (componentEdge C) :=
  Hom.mapEdgeSet.injective _ Subtype.val_injective

theorem componentEdge_edgeOfAdj (C : G.ConnectedComponent) {u v : C}
    (h : C.toSimpleGraph.Adj u v) :
    componentEdge C (edgeOfAdj _ h) = edgeOfAdj G (show G.Adj u v from h) := rfl

private theorem edge_range (C : G.ConnectedComponent) (e : G.edgeSet) :
    edgeComponent G e = C ↔ ∃ e', componentEdge C e' = e := by
  obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
  rw [edgeComponent_edgeOfAdj]
  constructor
  · intro hu
    have hv : v ∈ C := C.mem_supp_of_adj_mem_supp hu huv
    exact ⟨edgeOfAdj C.toSimpleGraph (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv, rfl⟩
  · rintro ⟨e', he'⟩
    obtain ⟨u', v', huv', rfl⟩ := exists_edge_endpoints _ e'
    rw [componentEdge_edgeOfAdj] at he'
    have hval := congrArg Subtype.val he'
    rcases Sym2.eq_iff.mp hval with hpair | hpair
    · rw [← hpair.1]
      exact u'.2
    · rw [← hpair.2]
      exact v'.2

private theorem edge_dist (C : G.ConnectedComponent) (s : C) (e : C.toSimpleGraph.edgeSet) :
    extendedEdgeDist C.toSimpleGraph s e = extendedEdgeDist G s (componentEdge C e) := by
  obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints _ e
  rw [componentEdge_edgeOfAdj, extendedEdgeDist_edgeOfAdj, extendedEdgeDist_edgeOfAdj,
    toSimpleGraph_edist, toSimpleGraph_edist]

/-- The vertices and edges of the component graph, as mixed objects of the whole graph. -/
def componentMixed (C : G.ConnectedComponent) : MixedObject C.toSimpleGraph → MixedObject G
  | .vertex v => .vertex v.val
  | .edge e => .edge (componentEdge C e)

theorem componentMixed_injective (C : G.ConnectedComponent) :
    Function.Injective (componentMixed C) := by
  rintro (x | x) (y | y) h <;> simp only [componentMixed, ResolverSystem.MixedObj.vertex.injEq,
    ResolverSystem.MixedObj.edge.injEq, reduceCtorEq] at h
  · exact congrArg _ (Subtype.val_injective h)
  · exact congrArg _ (componentEdge_injective C h)

private theorem mixed_range (C : G.ConnectedComponent) (x : MixedObject G) :
    mixedComponent G x = C ↔ ∃ x', componentMixed C x' = x := by
  cases x with
  | vertex v =>
    refine (vertex_range C v).trans ⟨fun ⟨v', hv'⟩ => ⟨.vertex v', hv' ▸ rfl⟩, ?_⟩
    rintro ⟨(v' | e'), h⟩
    · exact ⟨v', ResolverSystem.MixedObj.vertex.inj h⟩
    · cases h
  | edge e =>
    refine (edge_range C e).trans ⟨fun ⟨e', he'⟩ => ⟨.edge e', he' ▸ rfl⟩, ?_⟩
    rintro ⟨(v' | e'), h⟩
    · cases h
    · exact ⟨e', ResolverSystem.MixedObj.edge.inj h⟩

/-- One block of Lemma 5.1, read as resolution in the component graph itself. Here `T` is the
trace `S ∩ V(C)` of the landmark set on the component. -/
theorem UnionNotion.blockResolving_iff_component (q : UnionNotion) (G : SimpleGraph V)
    (C : G.ConnectedComponent) (S : Finset V) (T : Finset C) (hT : ∀ s : C, s ∈ T ↔ s.val ∈ S) :
    (q.system G).BlockResolving G.connectedComponentMk (q.component G) S C ↔
      (q.connectedSystem C.toSimpleGraph).Resolving T := by
  rw [← q.resolving_iff_connectedSystem _ C.connected_toSimpleGraph]
  cases q with
  | standard =>
    exact ExtendedResolverSystem.blockResolving_iff_of_embedding _ _ _ _ C Subtype.val
      (vertex_range C) Subtype.val Subtype.val_injective (vertex_range C)
      (fun s x => toSimpleGraph_edist C s x) S T hT
  | edge =>
    exact ExtendedResolverSystem.blockResolving_iff_of_embedding _ _ _ _ C Subtype.val
      (vertex_range C) (componentEdge C) (componentEdge_injective C) (edge_range C)
      (fun s e => edge_dist C s e) S T hT
  | mixed =>
    refine ExtendedResolverSystem.blockResolving_iff_of_embedding _ _ _ _ C Subtype.val
      (vertex_range C) (componentMixed C) (componentMixed_injective C) (mixed_range C)
      ?_ S T hT
    rintro s (x | e)
    · exact toSimpleGraph_edist C s x
    · exact edge_dist C s e

/-- Lemma 5.1 in the manuscript's form: `S` resolves `G` exactly when its trace on every
component resolves that component, as a connected graph, and at most one single-object
component is missed. -/
theorem UnionNotion.resolving_iff_components (q : UnionNotion) (G : SimpleGraph V)
    (S : Finset V) (T : ∀ C : G.ConnectedComponent, Finset C)
    (hT : ∀ (C : G.ConnectedComponent) (s : C), s ∈ T C ↔ s.val ∈ S) :
    (q.system G).Resolving S ↔
      (∀ C : G.ConnectedComponent, (q.connectedSystem C.toSimpleGraph).Resolving (T C)) ∧
        ExtendedResolverSystem.AtMostOneMissedTrivial G.connectedComponentMk
          (q.component G) S := by
  rw [q.resolving_iff_blockwise G S]
  simp only [q.blockResolving_iff_component G _ S _ (hT _)]

end Graph

end ProbMetricDimProof
