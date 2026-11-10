import ProbMetricDimProof.Graph.Resolving

/-!
# Automorphisms fixing landmarks

Graph isomorphisms preserve vertex, edge and mixed distances. Consequently an
automorphism fixing every landmark gives any object the same code as its image.
A moved vertex or edge therefore obstructs the corresponding resolving property
(Lemma 2.2 of the manuscript). No connectedness or finiteness is required.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph homomorphism cannot increase extended distance. -/
theorem hom_edist_le (f : G →g H) (u v : V) :
    H.edist (f u) (f v) ≤ G.edist u v := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    calc
      H.edist (f u) (f v) ≤ (p.map f).length := (p.map f).edist_le
      _ = G.edist u v := by simpa only [Walk.length_map] using hp
  · rw [edist_eq_top_of_not_reachable hr]
    exact le_top

/-- Isomorphisms preserve extended graph distances, including disconnected pairs. -/
theorem iso_edist (f : G ≃g H) (u v : V) :
    H.edist (f u) (f v) = G.edist u v := by
  apply le_antisymm (hom_edist_le f.toHom u v)
  simpa using hom_edist_le f.symm.toHom (f u) (f v)

/-- Isomorphisms also preserve the natural-number graph distance. -/
theorem iso_dist (f : G ≃g H) (u v : V) :
    H.dist (f u) (f v) = G.dist u v :=
  congrArg ENat.toNat (iso_edist f u v)

@[simp]
theorem mapEdgeSet_edgeOfAdj (f : G ≃g H) {u v : V} (h : G.Adj u v) :
    f.mapEdgeSet (edgeOfAdj G h) = edgeOfAdj H (f.map_adj_iff.mpr h) := rfl

/-- Isomorphisms preserve distance from a vertex to an unordered edge. -/
theorem iso_edgeDist (f : G ≃g H) (s : V) (e : G.edgeSet) :
    edgeDist H (f s) (f.mapEdgeSet e) = edgeDist G s e := by
  obtain ⟨u, v, h, rfl⟩ := exists_edge_endpoints G e
  simp only [mapEdgeSet_edgeOfAdj, edgeDist_edgeOfAdj, iso_dist]

/-- The action of a graph isomorphism on mixed vertex/edge objects. -/
def mapMixedObject (f : G ≃g H) : MixedObject G → MixedObject H
  | .vertex v => .vertex (f v)
  | .edge e => .edge (f.mapEdgeSet e)

@[simp]
theorem mapMixedObject_vertex (f : G ≃g H) (v : V) :
    mapMixedObject f (.vertex v) = .vertex (f v) := rfl

@[simp]
theorem mapMixedObject_edge (f : G ≃g H) (e : G.edgeSet) :
    mapMixedObject f (.edge e) = .edge (f.mapEdgeSet e) := rfl

/-- Isomorphisms preserve all mixed observation distances. -/
theorem iso_mixed_dist (f : G ≃g H) (s : V) (x : MixedObject G) :
    (mixedSystem H).dist (f s) (mapMixedObject f x) = (mixedSystem G).dist s x := by
  cases x with
  | vertex v => exact iso_dist f s v
  | edge e => exact iso_edgeDist f s e

/-- Fixed landmarks see a vertex and its automorphic image at the same distance. -/
theorem vertex_code_eq_of_automorphism [DecidableEq V]
    (f : G ≃g G) (S : Finset V) (hfix : ∀ s ∈ S, f s = s)
    (v : V) (s : V) (hs : s ∈ S) : G.dist s (f v) = G.dist s v := by
  simpa only [hfix s hs] using iso_dist f s v

/-- Fixed landmarks see an edge and its automorphic image at the same distance. -/
theorem edge_code_eq_of_automorphism [DecidableEq V]
    (f : G ≃g G) (S : Finset V) (hfix : ∀ s ∈ S, f s = s)
    (e : G.edgeSet) (s : V) (hs : s ∈ S) :
    edgeDist G s (f.mapEdgeSet e) = edgeDist G s e := by
  simpa only [hfix s hs] using iso_edgeDist f s e

/-- The full mixed-code statement of the automorphism obstruction. -/
theorem mixed_code_eq_of_automorphism [DecidableEq V]
    (f : G ≃g G) (S : Finset V) (hfix : ∀ s ∈ S, f s = s)
    (x : MixedObject G) (s : V) (hs : s ∈ S) :
    (mixedSystem G).dist s (mapMixedObject f x) = (mixedSystem G).dist s x := by
  simpa only [hfix s hs] using iso_mixed_dist f s x

/-- Two distinct objects with equal codes rule out resolution. -/
theorem not_resolving_of_equal_codes {Obj : Type*} [DecidableEq V]
    (M : ResolverSystem V Obj) (S : Finset V) (x y : Obj) (hxy : x ≠ y)
    (hcodes : ∀ s ∈ S, M.dist s x = M.dist s y) : ¬ M.Resolving S := by
  intro hres
  obtain ⟨s, hs, hdist⟩ := hres x y hxy
  exact hdist (hcodes s hs)

/-- A moved vertex obstructs ordinary resolution by fixed landmarks. -/
theorem not_vertexResolving_of_automorphism [DecidableEq V]
    (f : G ≃g G) (S : Finset V) (hfix : ∀ s ∈ S, f s = s)
    (v : V) (hmoved : f v ≠ v) : ¬ (vertexSystem G).Resolving S := by
  apply not_resolving_of_equal_codes (vertexSystem G) S (f v) v hmoved
  exact vertex_code_eq_of_automorphism f S hfix v

/-- A moved edge obstructs edge resolution by fixed landmarks. -/
theorem not_edgeResolving_of_automorphism [DecidableEq V]
    (f : G ≃g G) (S : Finset V) (hfix : ∀ s ∈ S, f s = s)
    (e : G.edgeSet) (hmoved : f.mapEdgeSet e ≠ e) :
    ¬ (edgeSystem G).Resolving S := by
  apply not_resolving_of_equal_codes (edgeSystem G) S (f.mapEdgeSet e) e hmoved
  exact edge_code_eq_of_automorphism f S hfix e

/-- Any moved mixed object obstructs mixed resolution by fixed landmarks. -/
theorem not_mixedResolving_of_automorphism [DecidableEq V]
    (f : G ≃g G) (S : Finset V) (hfix : ∀ s ∈ S, f s = s)
    (x : MixedObject G) (hmoved : mapMixedObject f x ≠ x) : ¬ MixedResolving G S := by
  apply not_resolving_of_equal_codes (mixedSystem G) S (mapMixedObject f x) x hmoved
  exact mixed_code_eq_of_automorphism f S hfix x

/-- In particular, a moved edge obstructs mixed resolution. -/
theorem not_mixedResolving_of_moved_edge [DecidableEq V]
    (f : G ≃g G) (S : Finset V) (hfix : ∀ s ∈ S, f s = s)
    (e : G.edgeSet) (hmoved : f.mapEdgeSet e ≠ e) : ¬ MixedResolving G S := by
  apply not_mixedResolving_of_automorphism f S hfix (.edge e)
  intro heq
  exact hmoved (ResolverSystem.MixedObj.edge.inj heq)

/-- A moved vertex also obstructs mixed resolution. -/
theorem not_mixedResolving_of_moved_vertex [DecidableEq V]
    (f : G ≃g G) (S : Finset V) (hfix : ∀ s ∈ S, f s = s)
    (v : V) (hmoved : f v ≠ v) : ¬ MixedResolving G S := by
  apply not_mixedResolving_of_automorphism f S hfix (.vertex v)
  intro heq
  exact hmoved (ResolverSystem.MixedObj.vertex.inj heq)

end ProbMetricDimProof.Graph
