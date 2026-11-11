import ProbMetricDimProof.Graph.Isomorphism
import ProbMetricDimProof.Graph.Path

/-! # Recognizing paths from small resolving sets -/

namespace ProbMetricDimProof.Graph

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A graph is a path when it is isomorphic to the path of the same finite order. -/
def IsPathGraph (G : SimpleGraph V) : Prop := Nonempty (G ≃g pathGraph (Fintype.card V))

omit [Fintype V] in
theorem vertex_resolving_singleton_iff (G : SimpleGraph V) (root : V) :
    (vertexSystem G).Resolving {root} ↔ Function.Injective (G.dist root) := by
  constructor
  · intro h x y hd
    by_contra hxy
    obtain ⟨s, hs, hne⟩ := h x y hxy
    exact hne (Finset.mem_singleton.mp hs ▸ hd)
  · intro h x y hxy
    exact ⟨root, by simp, fun heq => hxy (h heq)⟩

omit [Fintype V] [DecidableEq V] in
theorem exists_distance_predecessor (G : SimpleGraph V) (hc : G.Connected)
    (root y : V) (hy : 0 < G.dist root y) :
    ∃ x, G.Adj x y ∧ G.dist root x + 1 = G.dist root y := by
  obtain ⟨p, _, hp⟩ := hc.exists_path_of_dist y root
  have hyn : y ≠ root := by intro h; simp [h] at hy
  have hn : ¬ p.Nil := Walk.not_nil_of_ne hyn
  have hadj := p.adj_snd hn
  have htail : p.tail.length = G.dist p.snd root :=
    length_eq_dist_of_subwalk hp ((Walk.isSubwalk_drop p 1) : p.tail.IsSubwalk p)
  have hlen := p.length_tail_add_one hn
  refine ⟨p.snd, hadj.symm, ?_⟩
  simpa only [hp, htail, SimpleGraph.dist_comm] using hlen

omit [Fintype V] [DecidableEq V] in
/-- An injective root-distance function gives precisely the consecutive-level edges. -/
theorem adj_iff_distance_succ (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (hinj : Function.Injective (G.dist root)) (x y : V) :
    G.Adj x y ↔ G.dist root x + 1 = G.dist root y ∨ G.dist root y + 1 = G.dist root x := by
  constructor
  · intro h
    have hdiff := h.diff_dist_adj (u := root)
    have hne : G.dist root x ≠ G.dist root y := fun heq => h.ne (hinj heq)
    omega
  · rintro (h | h)
    · obtain ⟨z, hzy, hz⟩ := exists_distance_predecessor G hc root y (by omega)
      have heq : z = x := hinj (by omega)
      exact heq ▸ hzy
    · obtain ⟨z, hzx, hz⟩ := exists_distance_predecessor G hc root x (by omega)
      have heq : z = y := hinj (by omega)
      exact (heq ▸ hzx).symm

noncomputable def pathIsoOfDistanceInjective (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (hinj : Function.Injective (G.dist root)) : G ≃g pathGraph (Fintype.card V) := by
  have hbound (v : V) : G.dist root v < Fintype.card V := by
    obtain ⟨p, hpath, hp⟩ := hc.exists_path_of_dist root v
    exact hp ▸ hpath.length_lt
  let f : V → Fin (Fintype.card V) := fun v => ⟨G.dist root v, hbound v⟩
  have hf : Function.Injective f := fun x y h => hinj (congrArg Fin.val h)
  let e : V ≃ Fin (Fintype.card V) := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp⟩)
  exact { e with
    map_rel_iff' := by
      intro x y
      change (pathGraph (Fintype.card V)).Adj (f x) (f y) ↔ G.Adj x y
      rw [pathGraph_adj, adj_iff_distance_succ G hc root hinj]
  }

theorem isPathGraph_of_resolving_singleton (G : SimpleGraph V) (hc : G.Connected)
    (root : V) (hres : (vertexSystem G).Resolving {root}) : IsPathGraph G :=
  ⟨pathIsoOfDistanceInjective G hc root ((vertex_resolving_singleton_iff G root).mp hres)⟩

theorem isPathGraph_iff_resolving_singleton (G : SimpleGraph V) (hc : G.Connected) :
    IsPathGraph G ↔ ∃ root, (vertexSystem G).Resolving {root} := by
  constructor
  · rintro ⟨f⟩
    have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hc.nonempty
    let z : Fin (Fintype.card V) := ⟨0, hn⟩
    refine ⟨f.symm z, (vertex_resolving_iso f _).mpr ?_⟩
    have hz : (vertexSystem (pathGraph (Fintype.card V))).Resolving {z} := by
      intro x y hxy
      refine ⟨z, by simp, ?_⟩
      intro heq
      have hd : Nat.dist 0 x.val = Nat.dist 0 y.val := by
        simpa only [vertexSystem, path_dist] using heq
      exact hxy (Fin.ext (by simpa [Nat.dist] using hd))
    simpa using hz
  · rintro ⟨root, hres⟩
    exact isPathGraph_of_resolving_singleton G hc root hres

omit [Fintype V] in
/-- A singleton distinguishing edges also distinguishes vertices: equal-distance
vertices have predecessor edges with equal codes. -/
theorem vertex_singleton_of_edge_singleton (G : SimpleGraph V) (hc : G.Connected)
    (root : V) (hres : (edgeSystem G).Resolving {root}) :
    (vertexSystem G).Resolving {root} := by
  apply (vertex_resolving_singleton_iff G root).mpr
  intro x y hdist
  by_cases hx : G.dist root x = 0
  · have hxr := hc.dist_eq_zero_iff.mp hx
    have hyr := hc.dist_eq_zero_iff.mp (hdist ▸ hx)
    exact hxr.symm.trans hyr
  · obtain ⟨a, hax, ha⟩ := exists_distance_predecessor G hc root x (by omega)
    obtain ⟨b, hby, hb⟩ := exists_distance_predecessor G hc root y (by omega)
    have heq : edgeOfAdj G hax = edgeOfAdj G hby := by
      by_contra hne
      obtain ⟨s, hs, hsep⟩ := hres _ _ hne
      have hsr := Finset.mem_singleton.mp hs
      subst s
      apply hsep
      change edgeDist G root _ = edgeDist G root _
      simp only [edgeDist_edgeOfAdj]
      omega
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with h | h
    · exact h.2
    · have hbr : G.dist root b = G.dist root x := congrArg (G.dist root) h.2.symm
      omega

theorem isPathGraph_of_edge_resolving_singleton (G : SimpleGraph V) (hc : G.Connected)
    (root : V) (hres : (edgeSystem G).Resolving {root}) : IsPathGraph G :=
  isPathGraph_of_resolving_singleton G hc root (vertex_singleton_of_edge_singleton G hc root hres)

/-- Mixed resolution by two landmarks forces every vertex onto a geodesic
between them. Equal distance from one endpoint then means equal full codes. -/
theorem isPathGraph_of_mixed_resolving_pair (G : SimpleGraph V) (hc : G.Connected)
    (a b : V) (hres : MixedResolving G {a, b}) : IsPathGraph G := by
  let On : V → Prop := fun v => G.dist a v + G.dist b v = G.dist a b
  have hstep {v w : V} (hvw : G.Adj v w) (hv : On v) : On w := by
    have hne : (ResolverSystem.MixedObj.vertex v : MixedObject G) ≠ .edge (edgeOfAdj G hvw) := by
      intro h
      cases h
    obtain ⟨s, hs, hsep⟩ := hres _ _ hne
    have hlow : G.dist a b ≤ G.dist a w + G.dist b w := by
      simpa only [SimpleGraph.dist_comm] using (hc.dist_triangle (u := a) (v := w) (w := b))
    have ha : G.dist a w ≤ G.dist a v + 1 := by
      simpa only [dist_eq_one_iff_adj.mpr hvw] using
        (hc.dist_triangle (u := a) (v := v) (w := w))
    have hb : G.dist b w ≤ G.dist b v + 1 := by
      simpa only [dist_eq_one_iff_adj.mpr hvw] using
        (hc.dist_triangle (u := b) (v := v) (w := w))
    change G.dist a v + G.dist b v = G.dist a b at hv
    change G.dist a w + G.dist b w = G.dist a b
    rcases Finset.mem_insert.mp hs with hsa | hs
    · subst s
      simp only [mixed_dist_vertex, mixed_dist_edge, edgeDist_edgeOfAdj] at hsep
      omega
    · have hsb := Finset.mem_singleton.mp hs
      subst s
      simp only [mixed_dist_vertex, mixed_dist_edge, edgeDist_edgeOfAdj] at hsep
      omega
  have hprop : ∀ {u v : V}, G.Walk u v → On u → On v := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u w v h p ih => exact fun hu => ih (hstep h hu)
  have hall (v : V) : On v := by
    obtain ⟨p⟩ := hc a v
    apply hprop p
    simp [On, SimpleGraph.dist_comm]
  apply isPathGraph_of_resolving_singleton G hc a
  apply (vertex_resolving_singleton_iff G a).mpr
  intro x y hdist
  by_contra hxy
  have hx := hall x
  have hy := hall y
  change G.dist a x + G.dist b x = G.dist a b at hx
  change G.dist a y + G.dist b y = G.dist a b at hy
  obtain ⟨s, hs, hsep⟩ := hres (.vertex x) (.vertex y)
    (fun h => hxy (ResolverSystem.MixedObj.vertex.inj h))
  rcases Finset.mem_insert.mp hs with hsa | hs
  · subst s
    exact hsep hdist
  · have hsb := Finset.mem_singleton.mp hs
    subst s
    exact hsep (by change G.dist b x = G.dist b y; omega)

end ProbMetricDimProof.Graph
