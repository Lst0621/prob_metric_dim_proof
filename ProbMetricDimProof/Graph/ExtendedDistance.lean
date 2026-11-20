import ProbMetricDimProof.Graph.Isomorphism
import ProbMetricDimProof.Graph.ExtendedResolving

set_option backward.isDefEq.respectTransparency false

/-! Infinity-aware distances on every finite graph, encoded without changing
the natural-valued observation API. The graph order is the infinity sentinel. -/

namespace ProbMetricDimProof.Graph

open SimpleGraph
attribute [local instance] Classical.propDecidable

def decodeInfinity (n d : Nat) : ℕ∞ := if d = n then ⊤ else (d : ℕ∞)

theorem decodeInfinity_injective (n : Nat) : Function.Injective (decodeInfinity n) := by
  intro a b hab
  by_cases han : a = n <;> by_cases hbn : b = n <;> simp_all [decodeInfinity, eq_comm]

theorem decodeInfinity_eq_iff {n a b : Nat} (_ha : a ≤ n) (_hb : b ≤ n) :
    decodeInfinity n a = decodeInfinity n b ↔ a = b := (decodeInfinity_injective n).eq_iff

/-- Injectively recoding observations preserves every resolving set. -/
theorem resolving_iff_of_injective_observations {V Obj : Type*} [DecidableEq V]
    (M : ResolverSystem V Obj) (E : ExtendedResolverSystem V Obj) (f : Nat → ℕ∞)
    (hf : Function.Injective f) (hd : ∀ s x, E.dist s x = f (M.dist s x)) (S : Finset V) :
    M.Resolving S ↔ E.Resolving S := by
  simp only [ExtendedResolverSystem.Resolving, ResolverSystem.Resolving,
    ResolverSystem.Separates, hd, ne_eq, hf.eq_iff]

theorem decodeInfinity_min {n a b : Nat} (ha : a ≤ n) (hb : b ≤ n) :
    decodeInfinity n (min a b) = min (decodeInfinity n a) (decodeInfinity n b) := by
  by_cases han : a = n <;> by_cases hbn : b = n <;>
    simp_all [decodeInfinity]
  have hm : min a b ≠ n := by omega
  simp only [hm, ↓reduceIte]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, min_eq_left (ENat.natCast_le_natCast.mpr hab)]
  · rw [min_eq_right hba, min_eq_right (ENat.natCast_le_natCast.mpr hba)]

variable {V : Type*} [Fintype V]

theorem reachable_dist_lt_card {G : SimpleGraph V} {u v : V} (h : G.Reachable u v) :
    G.dist u v < Fintype.card V := by
  classical
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  rw [← hp]
  exact (p.isPath_of_length_eq_dist hp).length_lt

noncomputable def infinityDist (G : SimpleGraph V) (u v : V) : Nat :=
  if G.Reachable u v then G.dist u v else Fintype.card V

theorem infinityDist_le (G : SimpleGraph V) (u v : V) :
    infinityDist G u v ≤ Fintype.card V := by
  unfold infinityDist
  split_ifs with h
  · exact (reachable_dist_lt_card h).le
  · rfl

theorem infinityDist_lt_iff (G : SimpleGraph V) (u v : V) :
    infinityDist G u v < Fintype.card V ↔ G.Reachable u v := by
  unfold infinityDist
  split_ifs with h
  · simp [h, reachable_dist_lt_card h]
  · simp [h]

@[simp] theorem infinityDist_zero_iff (G : SimpleGraph V) (u v : V) :
    infinityDist G u v = 0 ↔ u = v := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  unfold infinityDist
  split_ifs with h
  · exact h.dist_eq_zero_iff
  · simp [Nat.ne_of_gt hn, show u ≠ v from fun heq => h (heq ▸ Reachable.refl u)]

@[simp] theorem infinityDist_self (G : SimpleGraph V) (u : V) : infinityDist G u u = 0 :=
  (infinityDist_zero_iff G u u).mpr rfl

theorem infinityDist_comm (G : SimpleGraph V) (u v : V) : infinityDist G u v = infinityDist G v u := by
  simp [infinityDist, reachable_comm, dist_comm]

theorem decode_infinityDist (G : SimpleGraph V) (u v : V) :
    decodeInfinity (Fintype.card V) (infinityDist G u v) = G.edist u v := by
  by_cases h : G.Reachable u v
  · have hn := reachable_dist_lt_card h
    simp only [infinityDist, h, ite_eq_left, decodeInfinity, Nat.ne_of_lt hn]
    exact h.coe_dist_eq_edist
  · simp [infinityDist, h, decodeInfinity, edist_eq_top_of_not_reachable h]

theorem infinityDist_eq_dist {G : SimpleGraph V} (h : G.Connected) (u v : V) :
    infinityDist G u v = G.dist u v := ite_eq_left (h u v)

noncomputable def infinityEdgeDist (G : SimpleGraph V) (s : V) (e : G.edgeSet) : Nat :=
  Sym2.lift ⟨fun u v => min (infinityDist G s u) (infinityDist G s v), fun _ _ => min_comm _ _⟩ e.val

@[simp] theorem infinityEdgeDist_edgeOfAdj (G : SimpleGraph V) (s : V) {u v : V} (h : G.Adj u v) :
    infinityEdgeDist G s (edgeOfAdj G h) = min (infinityDist G s u) (infinityDist G s v) := rfl

theorem infinityEdgeDist_le (G : SimpleGraph V) (s : V) (e : G.edgeSet) :
    infinityEdgeDist G s e ≤ Fintype.card V := by
  obtain ⟨u, v, h, rfl⟩ := exists_edge_endpoints G e
  exact (min_le_left _ _).trans (infinityDist_le G s u)

theorem decode_infinityEdgeDist (G : SimpleGraph V) (s : V) (e : G.edgeSet) :
    decodeInfinity (Fintype.card V) (infinityEdgeDist G s e) = extendedEdgeDist G s e := by
  obtain ⟨u, v, h, rfl⟩ := exists_edge_endpoints G e
  change decodeInfinity _ (min _ _) = min _ _
  rw [decodeInfinity_min (infinityDist_le G s u) (infinityDist_le G s v),
    decode_infinityDist, decode_infinityDist]

noncomputable def infinityVertexSystem (G : SimpleGraph V) : ResolverSystem V V := ⟨infinityDist G⟩
noncomputable def infinityEdgeSystem (G : SimpleGraph V) : ResolverSystem V G.edgeSet := ⟨infinityEdgeDist G⟩
noncomputable def infinityMixedSystem (G : SimpleGraph V) : ResolverSystem V (MixedObject G) :=
  ResolverSystem.mixedSystem V G.edgeSet (infinityDist G) (infinityEdgeDist G)

theorem infinityEdgeDist_eq_edgeDist {G : SimpleGraph V} (h : G.Connected) (s : V) (e : G.edgeSet) :
    infinityEdgeDist G s e = edgeDist G s e := by
  obtain ⟨u, v, h', rfl⟩ := exists_edge_endpoints G e
  simp [infinityDist_eq_dist h]

theorem infinityVertexSystem_eq {G : SimpleGraph V} (h : G.Connected) :
    infinityVertexSystem G = vertexSystem G := by
  unfold infinityVertexSystem vertexSystem
  congr 1
  funext s v
  exact infinityDist_eq_dist h s v

theorem infinityEdgeSystem_eq {G : SimpleGraph V} (h : G.Connected) :
    infinityEdgeSystem G = edgeSystem G := by
  unfold infinityEdgeSystem edgeSystem
  congr 1
  funext s e
  exact infinityEdgeDist_eq_edgeDist h s e

theorem infinityMixedSystem_eq {G : SimpleGraph V} (h : G.Connected) :
    infinityMixedSystem G = mixedSystem G := by
  unfold infinityMixedSystem mixedSystem
  congr 1
  · funext s v; exact infinityDist_eq_dist h s v
  · funext s e; exact infinityEdgeDist_eq_edgeDist h s e

@[simp] theorem infinity_mixed_dist_vertex (G : SimpleGraph V) (s v : V) :
    (infinityMixedSystem G).dist s (.vertex v) = infinityDist G s v := rfl

@[simp] theorem infinity_mixed_dist_edge (G : SimpleGraph V) (s : V) (e : G.edgeSet) :
    (infinityMixedSystem G).dist s (.edge e) = infinityEdgeDist G s e := rfl

theorem decode_infinityMixedDist (G : SimpleGraph V) (s : V) (x : MixedObject G) :
    decodeInfinity (Fintype.card V) ((infinityMixedSystem G).dist s x) =
      (extendedMixedSystem G).dist s x := by
  cases x with
  | vertex v => exact decode_infinityDist G s v
  | edge e => exact decode_infinityEdgeDist G s e

/-- Reuse the established infinity-aware graph injectivity theorem. -/
theorem infinity_mixed_codes_injective (G : SimpleGraph V)
    {X Y : MixedObject G}
    (h : ∀ s, (infinityMixedSystem G).dist s X = (infinityMixedSystem G).dist s Y) : X = Y := by
  apply extendedMixed_codes_injective G
  intro s
  have hh := congrArg (decodeInfinity (Fintype.card V)) (h s)
  simpa only [decode_infinityMixedDist] using hh

theorem full_infinity_mixed_resolving (G : SimpleGraph V) :
    (infinityMixedSystem G).Resolving Finset.univ :=
  (resolving_iff_of_injective_observations _ _ _ (decodeInfinity_injective _)
    (fun s x => (decode_infinityMixedDist G s x).symm) _).mpr (full_extendedMixed_resolving G)

theorem full_infinity_vertex_resolving (G : SimpleGraph V) :
    (infinityVertexSystem G).Resolving Finset.univ := by
  intro x y hxy
  exact full_infinity_mixed_resolving G (.vertex x) (.vertex y)
    (fun heq => hxy (ResolverSystem.MixedObj.vertex.inj heq))

theorem full_infinity_edge_resolving (G : SimpleGraph V) :
    (infinityEdgeSystem G).Resolving Finset.univ := by
  intro e f hef
  exact full_infinity_mixed_resolving G (.edge e) (.edge f)
    (fun heq => hef (ResolverSystem.MixedObj.edge.inj heq))

end ProbMetricDimProof.Graph
