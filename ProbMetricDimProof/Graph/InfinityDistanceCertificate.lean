import ProbMetricDimProof.Graph.ExtendedDistance

set_option backward.isDefEq.respectTransparency false

/-! Unique local certificates for finite distances and unreachable pairs. -/

namespace ProbMetricDimProof.Graph

open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V]

structure InfinityDistanceCertificate (G : SimpleGraph V) (d : V → V → Nat) : Prop where
  bound : ∀ u v, d u v ≤ Fintype.card V
  zero : ∀ u v, d u v = 0 ↔ u = v
  predecessor : ∀ u v, d u v < Fintype.card V → u ≠ v →
    ∃ w, G.Adj u w ∧ d w v + 1 = d u v
  infinite_neighbors : ∀ u w v, G.Adj u w →
    (d u v = Fintype.card V ↔ d w v = Fintype.card V)
  edge_lipschitz : ∀ u w v, G.Adj u w → d u v ≤ d w v + 1

variable {G : SimpleGraph V} {d : V → V → Nat}

theorem InfinityDistanceCertificate.exists_walk (C : InfinityDistanceCertificate G d)
    {u v : V} (h : d u v < Fintype.card V) : ∃ p : G.Walk u v, p.length = d u v := by
  have hex : ∀ k u v, d u v = k → k < Fintype.card V → ∃ p : G.Walk u v, p.length = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u v hk hlt
      by_cases huv : u = v
      · subst v
        exact ⟨.nil, by simp only [Walk.length_nil]; have := (C.zero u u).mpr rfl; omega⟩
      · obtain ⟨w, huw, hd⟩ := C.predecessor u v (by omega) huv
        obtain ⟨p, hp⟩ := ih (d w v) (by omega) w v rfl (by omega)
        exact ⟨.cons huw p, by simp only [Walk.length_cons]; omega⟩
  exact hex (d u v) u v rfl h

theorem InfinityDistanceCertificate.finite_iff_reachable (C : InfinityDistanceCertificate G d)
    (u v : V) : d u v < Fintype.card V ↔ G.Reachable u v := by
  constructor
  · intro h
    obtain ⟨p, _⟩ := C.exists_walk h
    exact p.reachable
  · rintro ⟨p⟩
    induction p with
    | nil =>
      rw [(C.zero _ _).mpr rfl]
      exact Fintype.card_pos_iff.mpr ⟨u⟩
    | @cons a w b haw p ih =>
      have hb := C.bound a b
      have hinf := C.infinite_neighbors a w b haw
      omega

theorem InfinityDistanceCertificate.le_walk_length (C : InfinityDistanceCertificate G d)
    {u v : V} (p : G.Walk u v) : d u v ≤ p.length := by
  induction p with
  | nil => simp [(C.zero _ _).mpr rfl]
  | @cons a w b haw p ih =>
    have hh := C.edge_lipschitz a w b haw
    simp only [Walk.length_cons]
    omega

theorem InfinityDistanceCertificate.dist_eq (C : InfinityDistanceCertificate G d)
    (u v : V) : d u v = infinityDist G u v := by
  by_cases h : G.Reachable u v
  · rw [infinityDist, ite_eq_left h]
    obtain ⟨p, hp⟩ := C.exists_walk ((C.finite_iff_reachable u v).mpr h)
    obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist
    have hlo := C.le_walk_length q
    have hhi := SimpleGraph.dist_le p
    rw [hq] at hlo
    rw [hp] at hhi
    omega
  · rw [infinityDist, ite_eq_right h]
    have hb := C.bound u v
    have hf : ¬ d u v < Fintype.card V := fun hf => h ((C.finite_iff_reachable u v).mp hf)
    omega

theorem InfinityDistanceCertificate.unique (C : InfinityDistanceCertificate G d)
    {d' : V → V → Nat} (C' : InfinityDistanceCertificate G d') : d = d' := by
  funext u v
  exact (C.dist_eq u v).trans (C'.dist_eq u v).symm

theorem infinityDist_eq_card_iff (G : SimpleGraph V) (u v : V) :
    infinityDist G u v = Fintype.card V ↔ ¬ G.Reachable u v := by
  have hb := infinityDist_le G u v
  have heq : infinityDist G u v = Fintype.card V ↔ ¬ infinityDist G u v < Fintype.card V := by omega
  rw [heq, infinityDist_lt_iff]

theorem infinityDistanceCertificate (G : SimpleGraph V) :
    InfinityDistanceCertificate G (infinityDist G) where
  bound := infinityDist_le G
  zero := infinityDist_zero_iff G
  predecessor u v hfinite huv := by
    have hr := (infinityDist_lt_iff G u v).mp hfinite
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    cases p with
    | nil => exact (huv rfl).elim
    | @cons u w v huw p =>
      refine ⟨w, huw, ?_⟩
      have htail := SimpleGraph.dist_le p
      have htri := huw.reachable.dist_triangle_left v
      rw [dist_eq_one_iff_adj.mpr huw] at htri
      simp only [Walk.length_cons] at hp
      simp only [infinityDist, ite_eq_left hr, ite_eq_left p.reachable]
      omega
  infinite_neighbors u w v huw := by
    rw [infinityDist_eq_card_iff, infinityDist_eq_card_iff]
    exact not_congr ⟨fun h => huw.symm.reachable.trans h, fun h => huw.reachable.trans h⟩
  edge_lipschitz u w v huw := by
    by_cases hr : G.Reachable w v
    · have hu := huw.reachable.trans hr
      simp only [infinityDist, ite_eq_left hr, ite_eq_left hu]
      have hh := huw.reachable.dist_triangle_left v
      rw [dist_eq_one_iff_adj.mpr huw] at hh
      omega
    · have hu : ¬ G.Reachable u v := fun h => hr (huw.symm.reachable.trans h)
      simp [infinityDist, hr, hu]

end ProbMetricDimProof.Graph
