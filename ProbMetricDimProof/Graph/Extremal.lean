import ProbMetricDimProof.Graph.PathRecognition
import ProbMetricDimProof.Graph.Complete

/-! # General graph extrema and their equality cases -/

namespace ProbMetricDimProof

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

theorem absorbing_of_card_pred_le (A : Finset V → Prop)
    (hfull : A Finset.univ) (hco : ∀ w : V, A (Finset.univ.erase w))
    (S : Finset V) (hS : Fintype.card V - 1 ≤ S.card) : A S := by
  by_cases hall : S = Finset.univ
  · exact hall ▸ hfull
  · obtain ⟨w, hw⟩ := not_forall.mp (fun h => hall (Finset.eq_univ_iff_forall.mpr h))
    have hsub : S ⊆ Finset.univ.erase w := by
      intro v hv
      exact Finset.mem_erase.mpr ⟨fun heq => hw (heq ▸ hv), Finset.mem_univ v⟩
    have heq : S = Finset.univ.erase w := Finset.eq_of_subset_of_card_le hsub (by simpa using hS)
    exact heq ▸ hco w

theorem pdimClosedForm_le_lastCoupon (A : Finset V → Prop)
    (hn : 0 < Fintype.card V) (hA : ∀ S, Fintype.card V - 1 ≤ S.card → A S) :
    pdimClosedForm V A ≤ (Fintype.card V : Rat) * (harmonic (Fintype.card V) - 1) := by
  have h := pdimClosedForm_antitone
    (fun S hS => hA S ((Graph.vertex_resolving_completeGraph_iff S).mp hS))
  rwa [Graph.pdimClosedForm_completeGraph_vertex hn] at h

theorem pdimClosedForm_lt_lastCoupon_of_small_absorber (A : Finset V → Prop)
    (hn : 0 < Fintype.card V) (hA : ∀ S, Fintype.card V - 1 ≤ S.card → A S)
    (S : Finset V) (hAS : A S) (hsmall : S.card < Fintype.card V - 1) :
    pdimClosedForm V A < (Fintype.card V : Rat) * (harmonic (Fintype.card V) - 1) := by
  have hle (k : Nat) : nonResolvingCount V A k ≤
      nonResolvingCount V (Graph.vertexSystem (⊤ : SimpleGraph V)).Resolving k :=
    nonResolvingCount_antitone
      (fun T hT => hA T ((Graph.vertex_resolving_completeGraph_iff T).mp hT)) k
  have hs : nonResolvingCount V A S.card <
      nonResolvingCount V (Graph.vertexSystem (⊤ : SimpleGraph V)).Resolving S.card := by
    rw [Graph.nonResolvingCount_completeGraph_vertex, if_pos hsmall]
    exact nonResolvingCount_lt_choose_of_resolving A S hAS
  have h := pdimClosedForm_lt_of_nonResolvingCount_lt (fun k _ => hle k)
    ⟨S.card, by omega, hs⟩
  rwa [Graph.pdimClosedForm_completeGraph_vertex hn] at h

theorem pdimClosedForm_eq_lastCoupon_iff (A : Finset V → Prop)
    (hn : 0 < Fintype.card V) (hA : ∀ S, Fintype.card V - 1 ≤ S.card → A S) :
    pdimClosedForm V A = (Fintype.card V : Rat) * (harmonic (Fintype.card V) - 1) ↔
      ∀ S, A S → Fintype.card V - 1 ≤ S.card := by
  constructor
  · intro heq S hAS
    by_contra hsmall
    exact (ne_of_lt (pdimClosedForm_lt_lastCoupon_of_small_absorber A hn hA S hAS
      (by omega))) heq
  · intro h
    have heq := pdimClosedForm_congr (fun S =>
      (show A S ↔ (Graph.vertexSystem (⊤ : SimpleGraph V)).Resolving S from
        ⟨fun hS => (Graph.vertex_resolving_completeGraph_iff S).mpr (h S hS),
         fun hS => hA S ((Graph.vertex_resolving_completeGraph_iff S).mp hS)⟩))
    rw [heq, Graph.pdimClosedForm_completeGraph_vertex hn]

theorem nonResolvingCount_eq_choose_of_none (A : Finset V → Prop) (k : Nat)
    (h : ∀ S, S.card = k → ¬ A S) : nonResolvingCount V A k = Nat.choose (Fintype.card V) k := by
  unfold nonResolvingCount nonResolvingSubsets
  rw [Finset.filter_true_of_mem (fun S hS => h S (Finset.mem_powersetCard.mp hS).2)]
  simp

theorem path_value_lt_of_no_singletons (A : Finset V → Prop)
    (hn : 2 ≤ Fintype.card V) (hA : UpwardClosed A) (hs : ∀ v, ¬ A {v}) :
    (2 * (Fintype.card V : Rat) - 3) / ((Fintype.card V : Rat) - 1) < pdimClosedForm V A := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hempty : ¬ A ∅ := fun h => hs (Classical.choice inferInstance) (hA (by simp) h)
  have hzero : nonResolvingCount V A 0 = 1 := by
    rw [nonResolvingCount_eq_choose_of_none A 0]
    · simp
    · intro S hS
      have heq : S = ∅ := Finset.card_eq_zero.mp hS
      simpa only [heq] using hempty
  have hone : nonResolvingCount V A 1 = Fintype.card V := by
    rw [nonResolvingCount_eq_choose_of_none A 1]
    · simp
    · intro S hS
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS
      exact hs v
  have hle (k : Nat) :
      nonResolvingCount (Fin (Fintype.card V)) (Graph.vertexSystem (SimpleGraph.pathGraph (Fintype.card V))).Resolving k ≤
        nonResolvingCount V A k := by
    rw [Graph.path_nonResolvingCount hn]
    split_ifs with hk0 hk1
    · simp [hk0, hzero]
    · subst k
      rw [hone]
      omega
    · exact Nat.zero_le _
  have hstrict : nonResolvingCount (Fin (Fintype.card V))
      (Graph.vertexSystem (SimpleGraph.pathGraph (Fintype.card V))).Resolving 1 < nonResolvingCount V A 1 := by
    rw [Graph.path_nonResolvingCount hn, hone]
    simp only [one_ne_zero, if_false, if_true]
    omega
  have h : pdimClosedForm (Fin (Fintype.card V))
      (Graph.vertexSystem (SimpleGraph.pathGraph (Fintype.card V))).Resolving < pdimClosedForm V A := by
    rw [pdimClosedForm_eq_couponSum, pdimClosedForm_eq_couponSum, Fintype.card_fin]
    apply couponSum_lt
    · intro k hk
      exact_mod_cast hle k
    · exact ⟨1, by omega, by exact_mod_cast hstrict⟩
  rwa [Graph.path_pdimClosedForm hn] at h

namespace Graph

open SimpleGraph

theorem vertex_resolving_of_card_pred_le (G : SimpleGraph V) (hc : G.Connected)
    (S : Finset V) (hS : Fintype.card V - 1 ≤ S.card) : (vertexSystem G).Resolving S :=
  absorbing_of_card_pred_le _ (full_vertex_resolving G hc) (coSingleton_vertex_resolving G hc) S hS

theorem edge_resolving_of_card_pred_le (G : SimpleGraph V) (hc : G.Connected)
    (S : Finset V) (hS : Fintype.card V - 1 ≤ S.card) : (edgeSystem G).Resolving S :=
  absorbing_of_card_pred_le _ (full_edge_resolving G hc) (coSingleton_edge_resolving G hc) S hS

theorem vertex_pdim_le_complete (G : SimpleGraph V) (hc : G.Connected) :
    pdimClosedForm V (vertexSystem G).Resolving ≤
      (Fintype.card V : Rat) * (harmonic (Fintype.card V) - 1) :=
  pdimClosedForm_le_lastCoupon _ (Fintype.card_pos_iff.mpr hc.nonempty)
    (vertex_resolving_of_card_pred_le G hc)

theorem edge_pdim_le_complete (G : SimpleGraph V) (hc : G.Connected) :
    pdimClosedForm V (edgeSystem G).Resolving ≤
      (Fintype.card V : Rat) * (harmonic (Fintype.card V) - 1) :=
  pdimClosedForm_le_lastCoupon _ (Fintype.card_pos_iff.mpr hc.nonempty)
    (edge_resolving_of_card_pred_le G hc)

theorem coTwo_vertex_resolving_of_witness (G : SimpleGraph V) (hc : G.Connected)
    (u v s : V) (hsu : s ≠ u) (hsv : s ≠ v) (hd : G.dist s u ≠ G.dist s v) :
    (vertexSystem G).Resolving ((Finset.univ.erase u).erase v) := by
  let S := (Finset.univ.erase u).erase v
  intro x y hxy
  by_cases hx : x ∈ S
  · refine ⟨x, hx, ?_⟩
    change G.dist x x ≠ G.dist x y
    rw [SimpleGraph.dist_self]
    exact (ne_of_gt (hc.pos_dist_of_ne hxy)).symm
  by_cases hy : y ∈ S
  · refine ⟨y, hy, ?_⟩
    change G.dist y x ≠ G.dist y y
    rw [SimpleGraph.dist_self]
    exact ne_of_gt (hc.pos_dist_of_ne hxy.symm)
  have hxu : x = u ∨ x = v := by
    by_cases hxv : x = v
    · exact Or.inr hxv
    · exact Or.inl (by by_contra hxu; exact hx (by simp [S, hxv, hxu]))
  have hyu : y = u ∨ y = v := by
    by_cases hyv : y = v
    · exact Or.inr hyv
    · exact Or.inl (by by_contra hyu; exact hy (by simp [S, hyv, hyu]))
  refine ⟨s, by simp [hsu, hsv], ?_⟩
  rcases hxu with rfl | rfl <;> rcases hyu with rfl | rfl
  · exact False.elim (hxy rfl)
  · exact hd
  · exact Ne.symm hd
  · exact False.elim (hxy rfl)

theorem exists_resolving_coTwo_of_not_complete (G : SimpleGraph V) (hc : G.Connected)
    (hG : G ≠ ⊤) : ∃ u v, u ≠ v ∧ (vertexSystem G).Resolving ((Finset.univ.erase u).erase v) := by
  have hnonadj : ∃ u v, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra hnone
    apply hG
    ext u v
    change G.Adj u v ↔ u ≠ v
    exact ⟨fun h => h.ne, fun hne => by
      by_contra hnot
      exact hnone ⟨u, v, hne, hnot⟩⟩
  obtain ⟨u, v, huv, hnot⟩ := hnonadj
  have hpos := hc.pos_dist_of_ne huv
  have hne : G.dist u v ≠ 1 := fun h => hnot (dist_eq_one_iff_adj.mp h)
  obtain ⟨x, hxv, hx⟩ := exists_distance_predecessor G hc u v (by omega)
  have hux : u ≠ x := by intro heq; subst x; simp only [SimpleGraph.dist_self] at hx; omega
  exact ⟨x, v, hxv.ne, coTwo_vertex_resolving_of_witness G hc x v u hux huv (by omega)⟩

theorem coTwo_card (u v : V) (huv : u ≠ v) :
    ((Finset.univ.erase u).erase v).card = Fintype.card V - 2 := by
  rw [Finset.card_erase_of_mem (by simp [huv.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  omega

theorem vertex_pdim_eq_complete_iff (G : SimpleGraph V) (hc : G.Connected) :
    pdimClosedForm V (vertexSystem G).Resolving =
      (Fintype.card V : Rat) * (harmonic (Fintype.card V) - 1) ↔ G = ⊤ := by
  rw [pdimClosedForm_eq_lastCoupon_iff _ (Fintype.card_pos_iff.mpr hc.nonempty)
    (vertex_resolving_of_card_pred_le G hc)]
  constructor
  · intro h
    by_contra hG
    obtain ⟨u, v, huv, hres⟩ := exists_resolving_coTwo_of_not_complete G hc hG
    have hb := h _ hres
    rw [coTwo_card u v huv] at hb
    have hcard : 2 ≤ Fintype.card V := by
      haveI : Nontrivial V := ⟨⟨u, v, huv⟩⟩
      exact Fintype.one_lt_card
    omega
  · rintro rfl S hS
    exact (vertex_resolving_completeGraph_iff S).mp hS

theorem edge_pdim_eq_complete_iff (G : SimpleGraph V) (hc : G.Connected) :
    pdimClosedForm V (edgeSystem G).Resolving =
      (Fintype.card V : Rat) * (harmonic (Fintype.card V) - 1) ↔
      ∀ S, (edgeSystem G).Resolving S → Fintype.card V - 1 ≤ S.card :=
  pdimClosedForm_eq_lastCoupon_iff _ (Fintype.card_pos_iff.mpr hc.nonempty)
    (edge_resolving_of_card_pred_le G hc)

theorem vertex_pdim_eq_path_of_isPathGraph (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V)
    (hP : IsPathGraph G) : pdimClosedForm V (vertexSystem G).Resolving =
      (2 * (Fintype.card V : Rat) - 3) / ((Fintype.card V : Rat) - 1) := by
  obtain ⟨f⟩ := hP
  rw [vertex_pdimClosedForm_iso f, path_pdimClosedForm hn]

theorem edge_pdim_eq_path_of_isPathGraph (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (hP : IsPathGraph G) : pdimClosedForm V (edgeSystem G).Resolving =
      (2 * (Fintype.card V : Rat) - 3) / ((Fintype.card V : Rat) - 1) := by
  obtain ⟨f⟩ := hP
  rw [edge_pdimClosedForm_iso f, path_edge_pdimClosedForm hn]

theorem vertex_pdim_lt_of_not_path (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) (hP : ¬ IsPathGraph G) :
    (2 * (Fintype.card V : Rat) - 3) / ((Fintype.card V : Rat) - 1) <
      pdimClosedForm V (vertexSystem G).Resolving :=
  path_value_lt_of_no_singletons _ hn (ResolverSystem.resolving_upwardClosed _)
    (fun v hres => hP (isPathGraph_of_resolving_singleton G hc v hres))

theorem edge_pdim_lt_of_not_path (G : SimpleGraph V) (hc : G.Connected)
    (hn : 3 ≤ Fintype.card V) (hP : ¬ IsPathGraph G) :
    (2 * (Fintype.card V : Rat) - 3) / ((Fintype.card V : Rat) - 1) <
      pdimClosedForm V (edgeSystem G).Resolving :=
  path_value_lt_of_no_singletons _ (by omega) (ResolverSystem.resolving_upwardClosed _)
    (fun v hres => hP (isPathGraph_of_edge_resolving_singleton G hc v hres))

theorem vertex_pdim_ge_path (G : SimpleGraph V) (hc : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (2 * (Fintype.card V : Rat) - 3) / ((Fintype.card V : Rat) - 1) ≤
      pdimClosedForm V (vertexSystem G).Resolving := by
  by_cases hP : IsPathGraph G
  · exact le_of_eq (vertex_pdim_eq_path_of_isPathGraph G hn hP).symm
  · exact le_of_lt (vertex_pdim_lt_of_not_path G hc hn hP)

theorem edge_pdim_ge_path (G : SimpleGraph V) (hc : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (2 * (Fintype.card V : Rat) - 3) / ((Fintype.card V : Rat) - 1) ≤
      pdimClosedForm V (edgeSystem G).Resolving := by
  by_cases hP : IsPathGraph G
  · exact le_of_eq (edge_pdim_eq_path_of_isPathGraph G hn hP).symm
  · exact le_of_lt (edge_pdim_lt_of_not_path G hc hn hP)

theorem vertex_pdim_eq_path_iff (G : SimpleGraph V) (hc : G.Connected) (hn : 2 ≤ Fintype.card V) :
    pdimClosedForm V (vertexSystem G).Resolving =
      (2 * (Fintype.card V : Rat) - 3) / ((Fintype.card V : Rat) - 1) ↔ IsPathGraph G := by
  constructor
  · intro heq
    by_contra hP
    exact (ne_of_gt (vertex_pdim_lt_of_not_path G hc hn hP)) heq
  · exact vertex_pdim_eq_path_of_isPathGraph G hn

theorem edge_pdim_eq_path_iff (G : SimpleGraph V) (hc : G.Connected) (hn : 3 ≤ Fintype.card V) :
    pdimClosedForm V (edgeSystem G).Resolving =
      (2 * (Fintype.card V : Rat) - 3) / ((Fintype.card V : Rat) - 1) ↔ IsPathGraph G := by
  constructor
  · intro heq
    by_contra hP
    exact (ne_of_gt (edge_pdim_lt_of_not_path G hc hn hP)) heq
  · exact edge_pdim_eq_path_of_isPathGraph G hn

omit [DecidableEq V] in
theorem mixed_singleton_not_resolving (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) (v : V) : ¬ MixedResolving G {v} := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hvw⟩ := hc.preconnected.exists_adj_of_nontrivial v
  intro hres
  obtain ⟨s, hs, hsep⟩ := hres (.vertex v) (.edge (edgeOfAdj G hvw)) (by intro h; cases h)
  have hsv := Finset.mem_singleton.mp hs
  subst s
  apply hsep
  simp only [mixed_dist_vertex, mixed_dist_edge, edgeDist_edgeOfAdj,
    SimpleGraph.dist_self, Nat.zero_min]

theorem mixed_nonResolvingCount_zero (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) : nonResolvingCount V (MixedResolving G) 0 = 1 := by
  rw [nonResolvingCount_eq_choose_of_none _ 0]
  · simp
  · intro S hS hres
    have hSE : S = ∅ := Finset.card_eq_zero.mp hS
    haveI : Nonempty V := hc.nonempty
    let v : V := Classical.choice inferInstance
    apply mixed_singleton_not_resolving G hc hn v
    exact ResolverSystem.resolving_mono _ (by simp [hSE]) hres

theorem mixed_nonResolvingCount_one (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) : nonResolvingCount V (MixedResolving G) 1 = Fintype.card V := by
  rw [nonResolvingCount_eq_choose_of_none _ 1]
  · simp
  · intro S hS
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS
    exact mixed_singleton_not_resolving G hc hn v

theorem mixed_resolvingCount_two_of_path (G : SimpleGraph V)
    (hn : 2 ≤ Fintype.card V) (hP : IsPathGraph G) : resolvingCount V (MixedResolving G) 2 = 1 := by
  obtain ⟨f⟩ := hP
  have hp := mixed_resolvingPolynomial_iso f
  rw [path_mixedResolvingPolynomial hn] at hp
  have hc := congrArg (fun P : Polynomial Int => P.coeff 2) hp
  change (resolvingPolynomial V (MixedResolving G)).coeff 2 = _ at hc
  rw [coeff_resolvingPolynomial] at hc
  norm_num [Polynomial.coeff_X_pow_mul', Polynomial.coeff_one_add_X_pow] at hc
  exact_mod_cast hc

/-- Proposition 6.5: `N_2^m(P_n) = C(n,2) - 1`. -/
theorem mixed_nonResolvingCount_two_of_path (G : SimpleGraph V)
    (hn : 2 ≤ Fintype.card V) (hP : IsPathGraph G) :
    nonResolvingCount V (MixedResolving G) 2 = Nat.choose (Fintype.card V) 2 - 1 := by
  have h := resolvingCount_add_nonResolvingCount (MixedResolving G) 2
  rw [mixed_resolvingCount_two_of_path G hn hP] at h
  omega

theorem mixed_nonResolvingCount_two_of_not_path (G : SimpleGraph V) (hc : G.Connected)
    (hP : ¬ IsPathGraph G) :
    nonResolvingCount V (MixedResolving G) 2 = Nat.choose (Fintype.card V) 2 := by
  apply nonResolvingCount_eq_choose_of_none
  intro S hS hres
  obtain ⟨a, b, hab, hSE⟩ := Finset.card_eq_two.mp hS
  apply hP
  exact isPathGraph_of_mixed_resolving_pair G hc a b (hSE ▸ hres)

/-- Proposition 6.5: at most one pair resolves a connected graph in the mixed sense. -/
theorem mixed_resolvingCount_two_le_one (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) : resolvingCount V (MixedResolving G) 2 ≤ 1 := by
  by_cases hP : IsPathGraph G
  · rw [mixed_resolvingCount_two_of_path G hn hP]
  · have hnres := mixed_nonResolvingCount_two_of_not_path G hc hP
    have hsum := resolvingCount_add_nonResolvingCount (MixedResolving G) 2
    omega

theorem mixed_nonResolvingCount_two_ge (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    Nat.choose (Fintype.card V) 2 - 1 ≤ nonResolvingCount V (MixedResolving G) 2 := by
  have hle := mixed_resolvingCount_two_le_one G hc hn
  have hsum := resolvingCount_add_nonResolvingCount (MixedResolving G) 2
  omega

end Graph
end ProbMetricDimProof
