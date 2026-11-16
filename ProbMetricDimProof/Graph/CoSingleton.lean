import ProbMetricDimProof.Graph.Resolving
import ProbMetricDimProof.PDim.Extremal

/-!
# Co-singleton resolving sets and the mixed maximum

This formalizes Lemma 2.3 and Proposition 6.4.  A maximal neighbor of `w` is
an adjacent vertex whose closed neighborhood contains the closed neighborhood
of `w`.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph

variable {V : Type*} [DecidableEq V]

def IsMaximalNeighbor (G : SimpleGraph V) (w v : V) : Prop :=
  G.Adj w v ∧ ∀ u, G.Adj w u → u = v ∨ G.Adj u v

theorem maximalNeighbor_iff_dist_le
    (G : SimpleGraph V) (hconn : G.Connected) {w v : V} (hwv : G.Adj w v) :
    IsMaximalNeighbor G w v ↔ ∀ s, s ≠ w → G.dist s v ≤ G.dist s w := by
  constructor
  · rintro ⟨_, hmax⟩ s hsw
    obtain ⟨p, _, hpLen⟩ := hconn.exists_path_of_dist w s
    have hpNil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hsw.symm
    have hwu : G.Adj w p.snd := p.adj_snd hpNil
    have htail : p.tail.length = G.dist p.snd s :=
      SimpleGraph.length_eq_dist_of_subwalk hpLen
        ((SimpleGraph.Walk.isSubwalk_drop p 1) : p.tail.IsSubwalk p)
    have hdist : G.dist s w = G.dist s p.snd + 1 := by
      have hlen := p.length_tail_add_one hpNil
      simpa [htail, hpLen, SimpleGraph.dist_comm] using hlen.symm
    rcases hmax p.snd hwu with heq | hadj
    · rw [heq] at hdist
      omega
    · have ht : G.dist s v ≤ G.dist s p.snd + G.dist p.snd v := hconn.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at ht
      omega
  · intro h
    refine ⟨hwv, fun u hwu => ?_⟩
    by_cases huv : u = v
    · exact Or.inl huv
    · have hle := h u hwu.ne'
      have hpos := hconn.pos_dist_of_ne huv
      have hdist : G.dist u v = 1 := by
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwu.symm] at hle
        omega
      exact Or.inr (SimpleGraph.dist_eq_one_iff_adj.mp hdist)

theorem vertex_codes_injective_off_vertex (G : SimpleGraph V) (hconn : G.Connected)
    (w : V) {x y : V} (h : ∀ s, s ≠ w → G.dist s x = G.dist s y) : x = y := by
  by_cases hx : x = w
  · by_cases hy : y = w
    · exact hx.trans hy.symm
    · have hxy := h y hy
      rw [SimpleGraph.dist_self] at hxy
      exact (hconn.dist_eq_zero_iff.mp hxy).symm
  · have hxy := h x hx
    rw [SimpleGraph.dist_self] at hxy
    exact hconn.dist_eq_zero_iff.mp hxy.symm

omit [DecidableEq V] in
theorem edgeDist_eq_zero_iff (G : SimpleGraph V) (hconn : G.Connected) (s : V) (e : G.edgeSet) :
    edgeDist G s e = 0 ↔ s ∈ e.val := by
  obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
  rw [edgeDist_edgeOfAdj]
  simp [edgeOfAdj, hconn.dist_eq_zero_iff]

private theorem eq_of_erase_eq_of_card_eq (A B : Finset V) (w : V)
    (he : A.erase w = B.erase w) (hc : A.card = B.card) : A = B := by
  by_cases hA : w ∈ A <;> by_cases hB : w ∈ B
  · exact Finset.erase_injOn' w hA hB he
  · have h := congrArg Finset.card he
    rw [Finset.card_erase_of_mem hA, Finset.erase_eq_of_notMem hB] at h
    have hp := Finset.card_pos.mpr ⟨w, hA⟩
    omega
  · have h := congrArg Finset.card he
    rw [Finset.erase_eq_of_notMem hA, Finset.card_erase_of_mem hB] at h
    have hp := Finset.card_pos.mpr ⟨w, hB⟩
    omega
  · simpa [Finset.erase_eq_of_notMem hA, Finset.erase_eq_of_notMem hB] using he

theorem edge_codes_injective_off_vertex (G : SimpleGraph V) (hconn : G.Connected)
    (w : V) {e f : G.edgeSet} (h : ∀ s, s ≠ w → edgeDist G s e = edgeDist G s f) : e = f := by
  have he : e.val.toFinset.erase w = f.val.toFinset.erase w := by
    ext s
    by_cases hsw : s = w
    · simp [hsw]
    · simp only [Finset.mem_erase, Sym2.mem_toFinset]
      rw [← edgeDist_eq_zero_iff G hconn, ← edgeDist_eq_zero_iff G hconn, h s hsw]
  have hc : e.val.toFinset.card = f.val.toFinset.card := by
    rw [Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property),
      Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet f.property)]
  have hsets := eq_of_erase_eq_of_card_eq _ _ w he hc
  apply Subtype.ext
  apply Sym2.ext
  intro s
  simpa using Finset.ext_iff.mp hsets s

variable [Fintype V]

/-- Removing one vertex still leaves a standard resolving set. -/
theorem coSingleton_vertex_resolving (G : SimpleGraph V) (hconn : G.Connected) (w : V) :
    (vertexSystem G).Resolving ((Finset.univ : Finset V).erase w) := by
  intro x y hxy
  by_contra hsep
  apply hxy
  apply vertex_codes_injective_off_vertex G hconn w
  intro s hsw
  by_contra hdist
  exact hsep ⟨s, by simp [hsw], hdist⟩

/-- Removing one vertex still leaves an edge resolving set. -/
theorem coSingleton_edge_resolving (G : SimpleGraph V) (hconn : G.Connected) (w : V) :
    (edgeSystem G).Resolving ((Finset.univ : Finset V).erase w) := by
  intro e f hef
  by_contra hsep
  apply hef
  apply edge_codes_injective_off_vertex G hconn w
  intro s hsw
  by_contra hdist
  exact hsep ⟨s, by simp [hsw], hdist⟩

omit [Fintype V] in
private theorem vertex_edge_collision_implies_maximalNeighbor
    (G : SimpleGraph V) (hconn : G.Connected) (w x : V) (e : G.edgeSet)
    (h : ∀ s, s ≠ w → G.dist s x = edgeDist G s e) :
    ∃ v, IsMaximalNeighbor G w v := by
  obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints G e
  have hmarked (a : V) (ha : a ≠ w) (hamem : a = u ∨ a = v) : a = x := by
    have hz := h a ha
    have hzero : edgeDist G a (edgeOfAdj G huv) = 0 :=
      (edgeDist_eq_zero_iff G hconn _ _).mpr (by simpa [edgeOfAdj] using hamem)
    rw [hzero] at hz
    exact hconn.dist_eq_zero_iff.mp hz
  have hwend : u = w ∨ v = w := by
    by_contra hn
    have hu : u ≠ w := fun heq => hn (Or.inl heq)
    have hv : v ≠ w := fun heq => hn (Or.inr heq)
    exact huv.ne ((hmarked u hu (Or.inl rfl)).trans (hmarked v hv (Or.inr rfl)).symm)
  rcases hwend with rfl | rfl
  · have hvx : v = x := hmarked v huv.ne' (Or.inr rfl)
    refine ⟨v, (maximalNeighbor_iff_dist_le G hconn huv).mpr ?_⟩
    intro s hsw
    have hs := h s hsw
    simp only [edgeDist_edgeOfAdj, ← hvx] at hs
    omega
  · have hux : u = x := hmarked u huv.ne (Or.inl rfl)
    refine ⟨u, (maximalNeighbor_iff_dist_le G hconn huv.symm).mpr ?_⟩
    intro s hsw
    have hs := h s hsw
    simp only [edgeDist_edgeOfAdj, ← hux] at hs
    omega

/-- Lemma 2.3: the only obstruction is a maximal neighbor of the omitted vertex. -/
theorem coSingleton_mixed_resolving_iff (G : SimpleGraph V) (hconn : G.Connected) (w : V) :
    MixedResolving G ((Finset.univ : Finset V).erase w) ↔ ¬ ∃ v, IsMaximalNeighbor G w v := by
  constructor
  · intro hres ⟨v, hv⟩
    let e := edgeOfAdj G hv.1
    have hne : (ResolverSystem.MixedObj.vertex v : MixedObject G) ≠ .edge e := by
      intro heq
      cases heq
    obtain ⟨s, hs, hdist⟩ := hres (.vertex v) (.edge e) hne
    have hsw : s ≠ w := (Finset.mem_erase.mp hs).1
    have hle := (maximalNeighbor_iff_dist_le G hconn hv.1).mp hv s hsw
    apply hdist
    simp only [mixed_dist_vertex, mixed_dist_edge, e, edgeDist_edgeOfAdj]
    exact (min_eq_right hle).symm
  · intro hnone X Y hXY
    by_contra hsep
    have hcodes (s : V) (hsw : s ≠ w) : (mixedSystem G).dist s X = (mixedSystem G).dist s Y := by
      by_contra hdist
      exact hsep ⟨s, by simp [hsw], hdist⟩
    cases X with
    | vertex x =>
      cases Y with
      | vertex y =>
        exact hXY (congrArg ResolverSystem.MixedObj.vertex
          (vertex_codes_injective_off_vertex G hconn w hcodes))
      | edge e => exact hnone (vertex_edge_collision_implies_maximalNeighbor G hconn w x e hcodes)
    | edge e =>
      cases Y with
      | vertex y => exact hnone (vertex_edge_collision_implies_maximalNeighbor G hconn w y e
          (fun s hs => (hcodes s hs).symm))
      | edge f =>
        exact hXY (congrArg ResolverSystem.MixedObj.edge
          (edge_codes_injective_off_vertex G hconn w hcodes))

theorem mixedPDimClosedForm_le_couponCollector (G : SimpleGraph V) :
    mixedPDimClosedForm G ≤ (Fintype.card V : Rat) * harmonic (Fintype.card V) := by
  classical
  exact pdimClosedForm_le_couponCollector (MixedResolving G)

/-- Proposition 6.4, including the maximal-neighbor equality characterization. -/
theorem mixedPDimClosedForm_eq_couponCollector_iff (G : SimpleGraph V) (hconn : G.Connected) :
    mixedPDimClosedForm G = (Fintype.card V : Rat) * harmonic (Fintype.card V) ↔
      ∀ w, ∃ v, IsMaximalNeighbor G w v := by
  classical
  rw [mixedPDimClosedForm, pdimClosedForm_eq_couponCollector_iff]
  constructor
  · intro h w
    by_contra hnone
    have hres := (coSingleton_mixed_resolving_iff G hconn w).mpr hnone
    have heq := h _ hres
    have hnot := Finset.notMem_erase w (Finset.univ : Finset V)
    rw [heq] at hnot
    exact hnot (Finset.mem_univ w)
  · intro h S hres
    apply Finset.eq_univ_iff_forall.mpr
    intro w
    by_contra hw
    have hsub : S ⊆ (Finset.univ : Finset V).erase w := by
      intro s hs
      exact Finset.mem_erase.mpr ⟨fun hsw => hw (hsw ▸ hs), Finset.mem_univ s⟩
    have hbig := ResolverSystem.resolving_mono (mixedSystem G) hsub hres
    exact (coSingleton_mixed_resolving_iff G hconn w).mp hbig (h w)

/-- The mixed part of Proposition 4.4. -/
theorem mixedPDimClosedForm_completeGraph [Nontrivial V] :
    mixedPDimClosedForm (⊤ : SimpleGraph V) = (Fintype.card V : Rat) * harmonic (Fintype.card V) := by
  apply (mixedPDimClosedForm_eq_couponCollector_iff (⊤ : SimpleGraph V) SimpleGraph.connected_top).mpr
  intro w
  obtain ⟨v, hv⟩ := exists_ne w
  refine ⟨v, hv.symm, fun u _ => ?_⟩
  by_cases huv : u = v
  · exact Or.inl huv
  · exact Or.inr huv

/-- Proposition 4.4: the only mixed resolving set of `K_n` is the full vertex set. -/
theorem mixed_resolving_completeGraph_iff [Nontrivial V] (S : Finset V) :
    MixedResolving (⊤ : SimpleGraph V) S ↔ S = Finset.univ := by
  classical
  refine ⟨fun hS => ?_, fun hS => hS ▸ full_mixed_resolving _ SimpleGraph.connected_top⟩
  have h := mixedPDimClosedForm_completeGraph (V := V)
  rw [mixedPDimClosedForm, pdimClosedForm_eq_couponCollector_iff] at h
  exact h S hS

end ProbMetricDimProof.Graph
