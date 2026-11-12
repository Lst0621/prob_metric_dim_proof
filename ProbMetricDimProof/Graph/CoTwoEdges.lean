import ProbMetricDimProof.Graph.CoSingleton

/-!
# Equal edge codes after omitting two vertices

The zero coordinates identify all marked endpoints. Distinct edges with the
same code therefore share a marked endpoint and join it to the two omitted
vertices. This is the local geometric step in the edge-maximum criterion.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem edge_val_eq_pair_of_endpoints_omitted (G : SimpleGraph V) (x y : V)
    (e : G.edgeSet) (h : ∀ v, v ∈ e.val → v = x ∨ v = y) :
    e.val = s(x, y) := by
  obtain ⟨a, b, hab, rfl⟩ := exists_edge_endpoints G e
  have ha := h a (by simp [edgeOfAdj])
  have hb := h b (by simp [edgeOfAdj])
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact False.elim (hab.ne rfl)
  · rfl
  · exact Sym2.eq_swap
  · exact False.elim (hab.ne rfl)

omit [Fintype V] [DecidableEq V] in
theorem edge_endpoints_from_mem (G : SimpleGraph V) (e : G.edgeSet) {u : V}
    (hu : u ∈ e.val) : ∃ v, ∃ huv : G.Adj u v, e = edgeOfAdj G huv := by
  obtain ⟨a, b, hab, rfl⟩ := exists_edge_endpoints G e
  have hmem : u = a ∨ u = b := by simpa only [edgeOfAdj, Sym2.mem_iff] using hu
  rcases hmem with rfl | rfl
  · exact ⟨b, hab, rfl⟩
  · exact ⟨a, hab.symm, Subtype.ext Sym2.eq_swap⟩

theorem edge_pair_of_coTwo_codes (G : SimpleGraph V) (hc : G.Connected)
    {x y : V} (hxy : x ≠ y) {e f : G.edgeSet} (hef : e ≠ f)
    (hcodes : ∀ s ∈ ((Finset.univ.erase x).erase y), edgeDist G s e = edgeDist G s f) :
    ∃ u ∈ ((Finset.univ.erase x).erase y), ∃ hux : G.Adj u x, ∃ huy : G.Adj u y,
      (e = edgeOfAdj G hux ∧ f = edgeOfAdj G huy) ∨
      (f = edgeOfAdj G hux ∧ e = edgeOfAdj G huy) := by
  let S := ((Finset.univ : Finset V).erase x).erase y
  have hzero (s : V) (hs : s ∈ S) : s ∈ e.val ↔ s ∈ f.val := by
    rw [← edgeDist_eq_zero_iff G hc, ← edgeDist_eq_zero_iff G hc, hcodes s hs]
  have hex : ∃ u ∈ S, u ∈ e.val := by
    by_contra hnone
    have heomit : ∀ v, v ∈ e.val → v = x ∨ v = y := by
      intro v hv
      by_contra hvnot
      have hvs : v ∈ S := by simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      exact hnone ⟨v, hvs, hv⟩
    have hfomit : ∀ v, v ∈ f.val → v = x ∨ v = y := by
      intro v hv
      by_contra hvnot
      have hvs : v ∈ S := by simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      exact hnone ⟨v, hvs, (hzero v hvs).mpr hv⟩
    exact hef (Subtype.ext ((edge_val_eq_pair_of_endpoints_omitted G x y e heomit).trans
      (edge_val_eq_pair_of_endpoints_omitted G x y f hfomit).symm))
  obtain ⟨u, huS, hue⟩ := hex
  have huf := (hzero u huS).mp hue
  obtain ⟨a, hua, rfl⟩ := edge_endpoints_from_mem G e hue
  obtain ⟨b, hub, rfl⟩ := edge_endpoints_from_mem G f huf
  have hab : a ≠ b := by intro heq; subst b; exact hef rfl
  have haomit : a = x ∨ a = y := by
    by_contra hnone
    have haS : a ∈ S := by simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    have haf := (hzero a haS).mp (by simp [edgeOfAdj])
    have hmem : a = u ∨ a = b := by simpa only [edgeOfAdj, Sym2.mem_iff] using haf
    exact hmem.elim hua.ne' hab
  have hbomit : b = x ∨ b = y := by
    by_contra hnone
    have hbS : b ∈ S := by simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    have hbe := (hzero b hbS).mpr (by simp [edgeOfAdj])
    have hmem : b = u ∨ b = a := by simpa only [edgeOfAdj, Sym2.mem_iff] using hbe
    exact hmem.elim hub.ne' hab.symm
  rcases haomit with rfl | rfl <;> rcases hbomit with rfl | rfl
  · exact False.elim (hab rfl)
  · exact ⟨u, huS, hua, hub, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨u, huS, hub, hua, Or.inr ⟨rfl, rfl⟩⟩
  · exact False.elim (hab rfl)

end ProbMetricDimProof.Graph
