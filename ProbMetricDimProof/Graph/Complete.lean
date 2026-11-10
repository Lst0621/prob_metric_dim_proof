import ProbMetricDimProof.Graph.CoSingleton
import ProbMetricDimProof.PDim.InfiniteSampling

/-!
# Complete-graph resolving families and expectations

For a complete graph, the standard and edge resolving sets are exactly the
sets omitting at most one vertex (for edges the graph has at least three
vertices). This gives the standard and edge parts of Proposition 4.4.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem coSingleton_subset_of_card_pred_le
    (S : Finset V) (hcard : Fintype.card V - 1 ≤ S.card) (w : V) (hw : w ∉ S) :
    (Finset.univ : Finset V).erase w ⊆ S := by
  have hsub : S ⊆ (Finset.univ : Finset V).erase w := by
    intro v hv
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun h => hw (h ▸ hv)
  have hc : ((Finset.univ : Finset V).erase w).card ≤ S.card := by simpa using hcard
  exact (Finset.eq_of_subset_of_card_le hsub hc).symm.subset

private theorem two_missing_of_card_lt_pred (S : Finset V)
    (hcard : S.card < Fintype.card V - 1) : ∃ u v, u ∉ S ∧ v ∉ S ∧ u ≠ v := by
  have hc : 1 < ((Finset.univ : Finset V) \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hc
  exact ⟨u, v, (Finset.mem_sdiff.mp hu).2, (Finset.mem_sdiff.mp hv).2, huv⟩

/-- A standard resolving set of a complete graph omits at most one vertex. -/
theorem vertex_resolving_completeGraph_iff (S : Finset V) :
    (vertexSystem (⊤ : SimpleGraph V)).Resolving S ↔ Fintype.card V - 1 ≤ S.card := by
  constructor
  · intro hres
    by_contra hc
    obtain ⟨u, v, hu, hv, huv⟩ := two_missing_of_card_lt_pred S (by omega)
    obtain ⟨s, hs, hdist⟩ := hres u v huv
    have hsu : s ≠ u := fun heq => hu (heq ▸ hs)
    have hsv : s ≠ v := fun heq => hv (heq ▸ hs)
    exact hdist (by simp [vertexSystem, dist_top_of_ne hsu, dist_top_of_ne hsv])
  · intro hcard
    by_cases hall : S = Finset.univ
    · intro x y hxy
      refine ⟨x, by simp [hall], ?_⟩
      simp [vertexSystem, dist_top_of_ne hxy]
    · obtain ⟨w, hw⟩ := not_forall.mp (fun h => hall (Finset.eq_univ_iff_forall.mpr h))
      letI : Nonempty V := ⟨w⟩
      exact ResolverSystem.resolving_mono _
        (coSingleton_subset_of_card_pred_le S hcard w hw)
        (coSingleton_vertex_resolving _ SimpleGraph.connected_top w)

/-- For at least three vertices, edge resolving sets also omit at most one vertex. -/
theorem edge_resolving_completeGraph_iff (hn : 3 ≤ Fintype.card V) (S : Finset V) :
    (edgeSystem (⊤ : SimpleGraph V)).Resolving S ↔ Fintype.card V - 1 ≤ S.card := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro hres
    by_contra hc
    obtain ⟨u, v, hu, hv, huv⟩ := two_missing_of_card_lt_pred S (by omega)
    have hpair : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
      simp only [Finset.card_pair huv, Finset.card_univ]
      omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair
    have hwu : w ≠ u := fun heq => hw (by simp [heq])
    have hwv : w ≠ v := fun heq => hw (by simp [heq])
    let e := edgeOfAdj (⊤ : SimpleGraph V) hwu.symm
    let f := edgeOfAdj (⊤ : SimpleGraph V) hwv.symm
    have hef : e ≠ f := by
      intro h
      have he := Sym2.eq_iff.mp (congrArg Subtype.val h)
      rcases he with ⟨h, _⟩ | ⟨h, _⟩
      · exact huv h
      · exact hwu h.symm
    obtain ⟨s, hs, hdist⟩ := hres e f hef
    have hsu : s ≠ u := fun heq => hu (heq ▸ hs)
    have hsv : s ≠ v := fun heq => hv (heq ▸ hs)
    exact hdist (by simp [edgeSystem, e, f, dist_top_of_ne hsu, dist_top_of_ne hsv])
  · intro hcard
    by_cases hall : S = Finset.univ
    · rw [hall]
      exact full_edge_resolving _ SimpleGraph.connected_top
    · obtain ⟨w, hw⟩ := not_forall.mp (fun h => hall (Finset.eq_univ_iff_forall.mpr h))
      letI : Nonempty V := ⟨w⟩
      exact ResolverSystem.resolving_mono _
        (coSingleton_subset_of_card_pred_le S hcard w hw)
        (coSingleton_edge_resolving _ SimpleGraph.connected_top w)

private theorem nonResolvingCount_of_card_threshold
    (A : Finset V → Prop) [DecidablePred A] (m : Nat)
    (hA : ∀ S, A S ↔ m ≤ S.card) (k : Nat) :
    nonResolvingCount V A k = if k < m then Nat.choose (Fintype.card V) k else 0 := by
  unfold nonResolvingCount nonResolvingSubsets
  by_cases hk : k < m
  · rw [if_pos hk]
    have hfilter : ((Finset.univ : Finset V).powersetCard k).filter (fun S => ¬ A S) =
        (Finset.univ : Finset V).powersetCard k := by
      apply Finset.filter_eq_self.mpr
      intro S hS
      rw [hA S, (Finset.mem_powersetCard.mp hS).2]
      omega
    rw [hfilter, Finset.card_powersetCard, Finset.card_univ]
  · rw [if_neg hk]
    have hfilter : ((Finset.univ : Finset V).powersetCard k).filter (fun S => ¬ A S) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hS, hnA⟩ := Finset.mem_filter.mp hS
      apply hnA
      rw [hA S, (Finset.mem_powersetCard.mp hS).2]
      omega
    simp [hfilter]

theorem nonResolvingCount_completeGraph_vertex (k : Nat) :
    nonResolvingCount V (vertexSystem (⊤ : SimpleGraph V)).Resolving k =
      if k < Fintype.card V - 1 then Nat.choose (Fintype.card V) k else 0 := by
  classical
  exact nonResolvingCount_of_card_threshold _ _ vertex_resolving_completeGraph_iff k

theorem nonResolvingCount_completeGraph_edge (hn : 3 ≤ Fintype.card V) (k : Nat) :
    nonResolvingCount V (edgeSystem (⊤ : SimpleGraph V)).Resolving k =
      if k < Fintype.card V - 1 then Nat.choose (Fintype.card V) k else 0 := by
  classical
  exact nonResolvingCount_of_card_threshold _ _ (edge_resolving_completeGraph_iff hn) k

private theorem sum_couponWeight_range_pred (n : Nat) (hn : 0 < n) :
    (∑ k ∈ Finset.range (n - 1), couponWeight n k) = (n : Rat) * (harmonic n - 1) := by
  have hs := Finset.sum_range_succ (fun k => couponWeight n k) (n - 1)
  rw [Nat.sub_add_cancel hn, sum_couponWeight] at hs
  have hlast : couponWeight n (n - 1) = (n : Rat) := by
    simp [couponWeight, show n - (n - 1) = 1 by omega]
  rw [hlast] at hs
  nlinarith [hs]

private theorem pdimClosedForm_of_last_threshold
    (A : Finset V → Prop) [DecidablePred A] (hn : 0 < Fintype.card V)
    (hA : ∀ S, A S ↔ Fintype.card V - 1 ≤ S.card) :
    pdimClosedForm V A = (Fintype.card V : Rat) * (harmonic (Fintype.card V) - 1) := by
  unfold pdimClosedForm
  simp_rw [nonResolvingCount_of_card_threshold A _ hA]
  let n := Fintype.card V
  change (∑ k ∈ Finset.range n, couponWeight n k *
    ((if k < n - 1 then Nat.choose n k else 0 : Nat) : Rat) / (Nat.choose n k : Rat)) = _
  have hsplit := Finset.sum_range_succ (fun k => couponWeight n k *
    ((if k < n - 1 then Nat.choose n k else 0 : Nat) : Rat) / (Nat.choose n k : Rat)) (n - 1)
  rw [Nat.sub_add_cancel hn] at hsplit
  rw [hsplit]
  simp only [lt_self_iff_false, ↓reduceIte, Nat.cast_zero, mul_zero, zero_div, add_zero]
  calc
    (∑ k ∈ Finset.range (n - 1), couponWeight n k *
        ((if k < n - 1 then Nat.choose n k else 0 : Nat) : Rat) / (Nat.choose n k : Rat)) =
        ∑ k ∈ Finset.range (n - 1), couponWeight n k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hklt := Finset.mem_range.mp hk
      rw [if_pos hklt]
      exact mul_div_cancel_right₀ _ (ne_of_gt (choose_cast_pos (by omega : k < n)))
    _ = _ := sum_couponWeight_range_pred n hn

/-- The standard complete-graph expectation is `n (H_n - 1)`. -/
theorem pdimClosedForm_completeGraph_vertex (hn : 0 < Fintype.card V) :
    pdimClosedForm V (vertexSystem (⊤ : SimpleGraph V)).Resolving =
      (Fintype.card V : Rat) * (harmonic (Fintype.card V) - 1) :=
  pdimClosedForm_of_last_threshold _ hn vertex_resolving_completeGraph_iff

/-- The edge complete-graph expectation agrees with the standard expectation. -/
theorem pdimClosedForm_completeGraph_edge (hn : 3 ≤ Fintype.card V) :
    pdimClosedForm V (edgeSystem (⊤ : SimpleGraph V)).Resolving =
      (Fintype.card V : Rat) * (harmonic (Fintype.card V) - 1) :=
  pdimClosedForm_of_last_threshold _ (by omega) (edge_resolving_completeGraph_iff hn)

variable [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]

open MeasureTheory

/-- The standard formula as the expectation of the actual i.i.d. stopping time. -/
theorem expected_completeGraph_vertex :
    (∫ ω, (unboundedHittingTime (vertexSystem (⊤ : SimpleGraph V)).Resolving ∅ ω).toReal
      ∂iidDrawMeasure V) =
      ((Fintype.card V : Rat) * (harmonic (Fintype.card V) - 1) : Rat) := by
  rw [integral_hittingTime_eq_pdimClosedForm _
    (ResolverSystem.resolving_upwardClosed _) (full_vertex_resolving _ connected_top),
    pdimClosedForm_completeGraph_vertex Fintype.card_pos]

/-- The edge formula as the expectation of the actual i.i.d. stopping time. -/
theorem expected_completeGraph_edge (hn : 3 ≤ Fintype.card V) :
    (∫ ω, (unboundedHittingTime (edgeSystem (⊤ : SimpleGraph V)).Resolving ∅ ω).toReal
      ∂iidDrawMeasure V) =
      ((Fintype.card V : Rat) * (harmonic (Fintype.card V) - 1) : Rat) := by
  rw [integral_hittingTime_eq_pdimClosedForm _
    (ResolverSystem.resolving_upwardClosed _) (full_edge_resolving _ connected_top),
    pdimClosedForm_completeGraph_edge hn]

end ProbMetricDimProof.Graph
