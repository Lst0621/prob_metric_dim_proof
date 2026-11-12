import ProbMetricDimProof.Graph.Extremal
import ProbMetricDimProof.PDim.WithoutReplacement

/-!
# Standard graph extrema for sampling without replacement

The unnumbered consequence following Theorem 6.2 has the same path and
complete-graph equality cases. The proof compares non-resolving profiles
with the strictly positive without-replacement weights; it does not transfer
an ordering of with-replacement numerical expectations.
-/

namespace ProbMetricDimProof

open scoped BigOperators

theorem withoutReplacementSum_eq_iff {n : Nat} {a b : Nat → Rat}
    (h : ∀ k, k < n → a k ≤ b k) :
    withoutReplacementSum n a = withoutReplacementSum n b ↔
      ∀ k, k < n → a k = b k := by
  constructor
  · intro heq k hk
    by_contra hne
    have hlt := withoutReplacementSum_lt h ⟨k, hk, lt_of_le_of_ne (h k hk) hne⟩
    exact (ne_of_lt hlt) heq
  · intro heq
    exact Finset.sum_congr rfl fun k hk => by rw [heq k (Finset.mem_range.mp hk)]

namespace Graph

open SimpleGraph

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Standard expected resolution time under uniform sampling without replacement. -/
noncomputable def vertexWithoutReplacementValue (G : SimpleGraph V) : Rat :=
  withoutReplacementSum (Fintype.card V)
    (fun k => (nonResolvingCount V (vertexSystem G).Resolving k : Rat))

theorem vertexWithoutReplacementValue_iso
    {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    vertexWithoutReplacementValue G = vertexWithoutReplacementValue H := by
  unfold vertexWithoutReplacementValue withoutReplacementSum
  rw [Fintype.card_congr f.toEquiv]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [vertex_nonResolvingCount_iso f]

private theorem path_profile_le_of_no_singletons (A : Finset V → Prop)
    (hn : 2 ≤ Fintype.card V) (hA : UpwardClosed A) (hs : ∀ v, ¬ A {v}) :
    (∀ k, nonResolvingCount (Fin (Fintype.card V))
      (vertexSystem (pathGraph (Fintype.card V))).Resolving k ≤
        nonResolvingCount V A k) ∧
    nonResolvingCount (Fin (Fintype.card V))
      (vertexSystem (pathGraph (Fintype.card V))).Resolving 1 <
        nonResolvingCount V A 1 := by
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
  constructor
  · intro k
    rw [path_nonResolvingCount hn]
    split_ifs with hk0 hk1
    · simp [hk0, hzero]
    · subst k
      rw [hone]
      omega
    · exact Nat.zero_le _
  · rw [path_nonResolvingCount hn, hone]
    simp only [one_ne_zero, if_false, if_true]
    omega

theorem vertexWithoutReplacementValue_lt_of_not_path
    (G : SimpleGraph V) (hc : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hP : ¬ IsPathGraph G) :
    vertexWithoutReplacementValue (pathGraph (Fintype.card V)) <
      vertexWithoutReplacementValue G := by
  have hs : ∀ v, ¬ (vertexSystem G).Resolving {v} :=
    fun v hres => hP (isPathGraph_of_resolving_singleton G hc v hres)
  obtain ⟨hle, hstrict⟩ := path_profile_le_of_no_singletons
    (vertexSystem G).Resolving hn (ResolverSystem.resolving_upwardClosed _) hs
  unfold vertexWithoutReplacementValue
  simp only [Fintype.card_fin]
  apply withoutReplacementSum_lt
  · intro k _
    exact_mod_cast hle k
  · exact ⟨1, by omega, by exact_mod_cast hstrict⟩

theorem vertexWithoutReplacementValue_eq_path_of_isPathGraph
    (G : SimpleGraph V) (hP : IsPathGraph G) :
    vertexWithoutReplacementValue G =
      vertexWithoutReplacementValue (pathGraph (Fintype.card V)) := by
  obtain ⟨f⟩ := hP
  exact vertexWithoutReplacementValue_iso f

/-- The standard without-replacement minimum is attained by the path. -/
theorem vertexWithoutReplacementValue_ge_path
    (G : SimpleGraph V) (hc : G.Connected) (hn : 2 ≤ Fintype.card V) :
    vertexWithoutReplacementValue (pathGraph (Fintype.card V)) ≤
      vertexWithoutReplacementValue G := by
  by_cases hP : IsPathGraph G
  · exact le_of_eq (vertexWithoutReplacementValue_eq_path_of_isPathGraph G hP).symm
  · exact le_of_lt (vertexWithoutReplacementValue_lt_of_not_path G hc hn hP)

/-- Equality at the standard without-replacement minimum recognizes paths. -/
theorem vertexWithoutReplacementValue_eq_path_iff
    (G : SimpleGraph V) (hc : G.Connected) (hn : 2 ≤ Fintype.card V) :
    vertexWithoutReplacementValue G =
      vertexWithoutReplacementValue (pathGraph (Fintype.card V)) ↔ IsPathGraph G := by
  constructor
  · intro heq
    by_contra hP
    exact (ne_of_gt (vertexWithoutReplacementValue_lt_of_not_path G hc hn hP)) heq
  · exact vertexWithoutReplacementValue_eq_path_of_isPathGraph G

private theorem vertex_profile_le_complete (G : SimpleGraph V) (hc : G.Connected)
    (k : Nat) :
    nonResolvingCount V (vertexSystem G).Resolving k ≤
      nonResolvingCount V (vertexSystem (⊤ : SimpleGraph V)).Resolving k :=
  nonResolvingCount_antitone
    (fun S hS => vertex_resolving_of_card_pred_le G hc S
      ((vertex_resolving_completeGraph_iff S).mp hS)) k

/-- The complete graph maximizes the standard without-replacement expectation. -/
theorem vertexWithoutReplacementValue_le_complete
    (G : SimpleGraph V) (hc : G.Connected) :
    vertexWithoutReplacementValue G ≤ vertexWithoutReplacementValue (⊤ : SimpleGraph V) := by
  apply withoutReplacementSum_mono
  intro k _
  exact_mod_cast vertex_profile_le_complete G hc k

/-- Equality of two positive profile functionals is the same under an
established profile comparison; only this equality implication is transferred. -/
theorem vertexWithoutReplacementValue_eq_complete_iff
    (G : SimpleGraph V) (hc : G.Connected) :
    vertexWithoutReplacementValue G = vertexWithoutReplacementValue (⊤ : SimpleGraph V) ↔
      G = ⊤ := by
  have hle (k : Nat) (_hk : k < Fintype.card V) :
      (nonResolvingCount V (vertexSystem G).Resolving k : Rat) ≤
        (nonResolvingCount V (vertexSystem (⊤ : SimpleGraph V)).Resolving k : Rat) := by
    exact_mod_cast vertex_profile_le_complete G hc k
  have hfunctionals : vertexWithoutReplacementValue G =
      vertexWithoutReplacementValue (⊤ : SimpleGraph V) ↔
      pdimClosedForm V (vertexSystem G).Resolving =
        pdimClosedForm V (vertexSystem (⊤ : SimpleGraph V)).Resolving :=
    (withoutReplacementSum_eq_iff hle).trans (couponSum_eq_iff hle).symm
  rw [hfunctionals, pdimClosedForm_completeGraph_vertex
    (Fintype.card_pos_iff.mpr hc.nonempty)]
  exact vertex_pdim_eq_complete_iff G hc

theorem vertexWithoutReplacementValue_path {n : Nat} (hn : 2 ≤ n) :
    vertexWithoutReplacementValue (pathGraph n) = 2 - 2 / (n : Rat) := by
  unfold vertexWithoutReplacementValue withoutReplacementSum
  simp only [Fintype.card_fin, path_nonResolvingCount hn]
  have hterm (k : Nat) :
      ((if k = 0 then 1 else if k = 1 then n - 2 else 0 : Nat) : Rat) /
          (Nat.choose n k : Rat) =
        (if k = 0 then (1 : Rat) else 0) +
          (if k = 1 then ((n - 2 : Nat) : Rat) / (n : Rat) else 0) := by
    by_cases hzero : k = 0
    · subst k
      simp
    · by_cases hone : k = 1
      · subst k
        simp
      · simp [hzero, hone]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq' (Finset.range n),
    if_pos (Finset.mem_range.mpr (by omega : 0 < n)),
    if_pos (Finset.mem_range.mpr hn)]
  rw [Nat.cast_sub hn]
  have hnz : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  push_cast
  field_simp
  ring

theorem vertexWithoutReplacementValue_complete (hn : 0 < Fintype.card V) :
    vertexWithoutReplacementValue (⊤ : SimpleGraph V) = ((Fintype.card V - 1 : Nat) : Rat) := by
  unfold vertexWithoutReplacementValue withoutReplacementSum
  have hterm (k : Nat) (hk : k ∈ Finset.range (Fintype.card V)) :
      (nonResolvingCount V (vertexSystem (⊤ : SimpleGraph V)).Resolving k : Rat) /
          (Nat.choose (Fintype.card V) k : Rat) =
        if k < Fintype.card V - 1 then 1 else 0 := by
    rw [nonResolvingCount_completeGraph_vertex]
    by_cases hsmall : k < Fintype.card V - 1
    · rw [if_pos hsmall, if_pos hsmall]
      exact div_self (by exact_mod_cast
        Nat.choose_ne_zero (by have := Finset.mem_range.mp hk; omega))
    · simp [hsmall]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_filter]
  have hfilter : ((Finset.range (Fintype.card V)).filter
      (fun k => k < Fintype.card V - 1)) = Finset.range (Fintype.card V - 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter]
  simp

/-- Numerical form of the standard without-replacement bounds. -/
theorem vertexWithoutReplacementValue_bounds
    (G : SimpleGraph V) (hc : G.Connected) (hn : 2 ≤ Fintype.card V) :
    2 - 2 / (Fintype.card V : Rat) ≤ vertexWithoutReplacementValue G ∧
      vertexWithoutReplacementValue G ≤ ((Fintype.card V - 1 : Nat) : Rat) := by
  constructor
  · rw [← vertexWithoutReplacementValue_path hn]
    exact vertexWithoutReplacementValue_ge_path G hc hn
  · rw [← vertexWithoutReplacementValue_complete (by omega : 0 < Fintype.card V)]
    exact vertexWithoutReplacementValue_le_complete G hc

theorem vertexWithoutReplacementValue_eq_lower_iff
    (G : SimpleGraph V) (hc : G.Connected) (hn : 2 ≤ Fintype.card V) :
    vertexWithoutReplacementValue G = 2 - 2 / (Fintype.card V : Rat) ↔ IsPathGraph G := by
  rw [← vertexWithoutReplacementValue_path hn]
  exact vertexWithoutReplacementValue_eq_path_iff G hc hn

theorem vertexWithoutReplacementValue_eq_upper_iff
    (G : SimpleGraph V) (hc : G.Connected) (hn : 2 ≤ Fintype.card V) :
    vertexWithoutReplacementValue G = ((Fintype.card V - 1 : Nat) : Rat) ↔ G = ⊤ := by
  rw [← vertexWithoutReplacementValue_complete (by omega : 0 < Fintype.card V)]
  exact vertexWithoutReplacementValue_eq_complete_iff G hc

/-- Actual uniform-permutation mean equals the graph's without-replacement value. -/
theorem vertex_withoutReplacementTime_uniform_average
    (G : SimpleGraph V) (hc : G.Connected) :
    (∑ π : Equiv.Perm V,
      (withoutReplacementTime (vertexSystem G).Resolving (full_vertex_resolving G hc) π : Rat)) /
        (Fintype.card (Equiv.Perm V) : Rat) = vertexWithoutReplacementValue G :=
  withoutReplacementTime_uniform_average _ (ResolverSystem.resolving_upwardClosed _)
    (full_vertex_resolving G hc)

open MeasureTheory in
theorem integral_vertex_withoutReplacementTime
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (G : SimpleGraph V) (hc : G.Connected) :
    (∫ π, (withoutReplacementTime (vertexSystem G).Resolving
      (full_vertex_resolving G hc) π : Real)
      ∂(uniformFinitePMF (Equiv.Perm V)).toMeasure) =
        (vertexWithoutReplacementValue G : Real) :=
  integral_withoutReplacementTime _ (ResolverSystem.resolving_upwardClosed _)
    (full_vertex_resolving G hc)

open MeasureTheory in
theorem integral_vertex_withoutReplacementTime_bounds
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (G : SimpleGraph V) (hc : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((2 - 2 / (Fintype.card V : Rat) : Rat) : Real) ≤
      (∫ π, (withoutReplacementTime (vertexSystem G).Resolving
        (full_vertex_resolving G hc) π : Real)
        ∂(uniformFinitePMF (Equiv.Perm V)).toMeasure) ∧
    (∫ π, (withoutReplacementTime (vertexSystem G).Resolving
        (full_vertex_resolving G hc) π : Real)
        ∂(uniformFinitePMF (Equiv.Perm V)).toMeasure) ≤
      ((Fintype.card V - 1 : Nat) : Real) := by
  rw [integral_vertex_withoutReplacementTime G hc]
  exact_mod_cast vertexWithoutReplacementValue_bounds G hc hn

open MeasureTheory in
theorem integral_vertex_withoutReplacementTime_eq_lower_iff
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (G : SimpleGraph V) (hc : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (∫ π, (withoutReplacementTime (vertexSystem G).Resolving
      (full_vertex_resolving G hc) π : Real)
      ∂(uniformFinitePMF (Equiv.Perm V)).toMeasure) =
      ((2 - 2 / (Fintype.card V : Rat) : Rat) : Real) ↔ IsPathGraph G := by
  rw [integral_vertex_withoutReplacementTime G hc]
  exact_mod_cast vertexWithoutReplacementValue_eq_lower_iff G hc hn

open MeasureTheory in
theorem integral_vertex_withoutReplacementTime_eq_upper_iff
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (G : SimpleGraph V) (hc : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (∫ π, (withoutReplacementTime (vertexSystem G).Resolving
      (full_vertex_resolving G hc) π : Real)
      ∂(uniformFinitePMF (Equiv.Perm V)).toMeasure) =
      ((Fintype.card V - 1 : Nat) : Real) ↔ G = ⊤ := by
  rw [integral_vertex_withoutReplacementTime G hc]
  exact_mod_cast vertexWithoutReplacementValue_eq_upper_iff G hc hn

end Graph
end ProbMetricDimProof
