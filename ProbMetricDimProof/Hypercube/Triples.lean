import ProbMetricDimProof.Hypercube.MixedResolving

/-! The low-level obstruction: three landmarks cannot resolve a cube of dimension ≥ 5. -/
namespace ProbMetricDimProof.Hypercube
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
attribute [local instance] Classical.propDecidable

theorem triple_nonresolving (hd : 5 ≤ Fintype.card I) (S : Finset (Vertex I))
    (hS : S.card = 3) : ¬ Graph.MixedResolving (cubeGraph I) S := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let T := S.erase x
  have hT : T.card = 2 := by dsimp [T]; rw [Finset.card_erase_of_mem hx, hS]
  let f : I → (T → Bool) := fun i s => decide (s.val i = x i)
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hc := Fintype.card_le_of_injective f hinj
    have hcard : Fintype.card (T → Bool) = 4 := by
      simp [Fintype.card_fun, Fintype.card_coe, hT]
    rw [hcard] at hc
    omega
  obtain ⟨i,j,hij,hinj⟩ := Function.not_injective_iff.mp hnotinj
  apply (nonresolving_iff_subset_equalizer S).mpr
  refine ⟨.edge (cubeEdge x i), .edge (cubeEdge x j), ?_, ?_⟩
  · intro h
    exact hinj (cubeEdge_injective x (ResolverSystem.MixedObj.edge.inj h))
  · intro s hs
    apply (mem_equalizer _ _ _).mpr
    simp only [Graph.mixed_dist_edge]
    have hi := edgeDist_cubeEdge_add s x i
    have hj := edgeDist_cubeEdge_add s x j
    have heq : (s i = x i) ↔ (s j = x j) := by
      by_cases h : s = x
      · simp [h]
      · have hsT : s ∈ T := Finset.mem_erase.mpr ⟨h,hs⟩
        have hcode := congrFun hij ⟨s,hsT⟩
        simpa [f] using hcode
    have hterm : (if s i = x i then 0 else 1 : Nat) =
        if s j = x j then 0 else 1 := by simp only [heq]
    omega

/-- The mixed resolving polynomial of `Q_d` has zero cubic coefficient for `d ≥ 5`. -/
theorem resolvingCount_three (d : Nat) (hd : 5 ≤ d) :
    resolvingCount (Vertex (Fin d)) (Graph.MixedResolving (cubeGraph (Fin d))) 3 = 0 := by
  unfold resolvingCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨hcard,hres⟩ := Finset.mem_filter.mp hS
  exact triple_nonresolving (by simpa using hd) S
    (Finset.mem_powersetCard.mp hcard).2 hres

/-- The numerical strict inequality used in the high-level comparison. -/
theorem dimension_mul_succ_lt_pow (d : Nat) (hd : 5 ≤ d) : d * (d+1) < 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

end ProbMetricDimProof.Hypercube
