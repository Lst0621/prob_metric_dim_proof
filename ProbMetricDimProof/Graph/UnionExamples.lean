import ProbMetricDimProof.Graph.DisjointUnion
import ProbMetricDimProof.Graph.Path
import ProbMetricDimProof.Graph.Complete

/-! # The remaining numerical disjoint-union example -/

namespace ProbMetricDimProof.Graph

open SimpleGraph
attribute [local instance] Classical.propDecidable

theorem standard_polynomial_eq_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc : G.Connected) :
    UnionNotion.standard.polynomial G = resolvingPolynomial V (vertexSystem G).Resolving :=
  resolvingPolynomial_congr (extendedVertex_resolving_iff_connected G hc)

theorem standard_noTrivial_connected {V : Type*} [Nontrivial V]
    (G : SimpleGraph V) (hc : G.Connected) : UnionNotion.standard.NoTrivial G := by
  intro c ⟨x, hx, huniq⟩
  obtain ⟨y, hyx⟩ := exists_ne (α := V) x
  apply hyx
  apply huniq y
  exact (ConnectedComponent.sound (hc y x)).trans hx

namespace UnionExamples

private theorem pathSix_polynomial : UnionNotion.standard.polynomial (pathGraph 6) =
    (1 + Polynomial.X)^6 - (1 + 4 * Polynomial.X : Polynomial Int) := by
  rw [standard_polynomial_eq_connected _ ⟨pathGraph_preconnected _⟩]
  have h := resolvingPolynomial_add_nonResolvingPolynomial
    (V := Fin 6) (vertexSystem (pathGraph 6)).Resolving
  rw [path_nonResolvingPolynomial (by decide : 2 ≤ 6), Fintype.card_fin] at h
  exact eq_sub_iff_add_eq.mpr (by simpa using h)

set_option maxRecDepth 100000 in
private theorem completeSix_polynomial : UnionNotion.standard.polynomial (⊤ : SimpleGraph (Fin 6)) =
    6 * Polynomial.X^5 + Polynomial.X^6 := by
  rw [standard_polynomial_eq_connected _ connected_top]
  ext k
  rw [coeff_resolvingPolynomial]
  have hs := resolvingCount_add_nonResolvingCount (vertexSystem (⊤ : SimpleGraph (Fin 6))).Resolving k
  rw [nonResolvingCount_completeGraph_vertex, Fintype.card_fin] at hs
  by_cases hk : k < 7
  · interval_cases k <;>
      norm_num [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow] at hs ⊢ <;>
      omega
  · have hchoose : Nat.choose 6 k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hr : resolvingCount (Fin 6) (vertexSystem (⊤ : SimpleGraph (Fin 6))).Resolving k = 0 := by
      rw [hchoose] at hs
      omega
    simp [hr, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow,
      show k ≠ 5 by omega, show k ≠ 6 by omega]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The value quoted following Theorem 5.5. -/
theorem pathSix_union_completeSix_pdim :
    UnionNotion.standard.pdim ((pathGraph 6) ⊕g (⊤ : SimpleGraph (Fin 6))) = 13459 / 770 := by
  rw [UnionNotion.disjointUnion_pdim _ _ _
    (Or.inl (standard_noTrivial_connected _ ⟨pathGraph_preconnected _⟩)),
    pathSix_polynomial, completeSix_polynomial]
  norm_num [couponPolynomialFunctional, couponSum, couponWeight, harmonic,
    Polynomial.coeff_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_one_add_X_pow, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one, Finset.sum_range_succ,
    Finset.Nat.antidiagonal_eq_map, Finset.sum_map, Nat.choose]

/-- The distance-table graph used for `P_3` in Example 5.4 is Mathlib's path. -/
theorem pathThreeGraph_eq_pathGraph : pathThreeGraph = pathGraph 3 := by
  ext u v
  rw [pathGraph_adj]
  change pathThreeTable u v = 1 ↔ _
  revert u v
  decide

theorem firstGraph_union_pathGraph_three_pdim :
    UnionNotion.standard.pdim (firstGraph ⊕g pathGraph 3) = 1011 / 140 := by
  rw [← pathThreeGraph_eq_pathGraph]
  exact firstGraph_union_pathThree_pdim

theorem secondGraph_union_pathGraph_three_pdim :
    UnionNotion.standard.pdim (secondGraph ⊕g pathGraph 3) = 1989 / 280 := by
  rw [← pathThreeGraph_eq_pathGraph]
  exact secondGraph_union_pathThree_pdim

theorem pathGraph_three_union_pdim :
    UnionNotion.standard.pdim (pathGraph 3 ⊕g pathGraph 3) = 9 / 2 := by
  rw [← pathThreeGraph_eq_pathGraph]
  exact pathThree_union_pathThree_pdim

private theorem standard_pdim_pathGraph {n : Nat} (hn : 2 ≤ n) :
    UnionNotion.standard.pdim (pathGraph n) = (2 * (n : Rat) - 3) / ((n : Rat) - 1) := by
  haveI : NeZero n := ⟨by omega⟩
  rw [UnionNotion.standard_pdim_eq_connected _ ⟨pathGraph_preconnected _⟩, path_pdimClosedForm hn]

private theorem standard_pdim_completeSix :
    UnionNotion.standard.pdim (⊤ : SimpleGraph (Fin 6)) = 87 / 10 := by
  rw [UnionNotion.standard_pdim_eq_connected _ connected_top,
    pdimClosedForm_completeGraph_vertex (by decide)]
  norm_num [harmonic, Finset.sum_range_succ]

/-- Following Theorem 5.5: for `P_6 ⊔ K_6` the lower bound is `2 pdim(K_6) = 87/5`, and the
exact value exceeds it by less than half a percent. -/
theorem pathSix_union_completeSix_near_lower_bound :
    max ((12 : Rat) / 6 * UnionNotion.standard.pdim (pathGraph 6))
        ((12 : Rat) / 6 * UnionNotion.standard.pdim (⊤ : SimpleGraph (Fin 6))) = 87 / 5 ∧
      (87 : Rat) / 5 < UnionNotion.standard.pdim ((pathGraph 6) ⊕g (⊤ : SimpleGraph (Fin 6))) ∧
      UnionNotion.standard.pdim ((pathGraph 6) ⊕g (⊤ : SimpleGraph (Fin 6))) <
        (1 + 1 / 200) * (87 / 5) := by
  rw [standard_pdim_pathGraph (by decide), standard_pdim_completeSix,
    pathSix_union_completeSix_pdim]
  norm_num

/-- Following Theorem 5.5: for `P_3 ⊔ P_3` the lower bound is `2 pdim(P_3) = 3`, and the exact
value `9/2` is `3/2` times it. -/
theorem pathThree_union_pathThree_vs_lower_bound :
    (6 : Rat) / 3 * UnionNotion.standard.pdim (pathGraph 3) = 3 ∧
      UnionNotion.standard.pdim (pathGraph 3 ⊕g pathGraph 3) = 3 / 2 * 3 := by
  rw [standard_pdim_pathGraph (by decide), pathGraph_three_union_pdim]
  norm_num

end UnionExamples
end ProbMetricDimProof.Graph
