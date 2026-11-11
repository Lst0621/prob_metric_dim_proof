import ProbMetricDimProof.Graph.DisjointUnion
import ProbMetricDimProof.Graph.Path
import ProbMetricDimProof.Graph.Complete

/-! # The remaining numerical disjoint-union example -/

namespace ProbMetricDimProof.Graph

open SimpleGraph
attribute [local instance] Classical.propDecidable

theorem extendedVertex_resolving_iff_connected {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) (S : Finset V) :
    (extendedVertexSystem G).Resolving S ↔ (vertexSystem G).Resolving S := by
  constructor
  · intro h x y hxy
    obtain ⟨s, hs, hdist⟩ := h x y hxy
    refine ⟨s, hs, ?_⟩
    change G.edist s x ≠ G.edist s y at hdist
    rw [← (hc s x).coe_dist_eq_edist, ← (hc s y).coe_dist_eq_edist] at hdist
    exact_mod_cast hdist
  · intro h x y hxy
    obtain ⟨s, hs, hdist⟩ := h x y hxy
    refine ⟨s, hs, ?_⟩
    change G.edist s x ≠ G.edist s y
    rw [← (hc s x).coe_dist_eq_edist, ← (hc s y).coe_dist_eq_edist]
    exact_mod_cast hdist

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

end UnionExamples
end ProbMetricDimProof.Graph
