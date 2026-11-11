import ProbMetricDimProof.Hypercube.Triples
import ProbMetricDimProof.Cycle.GraphModel
import ProbMetricDimProof.PDim.PolynomialFormula

/-! Proposition 7.2: mixed resolving profiles of hypercubes and cycles cross. -/
namespace ProbMetricDimProof.Hypercube
open SimpleGraph
attribute [local instance] Classical.propDecidable

theorem cycle_family_even {k : Nat} (hk : 2 ≤ k) :
    Graph.MixedResolving (cycleGraph (2*k)) = Cycle.EvenShapeResolvingFamily k hk := by
  funext S
  apply propext
  rw [Cycle.mixed_resolving_cycleGraph_iff (by omega)]
  change (Cycle.mixedSystem (2*k) (Cycle.even_len_pos hk)).Resolving S ↔
    ¬ (S.card ≤ 2 ∨ Cycle.InSomeBlock (Cycle.even_len_pos hk) k S)
  constructor
  · intro hres hbad
    exact ((Cycle.even_nonResolving_iff_block_or_small hk S).mpr hbad) hres
  · intro hnotbad
    by_contra hnotres
    exact hnotbad ((Cycle.even_nonResolving_iff_block_or_small hk S).mp hnotres)

theorem cycle_nonResolvingCount_even {k j : Nat} (hk : 2 ≤ k) (hj : 3 ≤ j) :
    nonResolvingCount (Fin (2*k)) (Graph.MixedResolving (cycleGraph (2*k))) j =
      2*k * Nat.choose (k-1) (j-1) := by
  rw [cycle_family_even hk]
  exact Cycle.evenShape_nonResolvingCount_eq_mul_choose_of_three_le hk hj

theorem cycle_nonResolvingCount_half {k : Nat} (hk : 3 ≤ k) :
    nonResolvingCount (Fin (2*k)) (Graph.MixedResolving (cycleGraph (2*k))) k = 2*k := by
  rw [cycle_nonResolvingCount_even (by omega) hk, Nat.choose_self, Nat.mul_one]

private theorem choose_three_six (n : Nat) :
    Nat.choose n 3 * 6 = n * (n-1) * (n-2) := by
  have h2 := Nat.choose_succ_right_eq n 1
  have h3 := Nat.choose_succ_right_eq n 2
  simp only [Nat.choose_one_right] at h2
  nlinarith

private theorem choose_even_three_gt (k : Nat) (hk : 3 ≤ k) :
    2*k * Nat.choose (k-1) 2 < Nat.choose (2*k) 3 := by
  have hc3 := choose_three_six (2*k)
  have hc2 := Nat.choose_succ_right_eq (k-1) 1
  simp only [Nat.choose_one_right] at hc2
  have hpred : k-1-1 = k-2 := by omega
  rw [hpred] at hc2
  have hkpos : 0 < k-1 := by omega
  have hpos : 0 < 2*k*(k-1)*(k+4) := by positivity
  have heq : Nat.choose (2*k) 3 * 6 =
      (2*k * Nat.choose (k-1) 2) * 6 + 2*k*(k-1)*(k+4) := by
    calc
      Nat.choose (2*k) 3 * 6 = 2*k * (2*k-1) * (2*k-2) := hc3
      _ = 2*k * ((k-1)*(k-2)) * 3 + 2*k*(k-1)*(k+4) := by
        let t := k-3
        have h1 : 2*k-1 = 2*t+5 := by dsimp [t]; omega
        have h2 : 2*k-2 = 2*t+4 := by dsimp [t]; omega
        have h3 : k-1 = t+2 := by dsimp [t]; omega
        have h4 : k-2 = t+1 := by dsimp [t]; omega
        have hK : k = t+3 := by dsimp [t]; omega
        rw [h1,h2,h3,h4,hK]
        ring
      _ = (2*k * Nat.choose (k-1) 2) * 6 + 2*k*(k-1)*(k+4) := by
        rw [← hc2]
        ring
  omega

theorem cycle_resolvingCount_three_pos {k : Nat} (hk : 3 ≤ k) :
    0 < resolvingCount (Fin (2*k)) (Graph.MixedResolving (cycleGraph (2*k))) 3 := by
  have h := resolvingCount_add_nonResolvingCount
    (Graph.MixedResolving (cycleGraph (2*k))) 3
  rw [cycle_nonResolvingCount_even (by omega) (by omega), Fintype.card_fin] at h
  change resolvingCount (Fin (2*k)) (Graph.MixedResolving (cycleGraph (2*k))) 3 +
    2*k*Nat.choose (k-1) 2 = Nat.choose (2*k) 3 at h
  have := choose_even_three_gt k hk
  omega

/-- The two strict inequalities displayed in Proposition 7.2, for the actual
graph mixed resolving systems. -/
theorem hypercube_cycle_profile_crossing (d : Nat) (hd : 5 ≤ d) :
    resolvingCount (Vertex (Fin d)) (Graph.MixedResolving (cubeGraph (Fin d))) 3 = 0 ∧
    0 < resolvingCount (Fin (2^d)) (Graph.MixedResolving (cycleGraph (2^d))) 3 ∧
    nonResolvingCount (Vertex (Fin d)) (Graph.MixedResolving (cubeGraph (Fin d)))
      (2^(d-1)) = d*(d+1) ∧
    d*(d+1) < 2^d ∧
    nonResolvingCount (Fin (2^d)) (Graph.MixedResolving (cycleGraph (2^d)))
      (2^(d-1)) = 2^d := by
  have hpow : 2 * 2^(d-1) = 2^d := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ]
    omega
  have hk : 3 ≤ 2^(d-1) := by
    have h : 2^2 ≤ 2^(d-1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨resolvingCount_three d hd, ?_, nonResolvingCount_half d (by omega),
    dimension_mul_succ_lt_pow d hd, ?_⟩
  · rw [← hpow]
    exact cycle_resolvingCount_three_pos hk
  · rw [← hpow]
    exact cycle_nonResolvingCount_half hk

/-- Neither of the two mixed resolving polynomials dominates the other
coefficientwise. -/
theorem hypercube_cycle_not_coefficientwise_comparable (d : Nat) (hd : 5 ≤ d) :
    (¬ ∀ k, (Graph.mixedResolvingPolynomial (cubeGraph (Fin d))).coeff k ≤
      (Graph.mixedResolvingPolynomial (cycleGraph (2^d))).coeff k) ∧
    (¬ ∀ k, (Graph.mixedResolvingPolynomial (cycleGraph (2^d))).coeff k ≤
      (Graph.mixedResolvingPolynomial (cubeGraph (Fin d))).coeff k) := by
  obtain ⟨hQ3,hC3,hQhalf,hlt,hChalf⟩ := hypercube_cycle_profile_crossing d hd
  constructor
  · intro h
    have hcoeff := h (2^(d-1))
    simp only [Graph.mixedResolvingPolynomial, coeff_resolvingPolynomial] at hcoeff
    have hQ := resolvingCount_add_nonResolvingCount
      (Graph.MixedResolving (cubeGraph (Fin d))) (2^(d-1))
    have hC := resolvingCount_add_nonResolvingCount
      (Graph.MixedResolving (cycleGraph (2^d))) (2^(d-1))
    rw [hQhalf, card_vertex, Fintype.card_fin] at hQ
    rw [hChalf, Fintype.card_fin] at hC
    omega
  · intro h
    have hcoeff := h 3
    simp only [Graph.mixedResolvingPolynomial, coeff_resolvingPolynomial] at hcoeff
    rw [hQ3] at hcoeff
    omega

end ProbMetricDimProof.Hypercube
