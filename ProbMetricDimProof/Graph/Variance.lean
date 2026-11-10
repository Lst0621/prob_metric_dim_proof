import ProbMetricDimProof.PDim.SecondMoment
import ProbMetricDimProof.Graph.Path
import ProbMetricDimProof.Graph.Complete
import ProbMetricDimProof.Cycle.StandardResolving
import ProbMetricDimProof.Cycle.GraphModel
import Mathlib.Data.Nat.Choose.Cast

/-!
# Variances for explicit graph families

These are evaluations of the general probability-space variance formula.
-/

namespace ProbMetricDimProof.Graph

open SimpleGraph MeasureTheory
open scoped BigOperators

attribute [local instance] Classical.propDecidable

private theorem sum_range_eq_zero_one {R : Type*} [AddCommMonoid R]
    {n : Nat} (hn : 2 ≤ n) (f : Nat → R) (h : ∀ k, 2 ≤ k → f k = 0) :
    (∑ k ∈ Finset.range n, f k) = f 0 + f 1 := by
  have hsub : ({0, 1} : Finset Nat) ⊆ Finset.range n := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  calc
    (∑ k ∈ Finset.range n, f k) = ∑ k ∈ ({0, 1} : Finset Nat), f k := by
      symm
      apply Finset.sum_subset hsub
      intro k hk hknot
      exact h k (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hknot; omega)
    _ = _ := by simp

private theorem secondMomentWeight_zero {n : Nat} (hn : 0 < n) :
    secondMomentWeight n 0 = 1 := by
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp [secondMomentWeight, hn0, pow_two]

private theorem secondMomentWeight_one {n : Nat} (hn : 2 ≤ n) :
    secondMomentWeight n 1 = (n : Rat) * (3 * n - 1) / ((n : Rat) - 1) ^ 2 := by
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : Rat) - 1 ≠ 0 := by
    have hnR : (2 : Rat) ≤ n := by exact_mod_cast hn
    linarith
  have hh : harmonic n - harmonic (n - 1) = (n : Rat)⁻¹ := by
    have hrec := harmonic_succ (n - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hrec
    rw [hrec]
    simp
  unfold secondMomentWeight
  rw [hh, Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  field_simp [hn0, hn1]
  ring

private theorem secondMomentWeight_two {n : Nat} (hn : 3 ≤ n) :
    secondMomentWeight n 2 =
      (n : Rat) * (5 * n ^ 2 - 9 * n + 2) / (((n : Rat) - 2) ^ 2 * ((n : Rat) - 1)) := by
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : Rat) - 1 ≠ 0 := by
    have hnR : (3 : Rat) ≤ n := by exact_mod_cast hn
    linarith
  have hn2 : (n : Rat) - 2 ≠ 0 := by
    have hnR : (3 : Rat) ≤ n := by exact_mod_cast hn
    linarith
  have hh : harmonic n - harmonic (n - 2) = (n : Rat)⁻¹ + ((n : Rat) - 1)⁻¹ := by
    have hrec1 := harmonic_succ (n - 1)
    have hrec2 := harmonic_succ (n - 2)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hrec1
    rw [show n - 2 + 1 = n - 1 by omega] at hrec2
    rw [hrec1, hrec2, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  unfold secondMomentWeight
  rw [hh, Nat.cast_sub (by omega : 2 ≤ n)]
  push_cast
  field_simp [hn0, hn1, hn2]
  ring

private theorem sum_range_eq_zero_one_two {R : Type*} [AddCommMonoid R]
    {n : Nat} (hn : 3 ≤ n) (f : Nat → R) (h : ∀ k, 3 ≤ k → f k = 0) :
    (∑ k ∈ Finset.range n, f k) = f 0 + f 1 + f 2 := by
  have hsub : ({0, 1, 2} : Finset Nat) ⊆ Finset.range n := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  calc
    (∑ k ∈ Finset.range n, f k) = ∑ k ∈ ({0, 1, 2} : Finset Nat), f k := by
      symm
      apply Finset.sum_subset hsub
      intro k hk hknot
      exact h k (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hknot; omega)
    _ = _ := by simp [add_assoc]

private theorem secondMomentClosedForm_two_levels
    {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (A : Finset V → Prop) [DecidablePred A]
    (m : Nat) (h0 : nonResolvingCount V A 0 = 1) (h1 : nonResolvingCount V A 1 = m)
    (hrest : ∀ k, 2 ≤ k → nonResolvingCount V A k = 0) :
    secondMomentClosedForm V A =
      1 + (m : Rat) * (3 * Fintype.card V - 1) / ((Fintype.card V : Rat) - 1) ^ 2 := by
  unfold secondMomentClosedForm
  rw [sum_range_eq_zero_one hn _ (by intro k hk; simp [hrest k hk])]
  rw [h0, h1, secondMomentWeight_zero (by omega), secondMomentWeight_one hn]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, div_one, one_mul]
  have hn0 : (Fintype.card V : Rat) ≠ 0 := by exact_mod_cast (by omega : Fintype.card V ≠ 0)
  field_simp [hn0]

private theorem secondMomentClosedForm_three_levels
    {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) (A : Finset V → Prop) [DecidablePred A]
    (m₁ m₂ : Nat) (h0 : nonResolvingCount V A 0 = 1)
    (h1 : nonResolvingCount V A 1 = m₁) (h2 : nonResolvingCount V A 2 = m₂)
    (hrest : ∀ k, 3 ≤ k → nonResolvingCount V A k = 0) :
    secondMomentClosedForm V A =
      1 + (m₁ : Rat) / (Fintype.card V : Rat) * secondMomentWeight (Fintype.card V) 1 +
        (m₂ : Rat) / (Nat.choose (Fintype.card V) 2 : Rat) *
          secondMomentWeight (Fintype.card V) 2 := by
  unfold secondMomentClosedForm
  rw [sum_range_eq_zero_one_two hn _ (by intro k hk; simp [hrest k hk])]
  rw [h0, h1, h2, secondMomentWeight_zero (by omega)]
  simp

/-- Corollary 3.6, on the rational profile side, for standard path resolution. -/
theorem path_variance_profile {n : Nat} (hn : 3 ≤ n) :
    secondMomentClosedForm (Fin n) (vertexSystem (pathGraph n)).Resolving -
        pdimClosedForm (Fin n) (vertexSystem (pathGraph n)).Resolving ^ 2 =
      3 * (n - 2 : Nat) / ((n : Rat) - 1) ^ 2 := by
  have hsecond := secondMomentClosedForm_two_levels (V := Fin n)
    (by simpa using (show 2 ≤ n by omega)) (vertexSystem (pathGraph n)).Resolving (n - 2)
    (by simp [path_nonResolvingCount (n := n) (by omega)])
    (by simp [path_nonResolvingCount (n := n) (by omega)])
    (by intro k hk; simp [path_nonResolvingCount (n := n) (by omega), show k ≠ 0 by omega,
      show k ≠ 1 by omega])
  rw [hsecond, path_pdimClosedForm (by omega)]
  simp only [Fintype.card_fin]
  rw [Nat.cast_sub (by omega : 2 ≤ n)]
  push_cast
  have hn1 : (n : Rat) - 1 ≠ 0 := by
    have hnR : (3 : Rat) ≤ n := by exact_mod_cast hn
    linarith
  field_simp [hn1]
  ring

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem secondMomentClosedForm_congr
    {A B : Finset V → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ S, A S ↔ B S) : secondMomentClosedForm V A = secondMomentClosedForm V B := by
  unfold secondMomentClosedForm nonResolvingCount nonResolvingSubsets
  simp_rw [h]

theorem path_edge_variance_profile {n : Nat} (hn : 3 ≤ n) :
    secondMomentClosedForm (Fin n) (edgeSystem (pathGraph n)).Resolving -
        pdimClosedForm (Fin n) (edgeSystem (pathGraph n)).Resolving ^ 2 =
      3 * (n - 2 : Nat) / ((n : Rat) - 1) ^ 2 := by
  rw [secondMomentClosedForm_congr (path_edgeResolving_iff_resolving hn),
    pdimClosedForm_congr (path_edgeResolving_iff_resolving hn)]
  exact path_variance_profile hn

private theorem secondMomentWeight_sum_variance {n m : Nat} (hm : m ≤ n) :
    (∑ k ∈ Finset.range m, secondMomentWeight n k) - secondMomentElapsed n m ^ 2 =
      ∑ k ∈ Finset.range m, (couponWeight n k ^ 2 - couponWeight n k) := by
  induction m with
  | zero => simp [secondMomentElapsed]
  | succ m ih =>
    have hmn : m < n := by omega
    rw [Finset.sum_range_succ, Finset.sum_range_succ, secondMomentElapsed_succ,
      secondMomentWeight_eq hmn]
    calc
      (∑ k ∈ Finset.range m, secondMomentWeight n k) +
            couponWeight n m * (2 * secondMomentElapsed n m + 2 * couponWeight n m - 1) -
            (secondMomentElapsed n m + couponWeight n m) ^ 2 =
          ((∑ k ∈ Finset.range m, secondMomentWeight n k) - secondMomentElapsed n m ^ 2) +
            (couponWeight n m ^ 2 - couponWeight n m) := by ring
      _ = _ := by rw [ih (by omega)]

private theorem couponWeight_square_sub {n k : Nat} (hk : k < n) :
    couponWeight n k ^ 2 - couponWeight n k =
      (n : Rat) * k / ((n - k : Nat) : Rat) ^ 2 := by
  have hd : ((n - k : Nat) : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.sub_pos_of_lt hk))
  unfold couponWeight
  rw [Nat.cast_sub (Nat.le_of_lt hk)] at hd ⊢
  field_simp [hd]
  ring

private theorem secondMomentClosedForm_completeGraph_vertex :
    secondMomentClosedForm V (vertexSystem (⊤ : SimpleGraph V)).Resolving =
      ∑ k ∈ Finset.range (Fintype.card V - 1), secondMomentWeight (Fintype.card V) k := by
  unfold secondMomentClosedForm
  simp_rw [nonResolvingCount_completeGraph_vertex]
  calc
    (∑ k ∈ Finset.range (Fintype.card V),
        ((if k < Fintype.card V - 1 then Nat.choose (Fintype.card V) k else 0 : Nat) : Rat) /
          (Nat.choose (Fintype.card V) k : Rat) * secondMomentWeight (Fintype.card V) k) =
        ∑ k ∈ Finset.range (Fintype.card V - 1),
          ((if k < Fintype.card V - 1 then Nat.choose (Fintype.card V) k else 0 : Nat) : Rat) /
            (Nat.choose (Fintype.card V) k : Rat) * secondMomentWeight (Fintype.card V) k := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _))
      intro k hk hknot
      simp only [Finset.mem_range] at hknot
      simp [hknot]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn := Finset.mem_range.mp hk
      rw [if_pos hkn]
      rw [div_self (ne_of_gt (choose_cast_pos (by omega : k < Fintype.card V))), one_mul]

/-- The complete-graph variance; the zero-index summand vanishes, so this is
the paper's sum from `1` to `n - 2`. -/
theorem completeGraph_vertex_variance_profile (hn : 3 ≤ Fintype.card V) :
    secondMomentClosedForm V (vertexSystem (⊤ : SimpleGraph V)).Resolving -
        pdimClosedForm V (vertexSystem (⊤ : SimpleGraph V)).Resolving ^ 2 =
      ∑ k ∈ Finset.range (Fintype.card V - 1),
        (Fintype.card V : Rat) * k / ((Fintype.card V - k : Nat) : Rat) ^ 2 := by
  rw [secondMomentClosedForm_completeGraph_vertex, pdimClosedForm_completeGraph_vertex (by omega)]
  have he : secondMomentElapsed (Fintype.card V) (Fintype.card V - 1) =
      (Fintype.card V : Rat) * (harmonic (Fintype.card V) - 1) := by
    rw [secondMomentElapsed_eq_harmonic (Nat.sub_le _ _),
      show Fintype.card V - (Fintype.card V - 1) = 1 by omega]
    norm_num [harmonic]
  rw [← he, secondMomentWeight_sum_variance (Nat.sub_le _ _)]
  apply Finset.sum_congr rfl
  intro k hk
  exact couponWeight_square_sub (by have := Finset.mem_range.mp hk; omega)

theorem completeGraph_edge_variance_profile (hn : 3 ≤ Fintype.card V) :
    secondMomentClosedForm V (edgeSystem (⊤ : SimpleGraph V)).Resolving -
        pdimClosedForm V (edgeSystem (⊤ : SimpleGraph V)).Resolving ^ 2 =
      ∑ k ∈ Finset.range (Fintype.card V - 1),
        (Fintype.card V : Rat) * k / ((Fintype.card V - k : Nat) : Rat) ^ 2 := by
  have hfamily (S : Finset V) :
      (edgeSystem (⊤ : SimpleGraph V)).Resolving S ↔ (vertexSystem (⊤ : SimpleGraph V)).Resolving S :=
    (edge_resolving_completeGraph_iff hn S).trans (vertex_resolving_completeGraph_iff S).symm
  rw [secondMomentClosedForm_congr hfamily, pdimClosedForm_congr hfamily]
  exact completeGraph_vertex_variance_profile hn

theorem odd_cycle_vertex_variance_profile {k : Nat} (hk : 1 ≤ k) :
    secondMomentClosedForm (Fin (2*k+1)) (Cycle.vertexSystem (2*k+1)).Resolving -
        pdimClosedForm (Fin (2*k+1)) (Cycle.vertexSystem (2*k+1)).Resolving ^ 2 =
      ((2*k+1 : Nat) : Rat) / (4 * (k : Rat) ^ 2) := by
  have hsecond := secondMomentClosedForm_two_levels (V := Fin (2*k+1))
    (by simp; omega) (Cycle.vertexSystem (2*k+1)).Resolving (2*k+1)
    (by simp [Cycle.odd_vertex_nonResolvingCount hk])
    (by simp [Cycle.odd_vertex_nonResolvingCount hk])
    (by intro j hj; simp [Cycle.odd_vertex_nonResolvingCount hk, show j ≠ 0 by omega,
      show j ≠ 1 by omega])
  rw [hsecond, Cycle.odd_vertex_pdimClosedForm hk]
  simp only [Fintype.card_fin]
  push_cast
  have hk0 : (k : Rat) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  field_simp [hk0]
  ring

theorem even_cycle_vertex_variance_profile {k : Nat} (hk : 2 ≤ k) :
    secondMomentClosedForm (Fin (2*k)) (Cycle.vertexSystem (2*k)).Resolving -
        pdimClosedForm (Fin (2*k)) (Cycle.vertexSystem (2*k)).Resolving ^ 2 =
      (k : Rat) / ((k : Rat) - 1) ^ 2 := by
  have hsecond := secondMomentClosedForm_three_levels (V := Fin (2*k))
    (by simp; omega) (Cycle.vertexSystem (2*k)).Resolving (2*k) k
    (by simp [Cycle.even_vertex_nonResolvingCount hk])
    (by simp [Cycle.even_vertex_nonResolvingCount hk])
    (by simp [Cycle.even_vertex_nonResolvingCount hk])
    (by intro j hj; simp [Cycle.even_vertex_nonResolvingCount hk, show j ≠ 0 by omega,
      show j ≠ 1 by omega, show j ≠ 2 by omega])
  rw [hsecond, Cycle.even_vertex_pdimClosedForm hk]
  simp only [Fintype.card_fin]
  rw [secondMomentWeight_one (by omega), secondMomentWeight_two (by omega), Nat.cast_choose_two]
  push_cast
  have hkR : (2 : Rat) ≤ k := by exact_mod_cast hk
  have hk0 : (k : Rat) ≠ 0 := by linarith
  have hk1 : (k : Rat) - 1 ≠ 0 := by linarith
  have hn1 : 2 * (k : Rat) - 1 ≠ 0 := by linarith
  have hn2 : 2 * (k : Rat) - 2 ≠ 0 := by linarith
  field_simp [hk0, hk1, hn1, hn2]
  ring

theorem odd_cycle_edge_variance_profile {k : Nat} (hk : 1 ≤ k) :
    secondMomentClosedForm (Fin (2*k+1)) (Cycle.edgeSystem (2*k+1) (Cycle.odd_len_pos k)).Resolving -
        pdimClosedForm (Fin (2*k+1)) (Cycle.edgeSystem (2*k+1) (Cycle.odd_len_pos k)).Resolving ^ 2 =
      ((2*k+1 : Nat) : Rat) / (4 * (k : Rat) ^ 2) := by
  rw [secondMomentClosedForm_congr (Cycle.edgeResolving_iff_vertexResolving (by omega)),
    pdimClosedForm_congr (Cycle.edgeResolving_iff_vertexResolving (by omega))]
  exact odd_cycle_vertex_variance_profile hk

theorem even_cycle_edge_variance_profile {k : Nat} (hk : 2 ≤ k) :
    secondMomentClosedForm (Fin (2*k)) (Cycle.edgeSystem (2*k) (Cycle.even_len_pos hk)).Resolving -
        pdimClosedForm (Fin (2*k)) (Cycle.edgeSystem (2*k) (Cycle.even_len_pos hk)).Resolving ^ 2 =
      (k : Rat) / ((k : Rat) - 1) ^ 2 := by
  rw [secondMomentClosedForm_congr (Cycle.edgeResolving_iff_vertexResolving (by omega)),
    pdimClosedForm_congr (Cycle.edgeResolving_iff_vertexResolving (by omega))]
  exact even_cycle_vertex_variance_profile hk

variable [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The actual standard variance for complete graphs. -/
theorem variance_completeGraph_vertex (hn : 3 ≤ Fintype.card V) :
    ProbabilityTheory.variance
        (fun ω => (unboundedHittingTime (vertexSystem (⊤ : SimpleGraph V)).Resolving ∅ ω).toReal)
        (iidDrawMeasure V) =
      ((∑ k ∈ Finset.range (Fintype.card V - 1),
        (Fintype.card V : Rat) * k / ((Fintype.card V - k : Nat) : Rat) ^ 2) : Rat) := by
  rw [variance_hittingTime_eq_profile _ (ResolverSystem.resolving_upwardClosed _)
    (full_vertex_resolving _ connected_top)]
  have h := congrArg (fun q : Rat => (q : Real)) (completeGraph_vertex_variance_profile hn)
  simpa using h

/-- The actual edge variance for complete graphs. -/
theorem variance_completeGraph_edge (hn : 3 ≤ Fintype.card V) :
    ProbabilityTheory.variance
        (fun ω => (unboundedHittingTime (edgeSystem (⊤ : SimpleGraph V)).Resolving ∅ ω).toReal)
        (iidDrawMeasure V) =
      ((∑ k ∈ Finset.range (Fintype.card V - 1),
        (Fintype.card V : Rat) * k / ((Fintype.card V - k : Nat) : Rat) ^ 2) : Rat) := by
  rw [variance_hittingTime_eq_profile _ (ResolverSystem.resolving_upwardClosed _)
    (full_edge_resolving _ connected_top)]
  have h := congrArg (fun q : Rat => (q : Real)) (completeGraph_edge_variance_profile hn)
  simpa using h

/-- The actual standard stopping-time variance for a path. -/
theorem variance_path_vertex {n : Nat} (hn : 3 ≤ n)
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)] :
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    ProbabilityTheory.variance
        (fun ω => (unboundedHittingTime (vertexSystem (pathGraph n)).Resolving ∅ ω).toReal)
        (iidDrawMeasure (Fin n)) =
      (3 * (n - 2 : Nat) / ((n : Rat) - 1) ^ 2 : Rat) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hc : (pathGraph n).Connected := ⟨pathGraph_preconnected n⟩
  rw [variance_hittingTime_eq_profile _ (ResolverSystem.resolving_upwardClosed _)
    (full_vertex_resolving _ hc)]
  have h := congrArg (fun q : Rat => (q : Real)) (path_variance_profile hn)
  simpa using h

/-- The actual edge stopping-time variance for a path. -/
theorem variance_path_edge {n : Nat} (hn : 3 ≤ n)
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)] :
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    ProbabilityTheory.variance
        (fun ω => (unboundedHittingTime (edgeSystem (pathGraph n)).Resolving ∅ ω).toReal)
        (iidDrawMeasure (Fin n)) =
      (3 * (n - 2 : Nat) / ((n : Rat) - 1) ^ 2 : Rat) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hc : (pathGraph n).Connected := ⟨pathGraph_preconnected n⟩
  rw [variance_hittingTime_eq_profile _ (ResolverSystem.resolving_upwardClosed _)
    (full_edge_resolving _ hc)]
  have h := congrArg (fun q : Rat => (q : Real)) (path_edge_variance_profile hn)
  simpa using h

/-- Odd-cycle standard variance for the actual graph distance. -/
theorem variance_odd_cycleGraph_vertex {k : Nat} (hk : 1 ≤ k)
    [MeasurableSpace (Fin (2*k+1))] [MeasurableSingletonClass (Fin (2*k+1))] :
    letI : Nonempty (Fin (2*k+1)) := ⟨⟨0, by omega⟩⟩
    ProbabilityTheory.variance
        (fun ω => (unboundedHittingTime (vertexSystem (cycleGraph (2*k+1))).Resolving ∅ ω).toReal)
        (iidDrawMeasure (Fin (2*k+1))) =
      (((2*k+1 : Nat) : Rat) / (4 * (k : Rat) ^ 2) : Rat) := by
  haveI : Nonempty (Fin (2*k+1)) := ⟨⟨0, by omega⟩⟩
  rw [variance_hittingTime_eq_profile _ (ResolverSystem.resolving_upwardClosed _)
    (full_vertex_resolving _ ⟨cycleGraph_preconnected⟩)]
  rw [secondMomentClosedForm_congr (Cycle.vertex_resolving_cycleGraph_iff (by omega)),
    pdimClosedForm_congr (Cycle.vertex_resolving_cycleGraph_iff (by omega))]
  have h := congrArg (fun q : Rat => (q : Real)) (odd_cycle_vertex_variance_profile hk)
  simpa using h

/-- Even-cycle standard variance for the actual graph distance. -/
theorem variance_even_cycleGraph_vertex {k : Nat} (hk : 2 ≤ k)
    [MeasurableSpace (Fin (2*k))] [MeasurableSingletonClass (Fin (2*k))] :
    letI : Nonempty (Fin (2*k)) := ⟨⟨0, by omega⟩⟩
    ProbabilityTheory.variance
        (fun ω => (unboundedHittingTime (vertexSystem (cycleGraph (2*k))).Resolving ∅ ω).toReal)
        (iidDrawMeasure (Fin (2*k))) =
      ((k : Rat) / ((k : Rat) - 1) ^ 2 : Rat) := by
  haveI : Nonempty (Fin (2*k)) := ⟨⟨0, by omega⟩⟩
  rw [variance_hittingTime_eq_profile _ (ResolverSystem.resolving_upwardClosed _)
    (full_vertex_resolving _ ⟨cycleGraph_preconnected⟩)]
  rw [secondMomentClosedForm_congr (Cycle.vertex_resolving_cycleGraph_iff (by omega)),
    pdimClosedForm_congr (Cycle.vertex_resolving_cycleGraph_iff (by omega))]
  have h := congrArg (fun q : Rat => (q : Real)) (even_cycle_vertex_variance_profile hk)
  simpa using h

/-- Odd-cycle edge variance for the actual graph distance. -/
theorem variance_odd_cycleGraph_edge {k : Nat} (hk : 1 ≤ k)
    [MeasurableSpace (Fin (2*k+1))] [MeasurableSingletonClass (Fin (2*k+1))] :
    letI : Nonempty (Fin (2*k+1)) := ⟨⟨0, by omega⟩⟩
    ProbabilityTheory.variance
        (fun ω => (unboundedHittingTime (edgeSystem (cycleGraph (2*k+1))).Resolving ∅ ω).toReal)
        (iidDrawMeasure (Fin (2*k+1))) =
      (((2*k+1 : Nat) : Rat) / (4 * (k : Rat) ^ 2) : Rat) := by
  haveI : Nonempty (Fin (2*k+1)) := ⟨⟨0, by omega⟩⟩
  rw [variance_hittingTime_eq_profile _ (ResolverSystem.resolving_upwardClosed _)
    (full_edge_resolving _ ⟨cycleGraph_preconnected⟩)]
  rw [secondMomentClosedForm_congr (Cycle.edge_resolving_cycleGraph_iff (by omega)),
    pdimClosedForm_congr (Cycle.edge_resolving_cycleGraph_iff (by omega))]
  have h := congrArg (fun q : Rat => (q : Real)) (odd_cycle_edge_variance_profile hk)
  simpa using h

/-- Even-cycle edge variance for the actual graph distance. -/
theorem variance_even_cycleGraph_edge {k : Nat} (hk : 2 ≤ k)
    [MeasurableSpace (Fin (2*k))] [MeasurableSingletonClass (Fin (2*k))] :
    letI : Nonempty (Fin (2*k)) := ⟨⟨0, by omega⟩⟩
    ProbabilityTheory.variance
        (fun ω => (unboundedHittingTime (edgeSystem (cycleGraph (2*k))).Resolving ∅ ω).toReal)
        (iidDrawMeasure (Fin (2*k))) =
      ((k : Rat) / ((k : Rat) - 1) ^ 2 : Rat) := by
  haveI : Nonempty (Fin (2*k)) := ⟨⟨0, by omega⟩⟩
  rw [variance_hittingTime_eq_profile _ (ResolverSystem.resolving_upwardClosed _)
    (full_edge_resolving _ ⟨cycleGraph_preconnected⟩)]
  rw [secondMomentClosedForm_congr (Cycle.edge_resolving_cycleGraph_iff (by omega)),
    pdimClosedForm_congr (Cycle.edge_resolving_cycleGraph_iff (by omega))]
  have h := congrArg (fun q : Rat => (q : Real)) (even_cycle_edge_variance_profile hk)
  simpa using h

end ProbMetricDimProof.Graph
