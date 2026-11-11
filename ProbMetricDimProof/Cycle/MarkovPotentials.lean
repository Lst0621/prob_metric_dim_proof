import ProbMetricDimProof.Cycle.MarkovAlgebra
import ProbMetricDimProof.Cycle.SpanTransitionCounts
import ProbMetricDimProof.PDim.Lumping

/-!
# Hitting-time potentials for the mixed-cycle Markov chains

The transition fibers yield weighted first-step sums. The paper's solutions
therefore satisfy the full uniform-draw equations, independently of the
non-resolving-profile expectation formula.
-/

namespace ProbMetricDimProof.Cycle

open scoped BigOperators

/-- Group a finite sum by a bounded natural-number state. -/
theorem sum_eq_bounded_state_counts {V : Type*} [Fintype V]
    (q : V → Nat) (b : Nat) (hbound : ∀ v, q v < b) (f : Nat → Rat) :
    (∑ v : V, f (q v)) =
      ∑ s ∈ Finset.range b,
        (((Finset.univ : Finset V).filter (fun v => q v = s)).card : Rat) * f s := by
  classical
  have hf (v : V) :
      f (q v) = ∑ s ∈ Finset.range b, if q v = s then f s else 0 := by
    simp [hbound v]
  calc
    (∑ v : V, f (q v)) =
        ∑ v : V, ∑ s ∈ Finset.range b, if q v = s then f s else 0 := by
      exact Finset.sum_congr rfl (fun v _ => hf v)
    _ = ∑ s ∈ Finset.range b, ∑ v : V, if q v = s then f s else 0 := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_filter]
      simp

private theorem sum_self_and_future {r c : Nat} (_hr : 1 ≤ r) (hrc : r ≤ c)
    (f : Nat → Rat) (f0 : f 0 = 0) (z : Nat) :
    (∑ s ∈ Finset.range (c + 1),
      ((if s = r then r else if r < s ∧ s ≤ c then 2 else if s = 0 then z else 0 : Nat) : Rat) * f s) =
      (r : Rat) * f r + 2 * ∑ s ∈ Finset.Icc (r + 1) c, f s := by
  have hterm (s : Nat) :
      ((if s = r then r else if r < s ∧ s ≤ c then 2 else if s = 0 then z else 0 : Nat) : Rat) * f s =
        (if s = r then (r : Rat) * f r else 0) +
          (if r < s ∧ s ≤ c then 2 * f s else 0) := by
    by_cases hsr : s = r
    · subst s
      simp
    · by_cases hf : r < s ∧ s ≤ c
      · simp [hsr, hf]
      · by_cases hs0 : s = 0
        · subst s
          simp [f0, hsr]
        · simp [hsr, hf, hs0]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hfilter : (Finset.range (c + 1)).filter (fun s => r < s ∧ s ≤ c) =
      Finset.Icc (r + 1) c := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [Finset.sum_ite_eq', if_pos (by simp; omega)]
  congr 1
  rw [← Finset.sum_filter, hfilter, Finset.mul_sum]

/-- Ordinary arc draws consist of the old arc and two offsets for each
larger transient span; absorbing draws have zero potential. -/
theorem sum_arcNextSpan {n c r : Nat}
    (hr : 1 ≤ r) (hrc : r ≤ c) (hc : c < n) (hhalf : 2 * c ≤ n + r)
    (f : Nat → Rat) (f0 : f 0 = 0) :
    (∑ t : Fin n, f (arcNextSpan n c r t.val)) =
      (r : Rat) * f r + 2 * ∑ s ∈ Finset.Icc (r + 1) c, f s := by
  rw [sum_eq_bounded_state_counts (fun t : Fin n => arcNextSpan n c r t.val) (c + 1)
    (fun t => by have h := arcNextSpan_range t.isLt hr hrc; omega) f]
  simp_rw [arcNextSpan_fiber_card hr hrc hc hhalf]
  exact sum_self_and_future hr hrc f f0 _

/-- The singleton's exceptional draw creates the antipodal-pair class. -/
theorem sum_evenNextSpan_singleton {k : Nat} (hk : 2 ≤ k)
    (f : Nat → Rat) (_f0 : f 0 = 0) :
    (∑ t : Fin (2 * k), f (evenNextSpan k 1 t)) =
      f 1 + 2 * ∑ s ∈ Finset.Icc 2 k, f s + f (k + 1) := by
  have hb (t : Fin (2 * k)) : evenNextSpan k 1 t < k + 2 := by
    have ht := t.isLt
    unfold evenNextSpan
    split_ifs <;> omega
  rw [sum_eq_bounded_state_counts (evenNextSpan k 1) (k + 2) hb f]
  simp_rw [evenNextSpan_singleton_fiber_card hk]
  have hterm (s : Nat) :
      ((if s = 1 then 1 else if 2 ≤ s ∧ s ≤ k then 2 else if s = k + 1 then 1 else 0 : Nat) : Rat) * f s =
        (if s = 1 then f 1 else 0) +
        (if 2 ≤ s ∧ s ≤ k then 2 * f s else 0) +
        (if s = k + 1 then f (k + 1) else 0) := by
    split_ifs <;> simp_all
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hfilter : (Finset.range (k + 2)).filter (fun s => 2 ≤ s ∧ s ≤ k) =
      Finset.Icc 2 k := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  simp only [Finset.sum_ite_eq', Finset.mem_range, show 1 < k + 2 by omega,
    show k + 1 < k + 2 by omega, ite_true]
  congr 2
  rw [← Finset.sum_filter, hfilter, Finset.mul_sum]

/-- Zero is absorbing, `1,...,k+1` are spans, and `2k+2` is the empty set. -/
def oddMarkovPotential (k r : Nat) : Rat :=
  if r = 0 then 0 else if r = 2 * k + 2 then
    1 + oddSpanExpectation k 1 else oddSpanExpectation k r

@[simp] theorem oddMarkovPotential_zero (k : Nat) : oddMarkovPotential k 0 = 0 := by
  simp [oddMarkovPotential]

theorem oddMarkovPotential_span {k r : Nat} (_hk : 1 ≤ k) (hr : 1 ≤ r)
    (hrk : r ≤ k + 1) : oddMarkovPotential k r = oddSpanExpectation k r := by
  simp [oddMarkovPotential, show r ≠ 0 by omega, show r ≠ 2 * k + 2 by omega]

@[simp] theorem oddMarkovPotential_empty (k : Nat) :
    oddMarkovPotential k (2 * k + 2) = 1 + oddSpanExpectation k 1 := by
  simp [oddMarkovPotential]

/-- The even chain separates the singleton and antipodal-pair states. -/
def evenMarkovPotential (k r : Nat) : Rat :=
  if r = 0 then 0 else if r = 1 then evenSingletonExpectation k else
    if r = k + 1 then evenOppositeExpectation k else
      if r = 2 * k + 1 then 1 + evenSingletonExpectation k else evenSpanExpectation k r

@[simp] theorem evenMarkovPotential_zero (k : Nat) : evenMarkovPotential k 0 = 0 := by
  simp [evenMarkovPotential]

@[simp] theorem evenMarkovPotential_singleton (k : Nat) :
    evenMarkovPotential k 1 = evenSingletonExpectation k := by
  simp [evenMarkovPotential]

theorem evenMarkovPotential_span {k r : Nat} (_hk : 2 ≤ k) (hr : 2 ≤ r)
    (hrk : r ≤ k) : evenMarkovPotential k r = evenSpanExpectation k r := by
  simp [evenMarkovPotential, show r ≠ 0 by omega, show r ≠ 1 by omega,
    show r ≠ k + 1 by omega, show r ≠ 2 * k + 1 by omega]

theorem evenMarkovPotential_opposite {k : Nat} (hk : 2 ≤ k) :
    evenMarkovPotential k (k + 1) = evenOppositeExpectation k := by
  simp [evenMarkovPotential, show k ≠ 0 by omega]

theorem evenMarkovPotential_empty {k : Nat} (hk : 2 ≤ k) :
    evenMarkovPotential k (2 * k + 1) = 1 + evenSingletonExpectation k := by
  simp [evenMarkovPotential, show k ≠ 0 by omega, show 2 * k ≠ k by omega]

/-- The odd-cycle span potential satisfies the actual uniform-draw equation. -/
theorem oddMarkovPotential_uniform_step {k r : Nat}
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hrk : r ≤ k + 1) :
    oddMarkovPotential k r = 1 +
      (∑ t : Fin (2 * k + 1), oddMarkovPotential k (oddNextSpan k r t)) /
        (2 * (k : Rat) + 1) := by
  have hsum := sum_arcNextSpan hr hrk (by omega : k + 1 < 2 * k + 1)
    (by omega : 2 * (k + 1) ≤ 2 * k + 1 + r)
    (oddMarkovPotential k) (oddMarkovPotential_zero k)
  change (∑ t : Fin (2 * k + 1), oddMarkovPotential k (oddNextSpan k r t)) = _ at hsum
  rw [hsum, oddMarkovPotential_span hk hr hrk]
  have htail : (∑ s ∈ Finset.Icc (r + 1) (k + 1), oddMarkovPotential k s) =
      ∑ s ∈ Finset.Icc (r + 1) (k + 1), oddSpanExpectation k s := by
    apply Finset.sum_congr rfl
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    exact oddMarkovPotential_span hk (by omega) hs'.2
  rw [htail]
  have heq := oddSpanExpectation_recurrence hk hr hrk
  have hn : 2 * (k : Rat) + 1 ≠ 0 := by positivity
  field_simp [hn]
  nlinarith [heq]

/-- Every ordinary even-cycle span satisfies its uniform-draw equation. -/
theorem evenMarkovPotential_uniform_step_regular {k r : Nat}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hrk : r ≤ k) :
    evenMarkovPotential k r = 1 +
      (∑ t : Fin (2 * k), evenMarkovPotential k (evenNextSpan k r t)) /
        (2 * (k : Rat)) := by
  simp_rw [evenNextSpan_regular hr]
  rw [sum_arcNextSpan (by omega : 1 ≤ r) hrk (by omega : k < 2 * k)
    (by omega : 2 * k ≤ 2 * k + r) (evenMarkovPotential k) (evenMarkovPotential_zero k),
    evenMarkovPotential_span hk hr hrk]
  have htail : (∑ s ∈ Finset.Icc (r + 1) k, evenMarkovPotential k s) =
      ∑ s ∈ Finset.Icc (r + 1) k, evenSpanExpectation k s := by
    apply Finset.sum_congr rfl
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    exact evenMarkovPotential_span hk (by omega) hs'.2
  rw [htail]
  have heq := evenSpanExpectation_recurrence hk hr hrk
  have hn : 2 * (k : Rat) ≠ 0 := by
    have h : (0 : Rat) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  field_simp [hn]
  nlinarith [heq]

/-- The singleton equation includes the exceptional antipodal-pair draw. -/
theorem evenMarkovPotential_uniform_step_singleton {k : Nat} (hk : 2 ≤ k) :
    evenMarkovPotential k 1 = 1 +
      (∑ t : Fin (2 * k), evenMarkovPotential k (evenNextSpan k 1 t)) /
        (2 * (k : Rat)) := by
  rw [sum_evenNextSpan_singleton hk (evenMarkovPotential k) (evenMarkovPotential_zero k),
    evenMarkovPotential_singleton, evenMarkovPotential_opposite hk]
  have htail : (∑ s ∈ Finset.Icc 2 k, evenMarkovPotential k s) =
      ∑ s ∈ Finset.Icc 2 k, evenSpanExpectation k s := by
    apply Finset.sum_congr rfl
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    exact evenMarkovPotential_span hk hs'.1 hs'.2
  rw [htail]
  have heq := evenSingletonExpectation_recurrence hk
  have hn : 2 * (k : Rat) ≠ 0 := by
    have h : (0 : Rat) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  field_simp [hn]
  nlinarith [heq]

theorem evenMarkovPotential_uniform_step {k r : Nat}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hrk : r ≤ k) :
    evenMarkovPotential k r = 1 +
      (∑ t : Fin (2 * k), evenMarkovPotential k (evenNextSpan k r t)) /
        (2 * (k : Rat)) := by
  by_cases hr1 : r = 1
  · subst r
    exact evenMarkovPotential_uniform_step_singleton hk
  · exact evenMarkovPotential_uniform_step_regular hk (by omega) hrk

theorem evenMarkovPotential_opposite_step {k : Nat} (hk : 2 ≤ k) :
    evenMarkovPotential k (k + 1) =
      1 + (2 * evenMarkovPotential k (k + 1)) / (2 * (k : Rat)) := by
  rw [evenMarkovPotential_opposite hk]
  have heq := evenOppositeExpectation_recurrence hk
  have hn : 2 * (k : Rat) ≠ 0 := by
    have h : (0 : Rat) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  field_simp [hn]
  nlinarith [heq]

end ProbMetricDimProof.Cycle
