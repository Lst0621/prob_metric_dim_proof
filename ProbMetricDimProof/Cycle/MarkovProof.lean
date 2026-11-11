import ProbMetricDimProof.Cycle.SpanTransitions
import ProbMetricDimProof.Cycle.OppositeTransitions
import ProbMetricDimProof.Cycle.MarkovPotentials

/-!
# The mixed-cycle expectation by the span-state Markov proof

The candidate expected remaining time depends only on the span class.
The geometric insertion rules and exact transition fibers establish its
uniform-draw first-step equations. Uniqueness of the subset-chain recurrence
then identifies it with the actual expected hitting time. No cycle profile
count or previously established cycle expectation formula is used.

The earlier profile-counting proofs remain in `Cycle.MixedPDim`.
-/

namespace ProbMetricDimProof.Cycle

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- Expected remaining time prescribed by the odd-cycle span-chain solution. -/
noncomputable def oddMarkovValue (k : Nat) (S : Finset (Fin (2 * k + 1))) : Rat :=
  oddMarkovPotential k (spanState (odd_len_pos k) S)

/-- Expected remaining time prescribed by the even-cycle span-chain solution. -/
noncomputable def evenMarkovValue (k : Nat) (hk : 2 ≤ k)
    (S : Finset (Fin (2 * k))) : Rat :=
  evenMarkovPotential k (spanState (even_len_pos hk) S)

private theorem markov_mixed_univ {n : Nat} (hn : 3 ≤ n) :
    (mixedSystem n (by omega)).Resolving (Finset.univ : Finset (Fin n)) :=
  (spanState_eq_zero_iff _ _).mp (spanState_univ hn)

theorem oddMarkovValue_of_resolving {k : Nat}
    (S : Finset (Fin (2 * k + 1)))
    (hS : (mixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S) :
    oddMarkovValue k S = 0 := by
  unfold oddMarkovValue
  rw [(spanState_eq_zero_iff _ _).mpr hS, oddMarkovPotential_zero]

theorem evenMarkovValue_of_resolving {k : Nat} (hk : 2 ≤ k)
    (S : Finset (Fin (2 * k)))
    (hS : (mixedSystem (2 * k) (even_len_pos hk)).Resolving S) :
    evenMarkovValue k hk S = 0 := by
  unfold evenMarkovValue
  rw [(spanState_eq_zero_iff _ _).mpr hS, evenMarkovPotential_zero]

/-- Lifting the odd span-state equations to every actual landmark subset. -/
theorem oddMarkovValue_uniform_step {k : Nat} (hk : 1 ≤ k)
    (S : Finset (Fin (2 * k + 1)))
    (hnot : ¬ (mixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S) :
    oddMarkovValue k S = 1 +
      (∑ v : Fin (2 * k + 1), oddMarkovValue k (insert v S)) /
        (Fintype.card (Fin (2 * k + 1)) : Rat) := by
  by_cases hS : S = ∅
  · subst S
    have hsingle (v : Fin (2 * k + 1)) :
        oddMarkovValue k {v} = oddSpanExpectation k 1 := by
      unfold oddMarkovValue
      rw [spanState_singleton (by omega), oddMarkovPotential_span hk (by omega) (by omega)]
      simp only [Nat.cast_one]
    simp only [Finset.insert_empty, hsingle, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold oddMarkovValue
    rw [spanState_empty]
    have hemp : 2 * k + 1 + 1 = 2 * k + 2 := by omega
    rw [hemp, oddMarkovPotential_empty]
    have hn : ((2 * k + 1 : Nat) : Rat) ≠ 0 := by positivity
    field_simp
  · have hne := Finset.nonempty_iff_ne_empty.mpr hS
    let r := span (odd_len_pos k) S
    have hr : 1 ≤ r := (span_pos_iff _ _).mpr hne
    have hstate : spanState (odd_len_pos k) S = r :=
      spanState_of_nonempty_nonResolving _ hne hnot
    have hrk : r ≤ k + 1 := by
      rw [← hstate]
      exact odd_spanState_le_of_nonempty hk hne
    obtain ⟨a, hsub, ha, hb⟩ := exists_span_endpoints (odd_len_pos k) hne
    have hsum : (∑ v : Fin (2 * k + 1), oddMarkovValue k (insert v S)) =
        ∑ t : Fin (2 * k + 1), oddMarkovPotential k (oddNextSpan k r t) := by
      calc
        (∑ v : Fin (2 * k + 1), oddMarkovValue k (insert v S)) =
            ∑ t : Fin (2 * k + 1),
              oddMarkovValue k (insert (offsetEquiv (odd_len_pos k) a t) S) :=
          ((offsetEquiv (odd_len_pos k) a).sum_comp _).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro t _
          unfold oddMarkovValue
          exact congrArg (oddMarkovPotential k)
            (odd_spanState_insert_arc hk hr hrk hsub ha hb t)
    rw [hsum]
    unfold oddMarkovValue
    rw [hstate]
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      oddMarkovPotential_uniform_step hk hr hrk

/-- Lifting the even span equations, including singleton and antipodal states,
to every actual landmark subset. -/
theorem evenMarkovValue_uniform_step {k : Nat} (hk : 2 ≤ k)
    (S : Finset (Fin (2 * k)))
    (hnot : ¬ (mixedSystem (2 * k) (even_len_pos hk)).Resolving S) :
    evenMarkovValue k hk S = 1 +
      (∑ v : Fin (2 * k), evenMarkovValue k hk (insert v S)) /
        (Fintype.card (Fin (2 * k)) : Rat) := by
  by_cases hS : S = ∅
  · subst S
    have hsingle (v : Fin (2 * k)) :
        evenMarkovValue k hk {v} = evenSingletonExpectation k := by
      unfold evenMarkovValue
      rw [spanState_singleton (by omega), evenMarkovPotential_singleton]
    simp only [Finset.insert_empty, hsingle, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold evenMarkovValue
    rw [spanState_empty, evenMarkovPotential_empty hk]
    have hn : ((2 * k : Nat) : Rat) ≠ 0 := by
      exact_mod_cast (by omega : 2 * k ≠ 0)
    field_simp
  · have hne := Finset.nonempty_iff_ne_empty.mpr hS
    let r := span (even_len_pos hk) S
    have hr : 1 ≤ r := (span_pos_iff _ _).mpr hne
    have hstate : spanState (even_len_pos hk) S = r :=
      spanState_of_nonempty_nonResolving _ hne hnot
    have hrk1 : r ≤ k + 1 := even_nonResolving_span_le hk hnot
    by_cases hrk : r ≤ k
    · obtain ⟨a, hsub, ha, hb⟩ := exists_span_endpoints (even_len_pos hk) hne
      have hsum : (∑ v : Fin (2 * k), evenMarkovValue k hk (insert v S)) =
          ∑ t : Fin (2 * k), evenMarkovPotential k (evenNextSpan k r t) := by
        calc
          (∑ v : Fin (2 * k), evenMarkovValue k hk (insert v S)) =
              ∑ t : Fin (2 * k),
                evenMarkovValue k hk (insert (offsetEquiv (even_len_pos hk) a t) S) :=
            ((offsetEquiv (even_len_pos hk) a).sum_comp _).symm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro t _
            unfold evenMarkovValue
            exact congrArg (evenMarkovPotential k)
              (even_spanState_insert_arc hk hr hrk hsub ha hb t)
      rw [hsum]
      unfold evenMarkovValue
      rw [hstate]
      simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] using
        evenMarkovPotential_uniform_step hk hr hrk
    · have hopp : spanState (even_len_pos hk) S = k + 1 := by omega
      have hcard : S.card = 2 := by
        obtain ⟨a, hS'⟩ := (even_spanState_eq_opposite_iff hk S).mp hopp
        rw [hS']
        exact Finset.card_pair (even_opposite_ne hk a)
      have hterm (v : Fin (2 * k)) : evenMarkovValue k hk (insert v S) =
          if v ∈ S then evenMarkovPotential k (k + 1) else 0 := by
        unfold evenMarkovValue
        rw [even_opposite_insert_spanState hk hopp]
        split_ifs <;> simp
      have hsum : (∑ v : Fin (2 * k), evenMarkovValue k hk (insert v S)) =
          2 * evenMarkovPotential k (k + 1) := by
        simp_rw [hterm]
        rw [← Finset.sum_filter]
        have hfilter : (Finset.univ : Finset (Fin (2 * k))).filter (fun v => v ∈ S) = S := by
          ext v
          simp
        rw [hfilter]
        simp [hcard]
      rw [hsum]
      unfold evenMarkovValue
      rw [hopp]
      simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] using
        evenMarkovPotential_opposite_step hk

/-- The odd-cycle Markov solution is the unique full subset-chain expectation. -/
theorem odd_recurrenceValue_eq_markovPotential {k : Nat} (hk : 1 ≤ k)
    (S : Finset (Fin (2 * k + 1))) :
    recurrenceValue (mixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S =
      oddMarkovValue k S := by
  apply recurrenceValue_eq_of_uniform_step _ (markov_mixed_univ (by omega))
    (oddMarkovValue k) oddMarkovValue_of_resolving
    (oddMarkovValue_uniform_step hk)

/-- The even-cycle Markov solution is the unique full subset-chain expectation. -/
theorem even_recurrenceValue_eq_markovPotential {k : Nat} (hk : 2 ≤ k)
    (S : Finset (Fin (2 * k))) :
    recurrenceValue (mixedSystem (2 * k) (even_len_pos hk)).Resolving S =
      evenMarkovValue k hk S := by
  apply recurrenceValue_eq_of_uniform_step _ (markov_mixed_univ (by omega))
    (evenMarkovValue k hk) (evenMarkovValue_of_resolving hk)
    (evenMarkovValue_uniform_step hk)

/-- Theorem 4.7 for odd cycles, by Markov lumping and recurrence uniqueness. -/
theorem mixedPDim_odd_cycle_markov {k : Nat} (hk : 1 ≤ k) :
    mixedPDim (2 * k + 1) (odd_len_pos k) =
      5 + (1 : Rat) / ((k : Rat) * ((k + 1 : Nat) : Rat)) := by
  unfold mixedPDim
  change pdimClosedForm (Fin (2 * k + 1))
    (mixedSystem (2 * k + 1) (odd_len_pos k)).Resolving = _
  rw [← recurrenceValue_empty_eq_pdimClosedForm _
    (ResolverSystem.resolving_upwardClosed _) (markov_mixed_univ (by omega)),
    odd_recurrenceValue_eq_markovPotential hk]
  unfold oddMarkovValue
  rw [spanState_empty, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
    oddMarkovPotential_empty]
  exact oddSpanExpectation_start_closed_nat hk

/-- Theorem 4.7 for even cycles, by Markov lumping and recurrence uniqueness. -/
theorem mixedPDim_even_cycle_markov {k : Nat} (hk : 2 ≤ k) :
    mixedPDim (2 * k) (even_len_pos hk) =
      5 + (1 : Rat) / ((k - 1 : Nat) : Rat) -
        (1 : Rat) / ((2 * k - 1 : Nat) : Rat) - (4 : Rat) / ((k + 1 : Nat) : Rat) := by
  unfold mixedPDim
  change pdimClosedForm (Fin (2 * k))
    (mixedSystem (2 * k) (even_len_pos hk)).Resolving = _
  rw [← recurrenceValue_empty_eq_pdimClosedForm _
    (ResolverSystem.resolving_upwardClosed _) (markov_mixed_univ (by omega)),
    even_recurrenceValue_eq_markovPotential hk]
  unfold evenMarkovValue
  rw [spanState_empty, evenMarkovPotential_empty hk]
  exact evenSingletonExpectation_closed_nat hk

open MeasureTheory

/-- The Markov solution gives the actual expected remaining time from every
odd-cycle landmark set on the infinite i.i.d. sampling space. -/
theorem integral_odd_cycle_eq_markovValue {k : Nat}
    [Nonempty (Fin (2 * k + 1))] [MeasurableSpace (Fin (2 * k + 1))]
    [MeasurableSingletonClass (Fin (2 * k + 1))]
    (hk : 1 ≤ k) (S : Finset (Fin (2 * k + 1))) :
    (∫ ω, (unboundedHittingTime
      (mixedSystem (2 * k + 1) (odd_len_pos k)).Resolving S ω).toReal
        ∂iidDrawMeasure (Fin (2 * k + 1))) = (oddMarkovValue k S : Real) := by
  rw [integral_unboundedHittingTime _ (markov_mixed_univ (by omega)),
    odd_recurrenceValue_eq_markovPotential hk]

/-- The Markov solution gives the actual expected remaining time from every
even-cycle landmark set on the infinite i.i.d. sampling space. -/
theorem integral_even_cycle_eq_markovValue {k : Nat}
    [Nonempty (Fin (2 * k))] [MeasurableSpace (Fin (2 * k))]
    [MeasurableSingletonClass (Fin (2 * k))]
    (hk : 2 ≤ k) (S : Finset (Fin (2 * k))) :
    (∫ ω, (unboundedHittingTime
      (mixedSystem (2 * k) (even_len_pos hk)).Resolving S ω).toReal
        ∂iidDrawMeasure (Fin (2 * k))) = (evenMarkovValue k hk S : Real) := by
  rw [integral_unboundedHittingTime _ (markov_mixed_univ (by omega)),
    even_recurrenceValue_eq_markovPotential hk]

/-- The odd-cycle Markov proof, stated for Mathlib's actual cycle graph and
the first mixed-resolution time of its i.i.d. vertex-sampling process. -/
theorem expected_cycleGraph_mixed_odd_markov {k : Nat}
    [Nonempty (Fin (2 * k + 1))] [MeasurableSpace (Fin (2 * k + 1))]
    [MeasurableSingletonClass (Fin (2 * k + 1))] (hk : 1 ≤ k) :
    (∫ ω, (unboundedHittingTime
      (Graph.MixedResolving (SimpleGraph.cycleGraph (2 * k + 1))) ∅ ω).toReal
        ∂iidDrawMeasure (Fin (2 * k + 1))) =
      ((5 + (1 : Rat) / ((k : Rat) * ((k + 1 : Nat) : Rat)) : Rat) : Real) := by
  have hfamily : Graph.MixedResolving (SimpleGraph.cycleGraph (2 * k + 1)) =
      (mixedSystem (2 * k + 1) (odd_len_pos k)).Resolving := by
    funext S
    exact propext (mixed_resolving_cycleGraph_iff (by omega) S)
  rw [hfamily, integral_odd_cycle_eq_markovValue hk]
  unfold oddMarkovValue
  rw [spanState_empty, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
    oddMarkovPotential_empty, oddSpanExpectation_start_closed_nat hk]

/-- The even-cycle Markov proof, stated for Mathlib's actual cycle graph and
the first mixed-resolution time of its i.i.d. vertex-sampling process. -/
theorem expected_cycleGraph_mixed_even_markov {k : Nat}
    [Nonempty (Fin (2 * k))] [MeasurableSpace (Fin (2 * k))]
    [MeasurableSingletonClass (Fin (2 * k))] (hk : 2 ≤ k) :
    (∫ ω, (unboundedHittingTime
      (Graph.MixedResolving (SimpleGraph.cycleGraph (2 * k))) ∅ ω).toReal
        ∂iidDrawMeasure (Fin (2 * k))) =
      ((5 + (1 : Rat) / ((k - 1 : Nat) : Rat) -
        (1 : Rat) / ((2 * k - 1 : Nat) : Rat) -
        (4 : Rat) / ((k + 1 : Nat) : Rat) : Rat) : Real) := by
  have hfamily : Graph.MixedResolving (SimpleGraph.cycleGraph (2 * k)) =
      (mixedSystem (2 * k) (even_len_pos hk)).Resolving := by
    funext S
    exact propext (mixed_resolving_cycleGraph_iff (by omega) S)
  rw [hfamily, integral_even_cycle_eq_markovValue hk]
  unfold evenMarkovValue
  rw [spanState_empty, evenMarkovPotential_empty hk, evenSingletonExpectation_closed_nat hk]

end ProbMetricDimProof.Cycle
