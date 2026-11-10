import ProbMetricDimProof.PDim.SamplingProbability
import ProbMetricDimProof.PDim.ProfileComparison
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset

/-!
# Sampling without replacement

The finite sample space consists of all vertex permutations.  The first `k`
vertices form a uniform `k`-subset.  For an upward-closed absorbing family the
first hitting time therefore has the non-resolving profile tail probabilities.
-/

namespace ProbMetricDimProof

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A fixed enumeration supplies the initial segment before random relabeling. -/
noncomputable def orderedVertexPrefix (V : Type*) [Fintype V] [DecidableEq V]
    (k : Nat) : Finset V :=
  Finset.univ.filter fun v => (Fintype.equivFin V v).val < k

/-- The marked vertices after `k` distinct draws in the order specified by `π`. -/
noncomputable def permutationPrefix (k : Nat) (π : Equiv.Perm V) : Finset V :=
  (orderedVertexPrefix V k).map π.toEmbedding

theorem orderedVertexPrefix_card {k : Nat} (hk : k ≤ Fintype.card V) :
    (orderedVertexPrefix V k).card = k := by
  classical
  have h : (orderedVertexPrefix V k).card = (Finset.range k).card := by
    apply Finset.card_bij (fun v _ => (Fintype.equivFin V v).val)
    · intro v hv
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
    · intro v hv w hw h
      exact (Fintype.equivFin V).injective (Fin.ext h)
    · intro i hi
      have hin := Finset.mem_range.mp hi
      refine ⟨(Fintype.equivFin V).symm ⟨i, lt_of_lt_of_le hin hk⟩, ?_, ?_⟩
      · simp [orderedVertexPrefix, hin]
      · simp
  simpa using h

theorem permutationPrefix_card {k : Nat} (hk : k ≤ Fintype.card V)
    (π : Equiv.Perm V) : (permutationPrefix k π).card = k := by
  simp [permutationPrefix, orderedVertexPrefix_card hk]

theorem permutationPrefix_mono (π : Equiv.Perm V) : Monotone (fun k => permutationPrefix k π) := by
  intro k l hkl
  apply Finset.map_subset_map.mpr
  intro v hv
  simp only [orderedVertexPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact lt_of_lt_of_le hv hkl

@[simp]
theorem permutationPrefix_full (π : Equiv.Perm V) :
    permutationPrefix (Fintype.card V) π = Finset.univ := by
  apply Finset.eq_univ_of_card
  exact permutationPrefix_card le_rfl π

theorem permutationPrefix_trans (k : Nat) (π σ : Equiv.Perm V) :
    permutationPrefix k (π.trans σ) = (permutationPrefix k π).map σ.toEmbedding := by
  simp [permutationPrefix, Finset.map_map]

/-- Relabeling vertices bijects the permutation fibers of any two `k`-subsets. -/
theorem permutationPrefix_fiber_card_eq {S T : Finset V} {k : Nat}
    (hS : S.card = k) (hT : T.card = k) :
    ((Finset.univ : Finset (Equiv.Perm V)).filter (fun π => permutationPrefix k π = S)).card =
      ((Finset.univ : Finset (Equiv.Perm V)).filter (fun π => permutationPrefix k π = T)).card := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S T (hS.trans hT.symm)
  apply Finset.card_bij (fun π _ => π.trans σ)
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [permutationPrefix_trans, hπ, hσ]
  · intro π hπ ρ hρ heq
    apply Equiv.ext
    intro v
    exact σ.injective (congrArg (fun e : Equiv.Perm V => e v) heq)
  · intro ρ hρ
    refine ⟨ρ.trans σ.symm, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      rw [permutationPrefix_trans, hρ, ← hσ]
      simp [Finset.map_map]
    · ext v
      simp

/-- Under a uniform vertex permutation, the non-absorbing probability at level
`k` is the fraction of non-absorbing `k`-subsets. -/
theorem permutationPrefix_nonResolving_fraction
    (A : Finset V → Prop) [DecidablePred A] {k : Nat} (hk : k ≤ Fintype.card V) :
    (((Finset.univ : Finset (Equiv.Perm V)).filter
      (fun π => ¬ A (permutationPrefix k π))).card : Rat) /
        (Fintype.card (Equiv.Perm V) : Rat) =
      (nonResolvingCount V A k : Rat) / (Nat.choose (Fintype.card V) k : Rat) := by
  classical
  let c := ((Finset.univ : Finset (Equiv.Perm V)).filter
    (fun π => permutationPrefix k π = orderedVertexPrefix V k)).card
  have hfib (S : Finset V) (hS : S.card = k) :
      ((Finset.univ : Finset (Equiv.Perm V)).filter
        (fun π => permutationPrefix k π = S)).card = c :=
    permutationPrefix_fiber_card_eq hS (orderedVertexPrefix_card hk)
  have htotal : Fintype.card (Equiv.Perm V) = Nat.choose (Fintype.card V) k * c := by
    calc
      Fintype.card (Equiv.Perm V) =
          ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
            ((Finset.univ : Finset (Equiv.Perm V)).filter
              (fun π => permutationPrefix k π = S)).card := by
        apply Finset.card_eq_sum_card_fiberwise
        intro π hπ
        simp [Finset.mem_powersetCard, permutationPrefix_card hk π]
      _ = ∑ _S ∈ (Finset.univ : Finset V).powersetCard k, c := by
        apply Finset.sum_congr rfl
        intro S hS
        exact hfib S (Finset.mem_powersetCard.mp hS).2
      _ = _ := by simp
  have hnon : ((Finset.univ : Finset (Equiv.Perm V)).filter
      (fun π => ¬ A (permutationPrefix k π))).card = nonResolvingCount V A k * c := by
    have hsum := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Equiv.Perm V)) (nonResolvingSubsets V A k)
      (permutationPrefix k)
    have hfilter : (Finset.univ : Finset (Equiv.Perm V)).filter
        (fun π => permutationPrefix k π ∈ nonResolvingSubsets V A k) =
        Finset.univ.filter (fun π => ¬ A (permutationPrefix k π)) := by
      ext π
      simp [nonResolvingSubsets, Finset.mem_powersetCard, permutationPrefix_card hk π]
    rw [hfilter] at hsum
    rw [← hsum]
    calc
      (∑ S ∈ nonResolvingSubsets V A k,
          ((Finset.univ : Finset (Equiv.Perm V)).filter
            (fun π => permutationPrefix k π = S)).card) =
          ∑ _S ∈ nonResolvingSubsets V A k, c := by
        apply Finset.sum_congr rfl
        intro S hS
        exact hfib S (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      _ = _ := by simp [nonResolvingCount]
  have hc : (c : Rat) ≠ 0 := by
    have hcNat : c ≠ 0 := by
      intro hz
      have hzero : Fintype.card (Equiv.Perm V) = 0 := htotal.trans (by simp [hz])
      exact Fintype.card_ne_zero hzero
    exact_mod_cast hcNat
  rw [hnon, htotal]
  push_cast
  exact mul_div_mul_right _ _ hc

/-- First absorbing prefix in a sampling order without replacement. -/
noncomputable def withoutReplacementTime (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (π : Equiv.Perm V) : Nat :=
  Nat.find (show ∃ k, A (permutationPrefix k π) from
    ⟨Fintype.card V, by simpa using hfull⟩)

theorem withoutReplacementTime_spec (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (π : Equiv.Perm V) :
    A (permutationPrefix (withoutReplacementTime A hfull π) π) :=
  by
    unfold withoutReplacementTime
    exact Nat.find_spec (p := fun k => A (permutationPrefix k π)) _

theorem withoutReplacementTime_le_card (A : Finset V → Prop) [DecidablePred A]
    (hfull : A (Finset.univ : Finset V)) (π : Equiv.Perm V) :
    withoutReplacementTime A hfull π ≤ Fintype.card V := by
  apply Nat.find_min'
  simpa using hfull

theorem withoutReplacementTime_le_iff (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (hfull : A (Finset.univ : Finset V))
    (π : Equiv.Perm V) (k : Nat) :
    withoutReplacementTime A hfull π ≤ k ↔ A (permutationPrefix k π) := by
  constructor
  · intro h
    exact hA (permutationPrefix_mono π h) (withoutReplacementTime_spec A hfull π)
  · intro h
    unfold withoutReplacementTime
    exact Nat.find_min' _ h

theorem withoutReplacementTime_tail_iff (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (hfull : A (Finset.univ : Finset V))
    (π : Equiv.Perm V) (k : Nat) :
    k < withoutReplacementTime A hfull π ↔ ¬ A (permutationPrefix k π) := by
  rw [← withoutReplacementTime_le_iff A hA hfull π k, Nat.not_le]

/-- Pathwise tail-sum identity for the actual first absorbing prefix. -/
theorem withoutReplacementTime_eq_tail_sum (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (hfull : A (Finset.univ : Finset V)) (π : Equiv.Perm V) :
    withoutReplacementTime A hfull π =
      ∑ k ∈ Finset.range (Fintype.card V), if ¬ A (permutationPrefix k π) then 1 else 0 := by
  have ht := withoutReplacementTime_le_card A hfull π
  have hfilter : (Finset.range (Fintype.card V)).filter
      (fun k => ¬ A (permutationPrefix k π)) =
      Finset.range (withoutReplacementTime A hfull π) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range,
      ← withoutReplacementTime_tail_iff A hA hfull π k]
    omega
  rw [Finset.sum_boole, hfilter, Finset.card_range]
  simp

/-- Proposition 3.3 as a uniform average over all vertex permutations. -/
theorem withoutReplacementTime_uniform_average
    (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (hfull : A (Finset.univ : Finset V)) :
    (∑ π : Equiv.Perm V, (withoutReplacementTime A hfull π : Rat)) /
        (Fintype.card (Equiv.Perm V) : Rat) =
      withoutReplacementSum (Fintype.card V) (fun k => (nonResolvingCount V A k : Rat)) := by
  have htime (π : Equiv.Perm V) :
      (withoutReplacementTime A hfull π : Rat) =
        ∑ k ∈ Finset.range (Fintype.card V),
          if ¬ A (permutationPrefix k π) then 1 else 0 := by
    exact_mod_cast withoutReplacementTime_eq_tail_sum A hA hfull π
  simp_rw [htime]
  rw [Finset.sum_comm, Finset.sum_div]
  unfold withoutReplacementSum
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_boole]
  exact permutationPrefix_nonResolving_fraction A (Nat.le_of_lt (Finset.mem_range.mp hk))

open MeasureTheory in
/-- The profile formula is the expectation of the first hitting time on the
uniform permutation probability space. -/
theorem integral_withoutReplacementTime
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (A : Finset V → Prop) [DecidablePred A]
    (hA : UpwardClosed A) (hfull : A (Finset.univ : Finset V)) :
    (∫ π, (withoutReplacementTime A hfull π : Real)
      ∂(uniformFinitePMF (Equiv.Perm V)).toMeasure) =
      (withoutReplacementSum (Fintype.card V)
        (fun k => (nonResolvingCount V A k : Rat)) : Real) := by
  rw [integral_uniformFinitePMF]
  have h := congrArg (fun q : Rat => (q : Real))
    (withoutReplacementTime_uniform_average A hA hfull)
  simpa only [Rat.cast_div, Rat.cast_sum, Rat.cast_natCast] using h

end ProbMetricDimProof
