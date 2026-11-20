import ProbMetricDimProof.Complexity.CountingWitness
import ProbMetricDimProof.Graph.Resolving
import Mathlib.Data.List.FinRange

/-!
# Executable weighted counts for finite observation tables

Rows enumerate objects and the explicit number of columns counts landmarks.
Missing entries are zero. Boolean masks name subsets uniquely. The weighted
count is exactly `(n - 1)! * pdimClosedForm` of the represented system.
The square-table interface uses the row count as its landmark count.
`Complexity.MatrixMembership` proves membership in a machine-based class #P.
-/

namespace ProbMetricDimProof.Counting

open scoped BigOperators

/-- Read an entry; absent rows or columns have value zero. -/
def entry (D : List (List Nat)) (x s : Nat) : Nat := (D.getD x []).getD s 0

def rectangularNonresolving (n : Nat) (D : List (List Nat)) (w : List Bool) : Bool :=
  (List.range D.length).any fun x =>
    (List.range D.length).any fun y =>
      !(x == y) && (List.range n).all fun s =>
        !(w.getD s false) || entry D x s == entry D y s

def rectangularSubsetWeight (n : Nat) (D : List (List Nat)) (w : List Bool) : Nat :=
  let k := (w.take n).countP id
  if k < n ∧ rectangularNonresolving n D w then
    k.factorial * (n - 1 - k).factorial
  else 0

def rectangularTableCount (n : Nat) (D : List (List Nat)) : Nat :=
  ∑ w : Fin n → Bool, rectangularSubsetWeight n D (List.ofFn w)

def rectangularObservationSystem (n : Nat) (D : List (List Nat)) :
    ResolverSystem (Fin n) (Fin D.length) := ⟨fun s x => entry D x s⟩

instance (n : Nat) (D : List (List Nat)) :
    DecidablePred (rectangularObservationSystem n D).Resolving := fun _ => by
  unfold ResolverSystem.Resolving ResolverSystem.Separates
  infer_instance

theorem rectangularNonresolving_ofFn (n : Nat) (D : List (List Nat)) (w : Fin n → Bool) :
    rectangularNonresolving n D (List.ofFn w) = true ↔
      ¬ (rectangularObservationSystem n D).Resolving (boolMaskEquivFinset w) := by
  simp only [rectangularNonresolving, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne, Bool.or_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, h⟩ hres
    obtain ⟨s, hs, hsep⟩ := hres ⟨x, hx⟩ ⟨y, hy⟩ (by
      intro heq
      exact hxy (congrArg Fin.val heq))
    have heq := h s s.isLt
    have hw := (mem_boolMaskEquivFinset w s).mp hs
    simp only [List.getD, List.getElem?_ofFn, s.isLt, ↓reduceDIte, Option.getD_some] at heq
    rw [hw] at heq
    exact hsep (heq.resolve_left (by decide))
  · intro hnon
    simp only [ResolverSystem.Resolving, ResolverSystem.Separates] at hnon
    push Not at hnon
    obtain ⟨x, y, hxy, h⟩ := hnon
    refine ⟨x.val, x.isLt, y.val, y.isLt, ?_, ?_⟩
    · intro heq
      exact hxy (Fin.ext heq)
    · intro s hs
      have hget : (List.ofFn w).getD s false = w ⟨s, hs⟩ := by
        simp [List.getD, hs]
      rw [hget]
      by_cases hw : w ⟨s, hs⟩ = true
      · exact Or.inr (h ⟨s, hs⟩ ((mem_boolMaskEquivFinset _ _).mpr hw))
      · exact Or.inl (Bool.eq_false_iff.mpr hw)

private theorem mask_count {n : Nat} (w : Fin n → Bool) :
    (List.ofFn w).countP id = (boolMaskEquivFinset w).card := by
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp [boolMaskEquivFinset]

theorem rectangularSubsetWeight_ofFn (n : Nat) (D : List (List Nat)) (w : Fin n → Bool) :
    rectangularSubsetWeight n D (List.ofFn w) =
      subsetWitnessCount (rectangularObservationSystem n D).Resolving
        (boolMaskEquivFinset w) := by
  have hlen : (List.ofFn w).length ≤ n := by simp
  rw [rectangularSubsetWeight, List.take_of_length_le hlen, mask_count]
  simp only [subsetWitnessCount, Fintype.card_fin, rectangularNonresolving_ofFn]

theorem rectangularTableCount_eq_scaledProfileSum (n : Nat) (D : List (List Nat)) :
    rectangularTableCount n D = scaledProfileSum n
      (nonResolvingCount (Fin n) (rectangularObservationSystem n D).Resolving) := by
  have h := sum_mask_subsetWitnessCount (rectangularObservationSystem n D).Resolving
  simp only [Fintype.card_fin] at h
  rw [rectangularTableCount]
  simp_rw [rectangularSubsetWeight_ofFn]
  exact h

theorem factorial_mul_pdimClosedForm_rectangular (n : Nat) (D : List (List Nat)) :
    ((n - 1).factorial : Rat) *
      pdimClosedForm (Fin n) (rectangularObservationSystem n D).Resolving =
        (rectangularTableCount n D : Rat) := by
  rw [rectangularTableCount_eq_scaledProfileSum]
  simpa only [Fintype.card_fin] using
    factorial_mul_pdimClosedForm (rectangularObservationSystem n D).Resolving

/-- A square table uses its row count as the number of landmarks. -/
def nonresolving (D : List (List Nat)) (w : List Bool) : Bool :=
  rectangularNonresolving D.length D w

def subsetWeight (D : List (List Nat)) (w : List Bool) : Nat :=
  rectangularSubsetWeight D.length D w

def tableCount (D : List (List Nat)) : Nat := rectangularTableCount D.length D

def observationSystem (D : List (List Nat)) : ResolverSystem (Fin D.length) (Fin D.length) :=
  rectangularObservationSystem D.length D

instance (D : List (List Nat)) : DecidablePred (observationSystem D).Resolving :=
  inferInstanceAs (DecidablePred (rectangularObservationSystem D.length D).Resolving)

theorem nonresolving_ofFn (D : List (List Nat)) (w : Fin D.length → Bool) :
    nonresolving D (List.ofFn w) = true ↔
      ¬ (observationSystem D).Resolving (boolMaskEquivFinset w) :=
  rectangularNonresolving_ofFn D.length D w

theorem subsetWeight_ofFn (D : List (List Nat)) (w : Fin D.length → Bool) :
    subsetWeight D (List.ofFn w) =
      subsetWitnessCount (observationSystem D).Resolving (boolMaskEquivFinset w) :=
  rectangularSubsetWeight_ofFn D.length D w

/-- The executable count equals the generic weighted non-resolving profile sum. -/
theorem tableCount_eq_scaledProfileSum (D : List (List Nat)) :
    tableCount D = scaledProfileSum D.length
      (nonResolvingCount (Fin D.length) (observationSystem D).Resolving) :=
  rectangularTableCount_eq_scaledProfileSum D.length D

/-- Exact counting identity, without any assumption that the table is a metric. -/
theorem factorial_mul_pdimClosedForm_observationSystem (D : List (List Nat)) :
    ((D.length - 1).factorial : Rat) *
        pdimClosedForm (Fin D.length) (observationSystem D).Resolving = (tableCount D : Rat) :=
  factorial_mul_pdimClosedForm_rectangular D.length D

/-- The scaled rational closed form, regarded as a natural number. Its denominator is one
by `factorial_mul_pdimClosedForm_observationSystem`, so taking the numerator loses no value. -/
noncomputable def scaledTablePdim (D : List (List Nat)) : Nat :=
  (((D.length - 1).factorial : Rat) *
    pdimClosedForm (Fin D.length) (observationSystem D).Resolving).num.toNat

@[simp]
theorem scaledTablePdim_eq_tableCount (D : List (List Nat)) :
    scaledTablePdim D = tableCount D := by
  rw [scaledTablePdim, factorial_mul_pdimClosedForm_observationSystem]
  simp

open Graph in
open Classical in
/-- A table of actual graph distances gives the same weighted count as the graph's pdim. -/
theorem factorial_mul_graph_pdim_of_table (D : List (List Nat))
    (G : SimpleGraph (Fin D.length))
    (hD : ∀ s x, G.dist s x = entry D x s) :
    ((D.length - 1).factorial : Rat) *
        pdimClosedForm (Fin D.length) (vertexSystem G).Resolving = (tableCount D : Rat) := by
  classical
  have hres : ∀ S, (vertexSystem G).Resolving S ↔ (observationSystem D).Resolving S := by
    intro S
    simp only [ResolverSystem.Resolving, ResolverSystem.Separates, vertexSystem, observationSystem,
      rectangularObservationSystem]
    simp_rw [hD]
  rw [pdimClosedForm_congr hres]
  exact factorial_mul_pdimClosedForm_observationSystem D

end ProbMetricDimProof.Counting
