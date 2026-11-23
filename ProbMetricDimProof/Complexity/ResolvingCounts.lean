import ProbMetricDimProof.Complexity.InfinityMembership

set_option backward.isDefEq.respectTransparency false

/-!
# Counting resolving sets from adjacency input

Two counting problems sit next to the scaled expectation, for each notion and with genuine extended
distances (infinity between components):

* `resolvingCoefficient notion (A, k)`, the coefficient `R_k` of the resolving polynomial;
* `resolvingSetCount notion A`, the number of resolving sets, `R(1)`.

Both are in #P. The witness is a distance certificate, unique as in `InfinityMembership`, together
with a subset mask. A table of observations counts the masks that resolve, with or without a size
condition.
-/

namespace ProbMetricDimProof.Counting

open Turing.MultiTapeTM Cslib.Complexity
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-! ### Abstract counts -/

/-- The number of sets in an abstract family. -/
noncomputable def resolvingSetTotal (V : Type*) [Fintype V] [DecidableEq V]
    (F : Finset V → Prop) [DecidablePred F] : Nat :=
  ((Finset.univ : Finset (Finset V)).filter F).card

theorem resolvingSetTotal_congr {V : Type*} [Fintype V] [DecidableEq V]
    {F G : Finset V → Prop} [DecidablePred F] [DecidablePred G] (h : ∀ S, F S ↔ G S) :
    resolvingSetTotal V F = resolvingSetTotal V G := by
  unfold resolvingSetTotal
  congr 1
  ext S
  simp [h S]

/-! ### Observation tables -/

/-- A mask of size `k` that resolves the table. -/
def rectangularCoefficientWeight (n k : Nat) (D : List (List Nat)) (w : List Bool) : Nat :=
  if (w.take n).countP id = k ∧ rectangularNonresolving n D w = false then 1 else 0

def rectangularCoefficientCount (n k : Nat) (D : List (List Nat)) : Nat :=
  ∑ w : Fin n → Bool, rectangularCoefficientWeight n k D (List.ofFn w)

/-- A mask that resolves the table. -/
def rectangularResolvingWeight (n : Nat) (D : List (List Nat)) (w : List Bool) : Nat :=
  if rectangularNonresolving n D w = false then 1 else 0

def rectangularResolvingCount (n : Nat) (D : List (List Nat)) : Nat :=
  ∑ w : Fin n → Bool, rectangularResolvingWeight n D (List.ofFn w)

theorem rectangularResolving_ofFn (n : Nat) (D : List (List Nat)) (w : Fin n → Bool) :
    rectangularNonresolving n D (List.ofFn w) = false ↔
      (rectangularObservationSystem n D).Resolving (boolMaskEquivFinset w) := by
  rw [← Bool.not_eq_true, rectangularNonresolving_ofFn, not_not]

theorem rectangularCoefficientCount_eq (n k : Nat) (D : List (List Nat)) :
    rectangularCoefficientCount n k D =
      resolvingCount (Fin n) (rectangularObservationSystem n D).Resolving k := by
  have hw (w : Fin n → Bool) : rectangularCoefficientWeight n k D (List.ofFn w) =
      if (boolMaskEquivFinset w).card = k ∧
        (rectangularObservationSystem n D).Resolving (boolMaskEquivFinset w) then 1 else 0 := by
    have hlen : (List.ofFn w).length ≤ n := by simp
    simp only [rectangularCoefficientWeight, List.take_of_length_le hlen,
      countP_ofFn_eq_card_boolMask, rectangularResolving_ofFn]
  rw [rectangularCoefficientCount]
  simp_rw [hw]
  rw [(boolMaskEquivFinset (V := Fin n)).sum_comp
    (fun S => if S.card = k ∧ (rectangularObservationSystem n D).Resolving S then 1 else 0),
    Finset.sum_boole, Nat.cast_id, resolvingCount]
  congr 1
  ext S
  simp [Finset.mem_powersetCard]

theorem rectangularResolvingCount_eq (n : Nat) (D : List (List Nat)) :
    rectangularResolvingCount n D =
      resolvingSetTotal (Fin n) (rectangularObservationSystem n D).Resolving := by
  have hw (w : Fin n → Bool) : rectangularResolvingWeight n D (List.ofFn w) =
      if (rectangularObservationSystem n D).Resolving (boolMaskEquivFinset w) then 1 else 0 := by
    simp only [rectangularResolvingWeight, rectangularResolving_ofFn]
  rw [rectangularResolvingCount]
  simp_rw [hw]
  rw [(boolMaskEquivFinset (V := Fin n)).sum_comp
    (fun S => if (rectangularObservationSystem n D).Resolving S then 1 else 0),
    Finset.sum_boole, resolvingSetTotal]
  rfl

@[fun_prop]
theorem polyTime_rectangularCoefficientWeight :
    ComputableInPolyTime
      (fun p : ((Nat × Nat) × List (List Nat)) × List Bool =>
        rectangularCoefficientWeight p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) tableEncoding) encBits) encNat := by
  have hnon : ComputableInPolyTime
      (fun p : ((Nat × Nat) × List (List Nat)) × List Bool =>
        rectangularNonresolving p.1.1.1 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) tableEncoding) encBits) encBool :=
    polyTime_rectangularNonresolving.comp
      (g := fun p : ((Nat × Nat) × List (List Nat)) × List Bool => ((p.1.1.1, p.1.2), p.2))
      (by unfold rectangularTableEncoding tableEncoding; fun_prop)
  have hc : ComputableInPolyTime
      (fun p : ((Nat × Nat) × List (List Nat)) × List Bool =>
        decide ((p.2.take p.1.1.1).countP id = p.1.1.2) &&
          !rectangularNonresolving p.1.1.1 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) tableEncoding) encBits) encBool := by
    fun_prop
  simpa only [rectangularCoefficientWeight, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] using
    hc.ite' (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)

@[fun_prop]
theorem polyTime_rectangularResolvingWeight :
    ComputableInPolyTime
      (fun p : (Nat × List (List Nat)) × List Bool => rectangularResolvingWeight p.1.1 p.1.2 p.2)
      (encPair rectangularTableEncoding encBits) encNat := by
  have hc : ComputableInPolyTime
      (fun p : (Nat × List (List Nat)) × List Bool => !rectangularNonresolving p.1.1 p.1.2 p.2)
      (encPair rectangularTableEncoding encBits) encBool := by
    fun_prop
  simpa only [rectangularResolvingWeight, Bool.not_eq_true'] using
    hc.ite' (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)

theorem rectangularCoefficientCount_mem_SharpP :
    (fun p : (Nat × Nat) × List (List Nat) => rectangularCoefficientCount p.1.1 p.1.2 p.2) ∈
      SharpP (encPair (encPair encUnary encUnary) tableEncoding) :=
  SharpP.sum_bits_mem (mem_SharpP_of_polyTime polyTime_rectangularCoefficientWeight)
    (by unfold tableEncoding; fun_prop)

theorem rectangularResolvingCount_mem_SharpP :
    (fun p : Nat × List (List Nat) => rectangularResolvingCount p.1 p.2) ∈
      SharpP rectangularTableEncoding :=
  SharpP.sum_bits_mem (mem_SharpP_of_polyTime polyTime_rectangularResolvingWeight)
    (by unfold rectangularTableEncoding tableEncoding; fun_prop)

/-! ### Graphs -/

/-- The coefficient `R_k` of the resolving polynomial, with extended distances. -/
noncomputable def resolvingCoefficient (notion : PdimNotion) (p : List (List Bool) × Nat) : Nat :=
  resolvingCount (Fin p.1.length) (extendedSystem notion p.1).Resolving p.2

/-- The number of resolving sets, with extended distances. -/
noncomputable def resolvingSetCount (notion : PdimNotion) (A : List (List Bool)) : Nat :=
  resolvingSetTotal (Fin A.length) (extendedSystem notion A).Resolving

/-- The input of a coefficient query: an adjacency table and a unary size. -/
abbrev coefficientEncoding : List (List Bool) × Nat ↪ List Bool :=
  encPair adjacencyEncoding encUnary

theorem infinityRows_resolving_iff_extended (notion : PdimNotion) (A : List (List Bool))
    (S : Finset (Fin A.length)) :
    (rectangularObservationSystem A.length
        (infinityRows notion A (infinityGraphDistanceTable A))).Resolving S ↔
      (extendedSystem notion A).Resolving S :=
  (infinityRows_resolving_iff notion A _ (verify_infinityGraphDistanceTable A) S).trans
    (infinityResolving_iff_extendedSystem notion A S)

theorem rectangularCoefficientCount_extended (notion : PdimNotion) (A : List (List Bool))
    (k : Nat) :
    rectangularCoefficientCount A.length k (infinityRows notion A (infinityGraphDistanceTable A)) =
      resolvingCoefficient notion (A, k) := by
  rw [rectangularCoefficientCount_eq, resolvingCoefficient]
  exact resolvingCount_congr (infinityRows_resolving_iff_extended notion A) k

theorem rectangularResolvingCount_extended (notion : PdimNotion) (A : List (List Bool)) :
    rectangularResolvingCount A.length (infinityRows notion A (infinityGraphDistanceTable A)) =
      resolvingSetCount notion A := by
  rw [rectangularResolvingCount_eq, resolvingSetCount]
  exact resolvingSetTotal_congr (infinityRows_resolving_iff_extended notion A)

/-! ### Membership -/

def coefficientWitnessContribution (notion : PdimNotion) (p : List (List Bool) × Nat)
    (word : List Bool) : Nat :=
  distanceWitnessContribution verifyInfinityDistanceWord
    (fun A D => rectangularCoefficientCount A.length p.2 (infinityRows notion A D)) p.1 word

def coefficientWitnessCount (notion : PdimNotion) (p : List (List Bool) × Nat) : Nat :=
  ∑ w : Fin (p.1.length * p.1.length * p.1.length) → Bool,
    coefficientWitnessContribution notion p (List.ofFn w)

theorem coefficientWitnessCount_eq (notion : PdimNotion) (p : List (List Bool) × Nat) :
    coefficientWitnessCount notion p = resolvingCoefficient notion p := by
  have h := distanceWitnessCount_eq_of_unique
    (fun A D => rectangularCoefficientCount A.length p.2 (infinityRows notion A D)) p.1 _
    (verify_encoded_infinityGraphDistanceTable p.1)
    (decode_encode_infinityGraphDistanceTable p.1) verifyInfinityDistanceWord_unique
  exact h.trans (rectangularCoefficientCount_extended notion p.1 p.2)

def resolvingWitnessCount (notion : PdimNotion) (A : List (List Bool)) : Nat :=
  distanceWitnessCount verifyInfinityDistanceWord
    (fun A D => rectangularResolvingCount A.length (infinityRows notion A D)) A

theorem resolvingWitnessCount_eq (notion : PdimNotion) (A : List (List Bool)) :
    resolvingWitnessCount notion A = resolvingSetCount notion A :=
  (distanceWitnessCount_eq_of_unique _ A _ (verify_encoded_infinityGraphDistanceTable A)
    (decode_encode_infinityGraphDistanceTable A) verifyInfinityDistanceWord_unique).trans
      (rectangularResolvingCount_extended notion A)

theorem coefficientWitnessContribution_mem_SharpP (notion : PdimNotion) :
    (fun q : (List (List Bool) × Nat) × List Bool =>
        coefficientWitnessContribution notion q.1 q.2) ∈
      SharpP (encPair coefficientEncoding encBits) := by
  unfold coefficientWitnessContribution distanceWitnessContribution
  have hverify : ComputableInPolyTime
      (fun q : (List (List Bool) × Nat) × List Bool => verifyInfinityDistanceWord q.1.1 q.2)
      (encPair coefficientEncoding encBits) encBool :=
    polyTime_verifyInfinityDistanceWord.comp
      (g := fun q : (List (List Bool) × Nat) × List Bool => (q.1.1, q.2))
      (by unfold coefficientEncoding adjacencyWordEncoding adjacencyEncoding; fun_prop)
  apply SharpP.ite_mem hverify _ SharpP.zero_mem
  have hD : ComputableInPolyTime
      (fun q : (List (List Bool) × Nat) × List Bool =>
        (q.1.1, decodeDistanceTable q.1.1.length q.2))
      (encPair coefficientEncoding encBits) (encPair adjacencyEncoding tableEncoding) := by
    unfold coefficientEncoding adjacencyEncoding
    fun_prop
  have hrows := (polyTime_infinityRows notion).comp hD
  have hn : ComputableInPolyTime (fun q : (List (List Bool) × Nat) × List Bool => q.1.1.length)
      (encPair coefficientEncoding encBits) encUnary := by
    unfold coefficientEncoding adjacencyEncoding
    fun_prop
  have hk : ComputableInPolyTime (fun q : (List (List Bool) × Nat) × List Bool => q.1.2)
      (encPair coefficientEncoding encBits) encUnary := by
    unfold coefficientEncoding
    fun_prop
  have hmem := SharpP.comp_mem rectangularCoefficientCount_mem_SharpP ((hn.prod hk).prod hrows)
  exact hmem

theorem resolvingCoefficient_mem_SharpP (notion : PdimNotion) :
    resolvingCoefficient notion ∈ SharpP coefficientEncoding := by
  rw [← funext (coefficientWitnessCount_eq notion)]
  exact SharpP.sum_bits_mem (coefficientWitnessContribution_mem_SharpP notion)
    (by unfold coefficientEncoding adjacencyEncoding; fun_prop)

theorem resolvingSetCount_mem_SharpP (notion : PdimNotion) :
    resolvingSetCount notion ∈ SharpP adjacencyEncoding := by
  rw [← funext (resolvingWitnessCount_eq notion)]
  exact distanceWitnessCount_mem_SharpP
    (distanceWitnessContribution_mem_SharpP (prepare := fun A D => (A.length, infinityRows notion A D))
      polyTime_verifyInfinityDistanceWord rectangularResolvingCount_mem_SharpP
      ((polyTime_adjacencyOrder (ComputableInPolyTime.fst _ _)).prod (polyTime_infinityRows notion)))

end ProbMetricDimProof.Counting
