import ProbMetricDimProof.Complexity.SingleChoiceHub
import ProbMetricDimProof.Complexity.SingleChoiceCount

/-! Counts for the vertex, edge and mixed gadgets with singleton choices. -/

namespace ProbMetricDimProof.Hardness

open ProbMetricDimProof.Graph
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- The number of subsets satisfying a predicate. -/
noncomputable def subsetCount {V : Type*} [Fintype V] (P : Finset V → Prop) : Nat :=
  ((Finset.univ : Finset (Finset V)).filter P).card

private theorem subsetCount_eq_sum {V : Type*} [Fintype V] (P : Finset V → Prop) :
    subsetCount P = ∑ S : Finset V, if P S then 1 else 0 := by
  have h := Finset.sum_boole (R := Nat) P Finset.univ
  simpa only [subsetCount, Nat.cast_id] using h.symm

/-- Counting by size and summing recovers the total count. -/
theorem subsetCount_eq_sum_resolvingCount {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset V → Prop) [DecidablePred P] :
    subsetCount P = ∑ k ∈ Finset.range (Fintype.card V + 1), resolvingCount V P k := by
  rw [subsetCount_eq_sum, ← Finset.sum_fiberwise_of_maps_to
    (g := Finset.card) (t := Finset.range (Fintype.card V + 1))]
  · apply Finset.sum_congr rfl
    intro k _
    have hcount := @Finset.sum_boole (Finset V) Nat _ P
      (fun S => Classical.propDecidable (P S)) (Finset.univ.filter fun S : Finset V => S.card = k)
    simp only [Nat.cast_id] at hcount
    refine hcount.trans ?_
    unfold resolvingCount
    congr 1
    ext S
    simp [Finset.mem_powersetCard]
  · intro S _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S))

private theorem subsetCount_congr {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (P : Finset V → Prop) (Q : Finset W → Prop)
    (h : ∀ S, P S ↔ Q (S.map e.toEmbedding)) : subsetCount P = subsetCount Q := by
  rw [subsetCount_eq_sum, subsetCount_eq_sum]
  apply Finset.sum_equiv (Equiv.finsetCongr e) (by simp)
  intro S _
  exact if_congr (h S) rfl rfl

private theorem subsetCount_sum {V W : Type*} [Fintype V] [Fintype W]
    (P : Finset V → Finset W → Prop) :
    subsetCount (fun S : Finset (V ⊕ W) => P S.toLeft S.toRight) =
      ∑ A : Finset V, subsetCount (P A) := by
  rw [subsetCount_eq_sum, ← Finset.sumEquiv.toEquiv.symm.sum_comp, Fintype.sum_prod_type]
  simp [subsetCount_eq_sum]

private theorem subsetCount_separate {V W : Type*} [Fintype V] [Fintype W]
    (P : Finset V → Prop) (Q : Finset W → Prop) :
    subsetCount (fun S : Finset (V ⊕ W) => P S.toLeft ∧ Q S.toRight) =
      subsetCount P * subsetCount Q := by
  rw [subsetCount_sum (fun A B => P A ∧ Q B), subsetCount_eq_sum P, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : P A <;> simp [subsetCount, hA]

private theorem subsetCount_ignoreLeft {V W : Type*} [Fintype V] [Fintype W]
    (Q : Finset W → Prop) :
    subsetCount (fun S : Finset (V ⊕ W) => Q S.toRight) = 2 ^ Fintype.card V * subsetCount Q := by
  classical
  unfold subsetCount
  exact card_filter_toRight Q

private def singleChoiceCoreFamily {α ε : Type*} [DecidableEq α] [DecidableEq ε]
    (D : EdgeList α ε) (S : Finset (α ⊕ (ε × Bool))) : Prop :=
  ∀ g, g ∈ cloneSupport S.toRight ∨ D.src g ∈ S.toLeft ∨ D.dst g ∈ S.toLeft

private theorem subsetCount_singleChoiceCore {α ε : Type*} [Fintype α] [DecidableEq α]
    [Fintype ε] [DecidableEq ε] (D : EdgeList α ε) :
    subsetCount (singleChoiceCoreFamily D) = singleChoiceCoverCount D := by
  unfold singleChoiceCoreFamily
  rw [subsetCount_sum (fun A B => ∀ g, g ∈ cloneSupport B ∨ D.src g ∈ A ∨ D.dst g ∈ A),
    singleChoiceCoverCount_eq_sum]
  apply Finset.sum_congr rfl
  intro A _
  unfold subsetCount
  have hcount := card_filter_cloneSupport (T := Bool)
    (fun S => ∀ g, g ∈ S ∨ D.src g ∈ A ∨ D.dst g ∈ A)
  refine Eq.trans ?_ (hcount.trans ?_)
  · apply congrArg Finset.card
    ext S
    simp
  · simpa using sum_cover_edges (fun g => D.src g ∈ A ∨ D.dst g ∈ A)

private theorem subsetCount_hitPairs (I : Type*) [Fintype I] :
    subsetCount (fun S : Finset (I × Bool) => ∀ i, ∃ b, (i, b) ∈ S) = 3 ^ Fintype.card I := by
  classical
  have h (S : Finset (I × Bool)) : (∀ i, ∃ b, (i, b) ∈ S) ↔ cloneSupport S = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    simp [mem_cloneSupport, Finset.Nonempty, mem_cloneFiber]
  unfold subsetCount
  simp_rw [h]
  rw [card_filter_cloneSupport (fun U : Finset I => U = Finset.univ)]
  simp

private theorem subsetCount_containsPairs (I : Type*) [Fintype I] :
    subsetCount (fun S : Finset (I × Bool) => ∀ i b, (i, b) ∈ S) = 1 := by
  classical
  have h (S : Finset (I × Bool)) : (∀ i b, (i, b) ∈ S) ↔ S = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    simp
  unfold subsetCount
  calc
    _ = ({Finset.univ} : Finset (Finset (I × Bool))).card := by
      apply congrArg Finset.card
      ext S
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using h S
    _ = 1 := Finset.card_singleton _

private theorem subsetCount_landmarkAndCore {I Idle α ε : Type*}
    [Fintype I] [Fintype Idle] [Fintype α] [Fintype ε] [DecidableEq α] [DecidableEq ε]
    (D : EdgeList α ε) (P : Finset (I × Bool) → Prop) :
    subsetCount (fun S : Finset (Idle ⊕ ((I × Bool) ⊕ (α ⊕ (ε × Bool)))) =>
        P S.toRight.toLeft ∧ singleChoiceCoreFamily D S.toRight.toRight) =
      2 ^ Fintype.card Idle * subsetCount P * singleChoiceCoverCount D := by
  rw [subsetCount_ignoreLeft (fun S => P S.toLeft ∧ singleChoiceCoreFamily D S.toRight),
    subsetCount_separate P (singleChoiceCoreFamily D), subsetCount_singleChoiceCore, mul_assoc]

variable {α ε : Type*} [Fintype α] [Fintype ε] {m : Nat}

private abbrev singleChoiceHubEquiv : SingleChoiceHubVertex α ε m ≃
    PUnit.{1} ⊕ ((Fin m × Bool) ⊕ (α ⊕ (ε × Bool))) :=
  (Equiv.optionEquivSumPUnit _).trans (Equiv.sumComm _ _)

theorem subsetCount_singleChoiceHub (D : EdgeList α ε) (c : LandmarkCode α ε m) :
    subsetCount (vertexSystem (singleChoiceHubGraph D c)).Resolving =
      2 * 3 ^ m * singleChoiceCoverCount D := by
  classical
  let P := fun S : Finset (PUnit.{1} ⊕ ((Fin m × Bool) ⊕ (α ⊕ (ε × Bool)))) =>
    (∀ i, ∃ b, (i, b) ∈ S.toRight.toLeft) ∧ singleChoiceCoreFamily D S.toRight.toRight
  calc
    _ = subsetCount P := by
      apply subsetCount_congr singleChoiceHubEquiv
      intro S
      rw [singleChoiceHub_resolving_iff]
      simp only [P, singleChoiceCoreFamily, mem_cloneSupport, Finset.Nonempty,
        mem_cloneFiber, Finset.mem_toLeft, Finset.mem_toRight, Finset.mem_map_equiv]
      rfl
    _ = _ := by
      dsimp only [P]
      rw [subsetCount_landmarkAndCore D (fun S : Finset (Fin m × Bool) => ∀ i, ∃ b, (i, b) ∈ S),
        subsetCount_hitPairs]
      simp

private def singleChoiceForkEquiv : ForkVertex α ε m Unit ≃
    Option (ForkCoordinate α ε m Unit ⊕ ε) ⊕
      ((ForkCoordinate α ε m Unit × Bool) ⊕ (α ⊕ (ε × Bool))) where
  toFun
    | none => .inl none
    | some (.inl (i, none)) => .inl (some (.inl i))
    | some (.inl (i, some b)) => .inr (.inl (i, b))
    | some (.inr (.inl (a, _))) => .inr (.inr (.inl a))
    | some (.inr (.inr (.inl p))) => .inr (.inr (.inr p))
    | some (.inr (.inr (.inr g))) => .inl (some (.inr g))
  invFun
    | .inl none => none
    | .inl (some (.inl i)) => forkLandmark i
    | .inl (some (.inr g)) => forkCoreVertex (forkCentre g)
    | .inr (.inl (i, b)) => forkLeaf i b
    | .inr (.inr (.inl a)) => forkCoreVertex (forkChoice a ())
    | .inr (.inr (.inr (g, b))) => forkCoreVertex (forkArm g b)
  left_inv := by
    rintro (_ | (⟨i, _ | b⟩ | (⟨a, ⟨⟩⟩ | (⟨g, b⟩ | g)))) <;> rfl
  right_inv := by
    rintro ((_ | (i | g)) | (⟨i, b⟩ | (a | ⟨g, b⟩))) <;> rfl

omit [Fintype α] in
private theorem singleChoiceFork_core_iff (D : EdgeList α ε)
    (S : Finset (ForkVertex α ε m Unit)) :
    (∀ g, ∃ s ∈ S, forkCoreCovers D g s) ↔
      singleChoiceCoreFamily D (S.map singleChoiceForkEquiv.toEmbedding).toRight.toRight := by
  classical
  unfold singleChoiceCoreFamily
  simp only [mem_cloneSupport, Finset.Nonempty, mem_cloneFiber, Finset.mem_toLeft, Finset.mem_toRight,
    Finset.mem_map_equiv, singleChoiceForkEquiv]
  apply forall_congr'
  intro g
  constructor
  · rintro ⟨s, hs, hc⟩
    rcases s with _ | (⟨i, t⟩ | (⟨a, ⟨⟩⟩ | (⟨h, b⟩ | h))) <;>
      simp only [forkCoreCovers] at hc
    · rcases hc with rfl | rfl
      · exact Or.inr (Or.inl hs)
      · exact Or.inr (Or.inr hs)
    · subst h
      exact Or.inl ⟨b, hs⟩
  · rintro (⟨b, hb⟩ | hsrc | hdst)
    · exact ⟨forkCoreVertex (forkArm g b), hb, rfl⟩
    · exact ⟨forkCoreVertex (forkChoice (D.src g) ()), hsrc, Or.inl rfl⟩
    · exact ⟨forkCoreVertex (forkChoice (D.dst g) ()), hdst, Or.inr rfl⟩

theorem subsetCount_singleChoiceFork_edge (D : EdgeList α ε) :
    subsetCount (edgeSystem (forkGraph D m Unit)).Resolving =
      2 ^ (Fintype.card (ForkCoordinate α ε m Unit) + Fintype.card ε + 1) *
        3 ^ Fintype.card (ForkCoordinate α ε m Unit) * singleChoiceCoverCount D := by
  classical
  let I := ForkCoordinate α ε m Unit
  let P := fun S : Finset (Option (I ⊕ ε) ⊕ ((I × Bool) ⊕ (α ⊕ (ε × Bool)))) =>
    (∀ i, ∃ b, (i, b) ∈ S.toRight.toLeft) ∧ singleChoiceCoreFamily D S.toRight.toRight
  calc
    _ = subsetCount P := by
      apply subsetCount_congr singleChoiceForkEquiv
      intro S
      rw [fork_edge_resolving_iff, singleChoiceFork_core_iff]
      simp [P, I, Finset.mem_toLeft, Finset.mem_toRight, Finset.mem_map_equiv, singleChoiceForkEquiv]
    _ = _ := by
      dsimp only [P]
      rw [subsetCount_landmarkAndCore D (fun S : Finset (I × Bool) => ∀ i, ∃ b, (i, b) ∈ S),
        subsetCount_hitPairs]
      simp [I]

theorem subsetCount_singleChoiceFork_mixed (D : EdgeList α ε) :
    subsetCount (mixedSystem (forkGraph D m Unit)).Resolving =
      2 ^ (Fintype.card (ForkCoordinate α ε m Unit) + Fintype.card ε + 1) * singleChoiceCoverCount D := by
  classical
  let I := ForkCoordinate α ε m Unit
  let P := fun S : Finset (Option (I ⊕ ε) ⊕ ((I × Bool) ⊕ (α ⊕ (ε × Bool)))) =>
    (∀ i b, (i, b) ∈ S.toRight.toLeft) ∧ singleChoiceCoreFamily D S.toRight.toRight
  calc
    _ = subsetCount P := by
      apply subsetCount_congr singleChoiceForkEquiv
      intro S
      rw [fork_mixed_resolving_iff, singleChoiceFork_core_iff]
      simp [P, I, Finset.mem_toLeft, Finset.mem_toRight, Finset.mem_map_equiv, singleChoiceForkEquiv]
    _ = _ := by
      dsimp only [P]
      rw [subsetCount_landmarkAndCore D (fun S : Finset (I × Bool) => ∀ i b, (i, b) ∈ S),
        subsetCount_containsPairs]
      simp [I]

private theorem singleChoiceCoverCount_normalize (D : EdgeList α ε) :
    let r := singleChoiceCopies (Fintype.card α)
    singleChoiceCoverCount (D.copies r) / 4 ^ (r * Fintype.card ε) =
      subsetCount D.IsVertexCover := by
  classical
  have h := singleChoiceCoverCount_copies_div D
  exact h.trans (by
    unfold subsetCount
    congr 1
    ext S
    simp)

set_option backward.isDefEq.respectTransparency true in
/-- Recover the vertex-cover count from one ordinary resolving-set count. -/
theorem subsetCount_singleChoiceHub_div (D : EdgeList α ε)
    (c : LandmarkCode α (ε × Fin (singleChoiceCopies (Fintype.card α))) m) :
    let r := singleChoiceCopies (Fintype.card α)
    subsetCount (vertexSystem (singleChoiceHubGraph (D.copies r) c)).Resolving /
        (2 * 3 ^ m * 4 ^ (r * Fintype.card ε)) = subsetCount D.IsVertexCover := by
  classical
  dsimp only
  rw [subsetCount_singleChoiceHub, Nat.mul_div_mul_left _ _ (by positivity)]
  exact singleChoiceCoverCount_normalize D

set_option backward.isDefEq.respectTransparency true in
/-- Recover the vertex-cover count from one edge-resolving-set count. -/
theorem subsetCount_singleChoiceFork_edge_div (D : EdgeList α ε) (m : Nat) :
    let r := singleChoiceCopies (Fintype.card α)
    let I := ForkCoordinate α (ε × Fin r) m Unit
    let K := 2 ^ (Fintype.card I + Fintype.card (ε × Fin r) + 1) * 3 ^ Fintype.card I
    subsetCount (edgeSystem (forkGraph (D.copies r) m Unit)).Resolving /
        (K * 4 ^ (r * Fintype.card ε)) = subsetCount D.IsVertexCover := by
  classical
  dsimp only
  rw [subsetCount_singleChoiceFork_edge, Nat.mul_div_mul_left _ _ (by positivity)]
  exact singleChoiceCoverCount_normalize D

set_option backward.isDefEq.respectTransparency true in
/-- Recover the vertex-cover count from one mixed-resolving-set count. -/
theorem subsetCount_singleChoiceFork_mixed_div (D : EdgeList α ε) (m : Nat) :
    let r := singleChoiceCopies (Fintype.card α)
    let I := ForkCoordinate α (ε × Fin r) m Unit
    let K := 2 ^ (Fintype.card I + Fintype.card (ε × Fin r) + 1)
    subsetCount (mixedSystem (forkGraph (D.copies r) m Unit)).Resolving /
        (K * 4 ^ (r * Fintype.card ε)) = subsetCount D.IsVertexCover := by
  classical
  dsimp only
  rw [subsetCount_singleChoiceFork_mixed, Nat.mul_div_mul_left _ _ (by positivity)]
  exact singleChoiceCoverCount_normalize D

end ProbMetricDimProof.Hardness
