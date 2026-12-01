import ProbMetricDimProof.Complexity.GadgetGraph

/-! The diameter-two hub with one choice vertex per source vertex. -/

namespace ProbMetricDimProof.Hardness

open ProbMetricDimProof.Graph

variable {α ε : Type*} {m : Nat}

/-- The hub, landmark pairs, singleton choices, and edge pairs. -/
abbrev SingleChoiceHubVertex (α ε : Type*) (m : Nat) :=
  Option ((Fin m × Bool) ⊕ (α ⊕ (ε × Bool)))

def singleChoiceHubEmbed : SingleChoiceHubVertex α ε m ↪ GadgetVertex α ε m where
  toFun
    | none => none
    | some (.inl (i, b)) => some (.inl i, b)
    | some (.inr (.inl a)) => some (.inr (.inl a), false)
    | some (.inr (.inr (g, b))) => some (.inr (.inr g), b)
  inj' := by
    rintro (_ | (⟨i, b⟩ | (a | ⟨g, b⟩))) (_ | (⟨j, t⟩ | (a' | ⟨g', t⟩))) h <;>
      simp_all

variable (D : EdgeList α ε) (c : LandmarkCode α ε m)

def singleChoiceHubGraph : SimpleGraph (SingleChoiceHubVertex α ε m) :=
  (gadgetGraph D c).comap singleChoiceHubEmbed

theorem singleChoiceHub_universal : IsUniversalVertex (singleChoiceHubGraph D c) none := by
  intro v hv
  exact gadget_hub_universal D c _ fun h => hv (singleChoiceHubEmbed.injective h)

theorem singleChoiceHub_connected : (singleChoiceHubGraph D c).Connected :=
  connected_of_universal_vertex _ (singleChoiceHub_universal D c)

theorem singleChoiceHub_dist (u v : SingleChoiceHubVertex α ε m) :
    (singleChoiceHubGraph D c).dist u v =
      (gadgetGraph D c).dist (singleChoiceHubEmbed u) (singleChoiceHubEmbed v) := by
  classical
  rw [dist_eq_of_universal _ (singleChoiceHub_universal D c), gadget_dist]
  by_cases huv : u = v <;>
    simp [singleChoiceHubEmbed.injective.eq_iff, huv, singleChoiceHubGraph, gadgetGraph_adj]

private theorem landmark_dist_eq_of_ne (i : Fin m) (v : GadgetVertex α ε m)
    (hfalse : v ≠ some (.inl i, false)) (htrue : v ≠ some (.inl i, true)) :
    (gadgetGraph D c).dist v (some (.inl i, false)) =
      (gadgetGraph D c).dist v (some (.inl i, true)) := by
  apply dist_eq_of_adj_iff _ (gadget_hub_universal D c) hfalse htrue
  rcases v with _ | ⟨(j | q), b⟩ <;> simp [gadgetAdj]

private theorem singleChoiceHub_resolving_iff_map [Fintype α] [Fintype ε]
    (S : Finset (SingleChoiceHubVertex α ε m)) :
    (vertexSystem (singleChoiceHubGraph D c)).Resolving S ↔
      (vertexSystem (gadgetGraph D c)).Resolving (S.map singleChoiceHubEmbed) := by
  constructor
  · intro hres
    have hland (i : Fin m) : ∃ b, some (.inl (i, b)) ∈ S := by
      by_contra! hnone
      obtain ⟨s, hs, hsep⟩ := hres (some (.inl (i, false))) (some (.inl (i, true))) (by simp)
      change (singleChoiceHubGraph D c).dist s _ ≠ (singleChoiceHubGraph D c).dist s _ at hsep
      rw [singleChoiceHub_dist, singleChoiceHub_dist] at hsep
      exact hsep (landmark_dist_eq_of_ne D c i _
        (fun h => hnone false (singleChoiceHubEmbed.injective (a₂ := some (.inl (i, false))) h ▸ hs))
        (fun h => hnone true (singleChoiceHubEmbed.injective (a₂ := some (.inl (i, true))) h ▸ hs)))
    choose sel hsel using hland
    intro x y hxy
    by_contra hnone
    have hall : ∀ s ∈ S.map singleChoiceHubEmbed,
        (gadgetGraph D c).dist s x = (gadgetGraph D c).dist s y := by
      intro s hs
      by_contra hd
      exact hnone ⟨s, hs, hd⟩
    rcases eq_or_gadget_twins_of_landmarks D c sel x y
        (fun i => hall _ (Finset.mem_map_of_mem _ (hsel i))) with h | ⟨g, b, rfl, rfl⟩
    · exact hxy h
    · obtain ⟨s, hs, hsep⟩ := hres (some (.inr (.inr (g, b))))
        (some (.inr (.inr (g, !b)))) (by cases b <;> simp)
      change (singleChoiceHubGraph D c).dist s _ ≠ (singleChoiceHubGraph D c).dist s _ at hsep
      rw [singleChoiceHub_dist, singleChoiceHub_dist] at hsep
      exact hsep (hall _ (Finset.mem_map_of_mem _ hs))
  · intro hres x y hxy
    obtain ⟨s, hs, hsep⟩ := hres (singleChoiceHubEmbed x) (singleChoiceHubEmbed y)
      (fun h => hxy (singleChoiceHubEmbed.injective h))
    obtain ⟨t, ht, hts⟩ := Finset.mem_map.mp hs
    refine ⟨t, ht, ?_⟩
    change (singleChoiceHubGraph D c).dist t x ≠ (singleChoiceHubGraph D c).dist t y
    rw [singleChoiceHub_dist, singleChoiceHub_dist, hts]
    exact hsep

private theorem singleChoiceHub_mem_choice_map (S : Finset (SingleChoiceHubVertex α ε m)) (a : α) :
    (∃ b, some (.inr (.inl a), b) ∈ S.map singleChoiceHubEmbed) ↔
      some (.inr (.inl a)) ∈ S := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨s, hs, he⟩ := Finset.mem_map.mp hb
    rcases s with _ | (⟨i, t⟩ | (a' | ⟨g, t⟩)) <;> simp [singleChoiceHubEmbed] at he
    exact he.1 ▸ hs
  · intro ha
    exact ⟨false, Finset.mem_map_of_mem _ ha⟩

/-- A set resolves the single-choice hub exactly when it hits all landmark pairs
and each edge pair or one of its endpoints. -/
theorem singleChoiceHub_resolving_iff [Fintype α] [Fintype ε]
    (S : Finset (SingleChoiceHubVertex α ε m)) :
    (vertexSystem (singleChoiceHubGraph D c)).Resolving S ↔
      (∀ i, ∃ b, some (.inl (i, b)) ∈ S) ∧
        ∀ g, (∃ b, some (.inr (.inr (g, b))) ∈ S) ∨
          some (.inr (.inl (D.src g))) ∈ S ∨ some (.inr (.inl (D.dst g))) ∈ S := by
  rw [singleChoiceHub_resolving_iff_map, gadget_resolving_iff_explicit]
  have hland (i : Fin m) (b : Bool) : some (.inl i, b) ∈ S.map singleChoiceHubEmbed ↔
      some (.inl (i, b)) ∈ S := Finset.mem_map' singleChoiceHubEmbed (a := some (.inl (i, b)))
  have hedge (g : ε) (b : Bool) : some (.inr (.inr g), b) ∈ S.map singleChoiceHubEmbed ↔
      some (.inr (.inr (g, b))) ∈ S :=
    Finset.mem_map' singleChoiceHubEmbed (a := some (.inr (.inr (g, b))))
  simp only [hland, hedge, singleChoiceHub_mem_choice_map]

end ProbMetricDimProof.Hardness
