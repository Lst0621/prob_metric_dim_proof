import ProbMetricDimProof.Complexity.ForkEdgeSeparation

set_option backward.isDefEq.respectTransparency true

/-! Exact edge-resolving family of the shared cover-counting gadget. -/

namespace ProbMetricDimProof.Hardness

open ProbMetricDimProof.Graph SimpleGraph
attribute [local instance] Classical.propDecidable

variable {α ε : Type*} {m : Nat} {κ : Type} (D : EdgeList α ε)

def forkCoreCovers (g : ε) : ForkVertex α ε m κ → Prop
  | some (.inr (.inl (a, _))) => a = D.src g ∨ a = D.dst g
  | some (.inr (.inr (.inl (h, _)))) => h = g
  | _ => False

section Finite

variable [Fintype α] [Fintype ε] [Fintype κ] [Nonempty κ]

theorem fork_critical_distinguishes_iff (g : ε) (s : ForkVertex α ε m κ) :
    (edgeDist (forkGraph D m κ) s (forkCoreEdgeObject D (.inl (g, false))) ≠
      edgeDist (forkGraph D m κ) s (forkCoreEdgeObject D (.inl (g, true)))) ↔
        forkCoreCovers D g s := by
  rcases s with _ | (⟨i, _ | b⟩ | s)
  · simp [forkCoreCovers, forkCoreEdgeObject, edgeDist_edgeOfAdj,
      forkCoreEdgeEnds, fork_connector_core_dist]
  · rw [fork_critical_landmark_dist, fork_critical_landmark_dist]
    simp [forkCoreCovers]
  · rw [fork_leaf_coreEdge_dist, fork_leaf_coreEdge_dist,
      fork_critical_landmark_dist, fork_critical_landmark_dist]
    simp [forkCoreCovers]
  · rcases s with ⟨a, t⟩ | ⟨h, t⟩ | h
    · change (_ ≠ _) ↔ a = D.src g ∨ a = D.dst g
      rw [fork_critical_choice_dist, fork_critical_choice_dist]
      have hn := D.src_ne_dst g
      by_cases hs : D.src g = a <;> by_cases ht : D.dst g = a <;>
        simp_all [EdgeList.endpoint]
      exact ⟨Ne.symm hs, Ne.symm ht⟩
    · change (_ ≠ _) ↔ h = g
      rw [fork_critical_arm_dist, fork_critical_arm_dist]
      by_cases hh : h = g <;> cases t <;> simp [hh]
    · rw [fork_critical_centre_dist, fork_critical_centre_dist]
      simp [forkCoreCovers]

omit [Fintype α] [Fintype ε] [Fintype κ] [Nonempty κ] in
theorem fork_critical_objects_ne (g : ε) :
    forkCoreEdgeObject (m := m) (κ := κ) D (.inl (g, false)) ≠
      forkCoreEdgeObject D (.inl (g, true)) := by
  intro h
  have hh := congrArg Subtype.val h
  simp [forkCoreEdgeObject, edgeOfAdj, forkCoreEdgeEnds, forkCoreVertex,
    forkCentre, forkArm] at hh

theorem fork_critical_separated (g : ε) (b c : Bool) (hbc : b ≠ c)
    (s : ForkVertex α ε m κ) (hs : forkCoreCovers D g s) :
    edgeDist (forkGraph D m κ) s (forkCoreEdgeObject D (.inl (g, b))) ≠
      edgeDist (forkGraph D m κ) s (forkCoreEdgeObject D (.inl (g, c))) := by
  have hh := (fork_critical_distinguishes_iff D g s).mpr hs
  cases b <;> cases c
  · exact (hbc rfl).elim
  · exact hh
  · exact Ne.symm hh
  · exact (hbc rfl).elim

theorem fork_edge_cover_necessary (S : Finset (ForkVertex α ε m κ))
    (hS : (edgeSystem (forkGraph D m κ)).Resolving S) :
    ∀ g, ∃ s ∈ S, forkCoreCovers D g s := by
  intro g
  obtain ⟨s, hs, hh⟩ := hS _ _ (fork_critical_objects_ne D g)
  exact ⟨s, hs, (fork_critical_distinguishes_iff D g s).mp hh⟩

/-- A full resolving-family characterization, including both necessity and sufficiency. -/
theorem fork_edge_resolving_iff (S : Finset (ForkVertex α ε m κ)) :
    (edgeSystem (forkGraph D m κ)).Resolving S ↔
      (∀ i, forkLeaf i false ∈ S ∨ forkLeaf i true ∈ S) ∧
        ∀ g, ∃ s ∈ S, forkCoreCovers D g s := by
  constructor
  · intro hS
    exact ⟨fork_edge_hits_leaf_pairs D S hS, fork_edge_cover_necessary D S hS⟩
  · rintro ⟨hleaves, hcover⟩
    let f : ForkCoordinate α ε m κ → Bool := fun i => if forkLeaf i false ∈ S then false else true
    have hf : ∀ i, forkLeaf i (f i) ∈ S := by
      intro i
      dsimp [f]
      split_ifs with hi
      · exact hi
      · exact (hleaves i).resolve_left hi
    intro e e' hne
    by_contra hn
    have heq : ∀ s ∈ S, edgeDist (forkGraph D m κ) s e = edgeDist (forkGraph D m κ) s e' := by
      intro s hs
      by_contra hd
      exact hn ⟨s, hs, hd⟩
    obtain ⟨l, rfl⟩ := forkLabelEdge_surjective D e
    obtain ⟨l', rfl⟩ := forkLabelEdge_surjective D e'
    have hcodes : ForkLeafCodesEq D f l l' := fun i => heq _ (hf i)
    rcases fork_edge_collision_classification D f l l' hcodes with h | ⟨g, b, c, h, h'⟩
    · exact hne h
    · have hbc : b ≠ c := by
        intro hh
        subst c
        exact hne (h.trans h'.symm)
      obtain ⟨s, hs, hsc⟩ := hcover g
      have hdist := heq s hs
      rw [h, h'] at hdist
      exact fork_critical_separated D g b c hbc s hsc hdist

end Finite

end ProbMetricDimProof.Hardness
