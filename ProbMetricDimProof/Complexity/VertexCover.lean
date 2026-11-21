import ProbMetricDimProof.Complexity.GadgetGraph

/-!
# Repeated edges and low-level cover-constraint solutions

Repeating every edge `r` times makes an uncovered edge expensive: all `r` of its copies must then
be chosen as edge coupons. Below level `r`, a solution of the repeated cover constraint therefore
has a vertex cover as its vertex part. If moreover no cover is smaller than the level, the solutions
are exactly the vertex covers of that size, with no edge coupons at all.
-/

namespace ProbMetricDimProof.Hardness

variable {α ε : Type*} [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε]

namespace EdgeList

/-- Every edge repeated `r` times. -/
def copies (D : EdgeList α ε) (r : Nat) : EdgeList α (ε × Fin r) where
  src p := D.src p.1
  dst p := D.dst p.1
  src_ne_dst p := D.src_ne_dst p.1

instance (D : EdgeList α ε) : DecidablePred D.IsVertexCover := fun X => by
  unfold IsVertexCover
  infer_instance

end EdgeList

variable (D : EdgeList α ε)

/-- Below the edge multiplicity `r`, a solution of the repeated-edge constraint must already
cover every edge by its vertex part. If no cover is smaller than `k`, the level-`k` solutions
are exactly the vertex covers of size `k`, with no edge coupons. -/
theorem resolvingCount_coverConstraint_copies {r k : Nat} (hk : k < r)
    (hmin : ∀ X : Finset α, D.IsVertexCover X → k ≤ X.card) :
    resolvingCount (α ⊕ (ε × Fin r)) (coverConstraint (D.copies r)) k =
      ((Finset.univ : Finset (Finset α)).filter fun X => D.IsVertexCover X ∧ X.card = k).card := by
  have hsplit (U : Finset (α ⊕ (ε × Fin r))) (hU : coverConstraint (D.copies r) U)
      (hcard : U.card = k) : D.IsVertexCover U.toLeft ∧ U.toLeft.card = k ∧ U.toRight = ∅ := by
    have hcover : D.IsVertexCover U.toLeft := by
      intro g
      by_contra hg
      push Not at hg
      have hsub : (Finset.univ : Finset (Fin r)).image (fun i => (g, i)) ⊆ U.toRight := by
        intro p hp
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
        rcases hU (g, i) with h | h | h
        · exact Finset.mem_toRight.mpr h
        · exact absurd (Finset.mem_toLeft.mpr h) hg.1
        · exact absurd (Finset.mem_toLeft.mpr h) hg.2
      have himage := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj h).2), Finset.card_univ,
        Fintype.card_fin] at himage
      have := Finset.card_toLeft_add_card_toRight (u := U)
      omega
    have hsum := Finset.card_toLeft_add_card_toRight (u := U)
    have hle := hmin _ hcover
    exact ⟨hcover, by omega, Finset.card_eq_zero.mp (by omega)⟩
  unfold resolvingCount
  apply Finset.card_nbij' (fun U => U.toLeft) (fun X => X.disjSum ∅)
  · intro U hU
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hU
    obtain ⟨hc, hk', -⟩ := hsplit U hU.2 hU.1.2
    simp [hc, hk']
  · intro X hX
    rw [Finset.mem_coe, Finset.mem_filter] at hX
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.card_disjSum,
      Finset.card_empty, hX.2.2]
    refine ⟨⟨Finset.subset_univ _, rfl⟩, fun p => ?_⟩
    rcases hX.2.1 p.1 with h | h
    · exact Or.inr (Or.inl (Finset.inl_mem_disjSum.mpr h))
    · exact Or.inr (Or.inr (Finset.inl_mem_disjSum.mpr h))
  · intro U hU
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hU
    obtain ⟨-, -, hright⟩ := hsplit U hU.2 hU.1.2
    change U.toLeft.disjSum ∅ = U
    rw [← hright, Finset.toLeft_disjSum_toRight]
  · intro X _
    exact Finset.toLeft_disjSum

end ProbMetricDimProof.Hardness
