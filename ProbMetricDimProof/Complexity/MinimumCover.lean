import ProbMetricDimProof.Complexity.CountReduction
import ProbMetricDimProof.Complexity.CoverCountSource
import ProbMetricDimProof.Complexity.MinimumResolvingCounts

set_option backward.isDefEq.respectTransparency false

/-! One private pendant per source vertex gives a known minimum cover
size. The covers of that size are in bijection with all original covers. -/

namespace ProbMetricDimProof.Hardness

open scoped CoverInput
attribute [local instance] Classical.propDecidable

section Pendants

variable {α ε : Type*} [Fintype α] [Fintype ε] [DecidableEq α]

private def pendantProjection : α ⊕ (α × Fin 1) → α :=
  Sum.elim id Prod.fst

omit [Fintype ε] in
private theorem pendantProjection_image_univ (D : EdgeList α ε)
    (S : Finset (α ⊕ (α × Fin 1))) (hS : (pendantList D 1 1).IsVertexCover S) :
    S.image pendantProjection = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  rcases hS (.inr (x, (0 : Fin 1))) with h | h
  · exact Finset.mem_image.mpr ⟨.inl x, h, rfl⟩
  · exact Finset.mem_image.mpr ⟨.inr (x, 0), h, rfl⟩

omit [Fintype ε] in
theorem pendantCover_card_ge (D : EdgeList α ε) (S : Finset (α ⊕ (α × Fin 1)))
    (hS : (pendantList D 1 1).IsVertexCover S) : Fintype.card α ≤ S.card := by
  have h := Finset.card_image_le (f := pendantProjection) (s := S)
  rwa [pendantProjection_image_univ D S hS, Finset.card_univ] at h

private def pendantEmbedding : α ↪ α × Fin 1 :=
  ⟨fun x => (x, 0), fun _ _ h => congrArg Prod.fst h⟩

private theorem mem_mapped_pendant_compl (X : Finset α) (p : α × Fin 1) :
    p ∈ Xᶜ.map pendantEmbedding ↔ p.1 ∉ X := by
  obtain ⟨x, i⟩ := p
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [pendantEmbedding]

omit [Fintype α] [Fintype ε] [DecidableEq α] in
private theorem vertexCover_toLeft_of_pendant (D : EdgeList α ε)
    (S : Finset (α ⊕ (α × Fin 1))) (hS : (pendantList D 1 1).IsVertexCover S) :
    D.IsVertexCover S.toLeft := by
  intro g
  have h := hS (.inl (g, (0 : Fin 1)))
  simpa [pendantList, Finset.mem_toLeft] using h

theorem card_min_pendantCovers (D : EdgeList α ε) :
    ((Finset.univ : Finset (Finset (α ⊕ (α × Fin 1)))).filter fun S =>
      (pendantList D 1 1).IsVertexCover S ∧ S.card = Fintype.card α).card =
    ((Finset.univ : Finset (Finset α)).filter D.IsVertexCover).card := by
  apply Finset.card_nbij' (fun S => S.toLeft) (fun X => X.disjSum (Xᶜ.map pendantEmbedding))
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact vertexCover_toLeft_of_pendant D S hS.1
  · intro X hX
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    constructor
    · rintro (⟨g, i⟩ | p)
      · simpa [pendantList] using hX g
      · change Sum.inl p.1 ∈ X.disjSum (Xᶜ.map pendantEmbedding) ∨
          Sum.inr p ∈ X.disjSum (Xᶜ.map pendantEmbedding)
        simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, mem_mapped_pendant_compl]
        exact em _
    · rw [Finset.card_disjSum, Finset.card_map, Finset.card_compl]
      have h := Finset.card_le_univ X
      omega
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have himage : (S.image pendantProjection).card = S.card := by
      rw [pendantProjection_image_univ D S hS.1, Finset.card_univ, hS.2]
    have hinj := Finset.card_image_iff.mp himage
    have hr : S.toRight = S.toLeftᶜ.map pendantEmbedding := by
      ext p
      rw [mem_mapped_pendant_compl]
      constructor
      · intro hp hx
        have he := hinj (x₁ := Sum.inl p.1) (x₂ := Sum.inr p)
          (Finset.mem_toLeft.mp hx) (Finset.mem_toRight.mp hp) rfl
        exact Sum.inl_ne_inr he
      · intro hx
        rcases hS.1 (.inr p) with h | h
        · exact (hx (Finset.mem_toLeft.mpr h)).elim
        · exact Finset.mem_toRight.mpr h
    change S.toLeft.disjSum (S.toLeftᶜ.map pendantEmbedding) = S
    rw [← hr, Finset.toLeft_disjSum_toRight]
  · intro X _
    simp

end Pendants

section Encoded

variable (s : CoverInput) (h : validCoverInput s = true)

abbrev coronaInput (s : CoverInput) : CoverInput := pendantInput s 1 1

theorem coronaInput_valid (h : validCoverInput s = true) :
    validCoverInput (coronaInput s) = true :=
  pendantInput_valid s h 1 1

abbrev coronaList (h : validCoverInput s = true) :=
  edgeListOfInput (coronaInput s) (coronaInput_valid s h)

private theorem corona_iff_map (S : Finset (Fin (coronaInput s).v)) :
    (coronaList s h).IsVertexCover S ↔
    (pendantList (edgeListOfInput s h) 1 1).IsVertexCover
      (S.map (pendantVertexEquiv s.v 1).toEmbedding) := by
  obtain ⟨hsrc, hdst⟩ := pendantInput_endpoints s h 1 1
  constructor
  · intro hS p
    obtain ⟨g, rfl⟩ := (pendantEdgeEquiv s.v s.e 1 1).surjective p
    simpa only [hsrc, hdst, Finset.mem_map_equiv, Equiv.symm_apply_apply] using hS g
  · intro hS g
    simpa only [hsrc, hdst, Finset.mem_map_equiv, Equiv.symm_apply_apply] using
      hS (pendantEdgeEquiv s.v s.e 1 1 g)

theorem coronaCover_card_ge (S : Finset (Fin (coronaInput s).v))
    (hS : (coronaList s h).IsVertexCover S) : s.v ≤ S.card := by
  simpa only [Fintype.card_fin, Finset.card_map] using
    pendantCover_card_ge _ _ ((corona_iff_map s h S).mp hS)

/-- Taking every original vertex gives a cover of the corona at the lower bound. -/
theorem coronaCover_original :
    ∃ Y : Finset (Fin (coronaInput s).v), (coronaList s h).IsVertexCover Y ∧ Y.card = s.v := by
  let X := (Finset.univ : Finset (Fin s.v)).disjSum (∅ : Finset (Fin s.v × Fin 1))
  let e := pendantVertexEquiv s.v 1
  refine ⟨X.map e.symm.toEmbedding, (corona_iff_map s h _).mpr ?_, ?_⟩
  · have hmap : (X.map e.symm.toEmbedding).map e.toEmbedding = X := by
      ext x
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [hmap]
    rintro (⟨g, i⟩ | ⟨x, i⟩)
    · exact Or.inl (by simp [X, pendantList])
    · exact Or.inl (by simp [X, pendantList])
  · simp [X]

theorem card_min_coronaCovers :
    ((Finset.univ : Finset (Finset (Fin (coronaInput s).v))).filter
      fun S => (coronaList s h).IsVertexCover S ∧ S.card = s.v).card =
      CoverSource.coverCount s := by
  have hc := card_filter_finset_equiv (pendantVertexEquiv s.v 1)
    (fun S => (coronaList s h).IsVertexCover S ∧ S.card = s.v)
    (fun S => (pendantList (edgeListOfInput s h) 1 1).IsVertexCover S ∧ S.card = s.v)
    (fun S => by simp only [Finset.card_map, corona_iff_map])
  refine hc.trans ?_
  rw [CoverSource.coverCount_eq s h]
  simpa only [Fintype.card_fin] using card_min_pendantCovers (edgeListOfInput s h)

/-- An uncovered edge requires more test coupons than the minimum cover size. -/
def minimumCopies (s : CoverInput) : Nat := s.v + 1

theorem min_coronaConstraint_count :
    resolvingCount (Fin (coronaInput s).v ⊕ (Fin (coronaInput s).e × Fin (minimumCopies s)))
      (coverConstraint ((coronaList s h).copies (minimumCopies s))) s.v =
      CoverSource.coverCount s := by
  rw [resolvingCount_coverConstraint_copies _ (by simp [minimumCopies]) (coronaCover_card_ge s h),
    card_min_coronaCovers]

theorem min_coronaConstraint_card_ge (S :
    Finset (Fin (coronaInput s).v ⊕ (Fin (coronaInput s).e × Fin (minimumCopies s))))
    (hS : coverConstraint ((coronaList s h).copies (minimumCopies s)) S) : s.v ≤ S.card := by
  by_contra hlt
  have hpos := resolvingCount_pos_of_mem _ S hS
  rw [resolvingCount_coverConstraint_copies _ (by unfold minimumCopies; omega)
    (fun X hX => by have := coronaCover_card_ge s h X hX; omega)] at hpos
  obtain ⟨T, hT⟩ := Finset.card_pos.mp hpos
  obtain ⟨hcover, hcard⟩ := (Finset.mem_filter.mp hT).2
  have := coronaCover_card_ge s h T hcover
  omega

theorem coverCount_pos (h : validCoverInput s = true) : 0 < CoverSource.coverCount s := by
  rw [CoverSource.coverCount_eq s h]
  exact Finset.card_pos.mpr ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun _ => Or.inl (Finset.mem_univ _)⟩⟩

end Encoded

end ProbMetricDimProof.Hardness
