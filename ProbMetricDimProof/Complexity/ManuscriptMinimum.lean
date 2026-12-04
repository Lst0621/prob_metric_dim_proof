import ProbMetricDimProof.Complexity.UnifiedEncoding
import ProbMetricDimProof.Complexity.SingleChoiceFamily
import ProbMetricDimProof.Complexity.MinimumReduction
import ProbMetricDimProof.Complexity.PermutationMembership

set_option backward.isDefEq.respectTransparency false

/-! Section 7.4. Two test copies rule out uncovered edges at the minimum size. -/

namespace ProbMetricDimProof.Hardness.Unified

open Cslib.Complexity Turing.MultiTapeTM
open ProbMetricDimProof.Counting ProbMetricDimProof.Graph
open scoped CoverInput
attribute [local instance] Classical.propDecidable

section MinimumProducts

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

private theorem resolvingCount_sum_min (C : Finset V → Prop) (D : Finset W → Prop) {k l : ℕ}
    (hC : ∀ S, C S → k ≤ S.card) (hD : ∀ S, D S → l ≤ S.card) :
    resolvingCount (V ⊕ W) (fun S => C S.toLeft ∧ D S.toRight) (k + l) =
      resolvingCount V C k * resolvingCount W D l := by
  rw [resolvingCount_eq_card_sizedFamily, resolvingCount_eq_card_sizedFamily,
    resolvingCount_eq_card_sizedFamily, ← Fintype.card_prod]
  apply Fintype.card_congr
  refine
    { toFun := fun ⟨S, ⟨hL, hR⟩, hcard⟩ => by
        have hS := Finset.card_toLeft_add_card_toRight (u := S)
        have hl := hC _ hL
        have hr := hD _ hR
        exact ⟨⟨S.toLeft, hL, by omega⟩, ⟨S.toRight, hR, by omega⟩⟩
      invFun := fun ⟨⟨Y, hY, hk⟩, ⟨Z, hZ, hl⟩⟩ =>
        ⟨Y.disjSum Z, by simpa only [Finset.toLeft_disjSum, Finset.toRight_disjSum] using And.intro hY hZ,
          by simp [hk, hl]⟩
      left_inv := fun S => Subtype.ext (Finset.toLeft_disjSum_toRight (u := S.val))
      right_inv := by
        rintro ⟨⟨Y, hY, hk⟩, ⟨Z, hZ, hl⟩⟩
        exact Prod.ext (Subtype.ext Finset.toLeft_disjSum) (Subtype.ext Finset.toRight_disjSum) }

private theorem resolvingCount_singleton (T : Finset V) :
    resolvingCount V (fun S => S = T) T.card = 1 := by
  rw [resolvingCount_eq_card_sizedFamily, Fintype.card_subtype]
  have he : (Finset.univ.filter fun S : Finset V => S = T ∧ S.card = T.card) = {T} := by
    ext S
    simp +contextual
  simp [he]

private theorem leaf_card_ge (notion : PdimNotion) (S : Finset (V × Bool))
    (hS : leafCondition notion S) : profileFactor notion * Fintype.card V ≤ S.card := by
  by_cases h : notion = .mixed
  · subst notion
    simp [leafCondition] at hS
    simp [hS, profileFactor, Fintype.card_prod, Nat.mul_comm]
  · have hs : cloneSupport S = Finset.univ := by simpa [leafCondition, h] using hS
    have hle := card_blocksHit_le (fun v : V × Bool => some v.1) S
    rw [clone_blocks, hs, Finset.card_univ] at hle
    cases notion <;> simp_all [profileFactor]

private theorem leaf_min_count (notion : PdimNotion) :
    resolvingCount (V × Bool) (leafCondition notion) (profileFactor notion * Fintype.card V) =
      (if notion = .mixed then 1 else 2) ^ Fintype.card V := by
  by_cases h : notion = .mixed
  · subst notion
    have hc : (Finset.univ : Finset (V × Bool)).card = 2 * Fintype.card V := by
      simp [Fintype.card_prod, Nat.mul_comm]
    simp only [ite_true, one_pow, profileFactor]
    rw [← hc]
    exact (resolvingCount_congr (fun S => by simp [leafCondition]) _).trans (resolvingCount_singleton _)
  · have hcount := resolvingCount_min_blocks (fun v : V × Bool => some v.1)
      (fun T : Finset V => T = Finset.univ) 2 (Fintype.card V) clone_block_size
      (fun T hT => by simp [hT])
    have hc := resolvingCount_singleton (Finset.univ : Finset V)
    rw [Finset.card_univ] at hc
    rw [hc, mul_one] at hcount
    simp_rw [clone_blocks] at hcount
    have hcongr := resolvingCount_congr (V := V × Bool)
      (A := leafCondition notion) (B := fun S => cloneSupport S = Finset.univ)
      (fun S => by simp [leafCondition, h]) (Fintype.card V)
    cases notion <;> simp_all [profileFactor]

end MinimumProducts

section TwoTests

variable {α ε : Type*} [Fintype α] [Fintype ε] [DecidableEq α] [DecidableEq ε]

private def uncovered (D : EdgeList α ε) (Y : Finset α) : Finset ε :=
  Finset.univ.filter fun g => D.src g ∉ Y ∧ D.dst g ∉ Y

omit [Fintype α] [DecidableEq ε] in
private theorem cover_of_uncovered_empty (D : EdgeList α ε) (Y : Finset α)
    (h : uncovered D Y = ∅) : D.IsVertexCover Y := by
  intro g
  by_contra! hg
  have hm : g ∈ uncovered D Y := by simp [uncovered, hg]
  simp [h] at hm

omit [Fintype α] in
private theorem twoTestLower (D : EdgeList α ε) {k : ℕ}
    (hk : ∀ Y, D.IsVertexCover Y → k ≤ Y.card) (S : Finset (TestVertex α (ε × Fin 2)))
    (hS : testCondition (D.copies 2) S) :
    k + (uncovered D S.toLeft).card ≤ S.card := by
  let Y := S.toLeft
  let U := uncovered D Y
  have hcover : D.IsVertexCover (Y ∪ U.image D.src) := by
    intro g
    by_cases hY : D.src g ∈ Y ∨ D.dst g ∈ Y
    · exact hY.imp (fun h => Finset.mem_union_left _ h) (fun h => Finset.mem_union_left _ h)
    · have hg : g ∈ U := by simpa [U, uncovered] using not_or.mp hY
      exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg))
  have hY : k ≤ Y.card + U.card := (hk _ hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  have hsub : U ×ˢ (Finset.univ : Finset (Fin 2)) ⊆ cloneSupport S.toRight := by
    rintro ⟨g, i⟩ hgi
    have hno := (Finset.mem_filter.mp (Finset.mem_product.mp hgi).1).2
    rcases hS (g, i) with h | h | h
    · exact h
    · exact (hno.1 h).elim
    · exact (hno.2 h).elim
  have htests := (Finset.card_le_card hsub).trans
    (Finset.card_image_le : (cloneSupport S.toRight).card ≤ _)
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at htests
  have hc := Finset.card_toLeft_add_card_toRight (u := S)
  change k ≤ S.toLeft.card + U.card at hY
  change k + U.card ≤ S.card
  omega

omit [Fintype α] in
private theorem twoTestMin_iff (D : EdgeList α ε) {k : ℕ}
    (hk : ∀ Y, D.IsVertexCover Y → k ≤ Y.card) (S : Finset (TestVertex α (ε × Fin 2))) :
    testCondition (D.copies 2) S ∧ S.card = k ↔
      (D.IsVertexCover S.toLeft ∧ S.toLeft.card = k) ∧ S.toRight = ∅ := by
  constructor
  · rintro ⟨h, hcard⟩
    have hmin := twoTestLower D hk S h
    have he : uncovered D S.toLeft = ∅ := Finset.card_eq_zero.mp (by omega)
    have hcov := cover_of_uncovered_empty D _ he
    have hY := hk _ hcov
    have hc := Finset.card_toLeft_add_card_toRight (u := S)
    exact ⟨⟨hcov, by omega⟩, Finset.card_eq_zero.mp (by omega)⟩
  · rintro ⟨⟨hcov, hcard⟩, htest⟩
    refine ⟨fun g => Or.inr (hcov g.1), ?_⟩
    rw [← Finset.card_toLeft_add_card_toRight (u := S), hcard, htest]
    simp

theorem twoTestMin_count (D : EdgeList α ε) {k : ℕ}
    (hk : ∀ Y, D.IsVertexCover Y → k ≤ Y.card) :
    resolvingCount (TestVertex α (ε × Fin 2)) (testCondition (D.copies 2)) k =
      ((Finset.univ : Finset (Finset α)).filter fun S => D.IsVertexCover S ∧ S.card = k).card := by
  rw [resolvingCount_eq_card_sizedFamily, ← Fintype.card_subtype]
  apply Fintype.card_congr
  refine
    { toFun := fun S => ⟨S.val.toLeft, ((twoTestMin_iff D hk _).mp S.property).1⟩
      invFun := fun S => ⟨S.val.disjSum ∅, (twoTestMin_iff D hk _).mpr (by
        simp only [Finset.toLeft_disjSum, Finset.toRight_disjSum, and_true]
        exact S.property)⟩
      left_inv := ?_
      right_inv := fun _ => Subtype.ext Finset.toLeft_disjSum }
  intro S
  apply Subtype.ext
  change S.val.toLeft.disjSum ∅ = S.val
  rw [← ((twoTestMin_iff D hk _).mp S.property).2, Finset.toLeft_disjSum_toRight]

theorem twoTestGraphLower (notion : PdimNotion) (D : EdgeList α ε) {m k : ℕ}
    (hk : ∀ Y, D.IsVertexCover Y → k ≤ Y.card) (S : Finset (Vertex α (ε × Fin 2) m))
    (hS : resolves notion (Source.ofEdgeList (D.copies 2)) S) :
    profileFactor notion * Fintype.card (Centre α (ε × Fin 2) m) + k ≤ S.card := by
  let T := S.map singleLayout.toEmbedding
  have hT := (single_resolves_iff notion _ S).mp hS
  have hl := leaf_card_ge notion T.toRight.toLeft hT.1
  have ht := twoTestLower D hk T.toRight.toRight hT.2
  have h1 := Finset.card_toLeft_add_card_toRight (u := T)
  have h2 := Finset.card_toLeft_add_card_toRight (u := T.toRight)
  have h3 : T.card = S.card := Finset.card_map _
  omega

/-- A cover and the required leaves attain the bound in Section 7.4. -/
theorem twoTestGraph_attains (notion : PdimNotion) (D : EdgeList α ε) {m : ℕ}
    (Y : Finset α) (hY : D.IsVertexCover Y) :
    ∃ S : Finset (Vertex α (ε × Fin 2) m),
      resolves notion (Source.ofEdgeList (D.copies 2)) S ∧
        S.card = profileFactor notion * Fintype.card (Centre α (ε × Fin 2) m) + Y.card := by
  let C := Centre α (ε × Fin 2) m
  let e : C ↪ C × Bool := ⟨fun c => (c, false), fun _ _ h => congrArg Prod.fst h⟩
  let L : Finset (C × Bool) := if notion = .mixed then Finset.univ else Finset.univ.map e
  let T : Finset (SingleLayout α (ε × Fin 2) m) :=
    (∅ : Finset (Option C)).disjSum (L.disjSum (Y.disjSum (∅ : Finset ((ε × Fin 2) × Bool))))
  let S := T.map singleLayout.symm.toEmbedding
  have hmap : S.map singleLayout.toEmbedding = T := by
    ext x
    simp only [S, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  have hl : leafCondition notion L := by
    by_cases h : notion = .mixed
    · simp [leafCondition, L, h]
    · simp only [leafCondition, L, h, ite_false]
      ext c
      simp [mem_cloneSupport_pair, e]
  have hc : L.card = profileFactor notion * Fintype.card C := by
    cases notion <;> simp [L, profileFactor, Fintype.card_prod, Nat.mul_comm]
  refine ⟨S, ?_, ?_⟩
  · rw [single_resolves_iff, hmap]
    simp only [singleCondition, T, Finset.toLeft_disjSum, Finset.toRight_disjSum]
    exact ⟨hl, fun g => Or.inr (by simpa only [Finset.toLeft_disjSum, EdgeList.copies] using hY g.1)⟩
  · simp only [S, T, Finset.card_map, Finset.card_disjSum, Finset.card_empty, zero_add, add_zero, hc, C]

theorem twoTestGraph_count (notion : PdimNotion) (D : EdgeList α ε) {m k : ℕ}
    (hk : ∀ Y, D.IsVertexCover Y → k ≤ Y.card) :
    let c := Fintype.card (Centre α (ε × Fin 2) m)
    resolvingCount (Vertex α (ε × Fin 2) m) (resolves notion (Source.ofEdgeList (D.copies 2)))
      (profileFactor notion * c + k) =
      (if notion = .mixed then 1 else 2) ^ c *
        ((Finset.univ : Finset (Finset α)).filter fun S => D.IsVertexCover S ∧ S.card = k).card := by
  dsimp only
  rw [resolvingCount_map_equiv singleLayout _ _ (single_resolves_iff notion _)]
  rw [resolvingCount_congr (B := fun S : Finset (SingleLayout α (ε × Fin 2) m) =>
    True ∧ (leafCondition notion S.toRight.toLeft ∧ testCondition (D.copies 2) S.toRight.toRight))
      (fun S => by simp [singleCondition])]
  have htest T (hT : testCondition (D.copies 2) T) : k ≤ T.card :=
    (Nat.le_add_right k _).trans (twoTestLower D hk T hT)
  have hsum := resolvingCount_sum_min (k := 0) (l := profileFactor notion * Fintype.card (Centre α (ε × Fin 2) m) + k)
    (fun _ : Finset (Option (Centre α (ε × Fin 2) m)) => True)
    (fun S : Finset ((Centre α (ε × Fin 2) m × Bool) ⊕ TestVertex α (ε × Fin 2)) =>
      leafCondition notion S.toLeft ∧ testCondition (D.copies 2) S.toRight)
    (fun _ _ => Nat.zero_le _) (fun S hS => by
      have hcard := Finset.card_toLeft_add_card_toRight (u := S)
      have hL := leaf_card_ge notion S.toLeft hS.1
      have hR := htest S.toRight hS.2
      omega)
  simp only [Nat.zero_add] at hsum
  refine (resolvingCount_decidable_congr _ _ _ _ _ _).trans (hsum.trans ?_)
  have hp : resolvingCount (Option (Centre α (ε × Fin 2) m)) (fun _ => True) 0 = 1 := by
    apply Eq.trans _ (resolvingCount_singleton (∅ : Finset (Option (Centre α (ε × Fin 2) m))))
    rw [Finset.card_empty]
    unfold resolvingCount
    simp [Finset.filter_singleton]
  have hparts := resolvingCount_sum_min (leafCondition (C := Centre α (ε × Fin 2) m) notion)
    (testCondition (D.copies 2)) (leaf_card_ge notion) htest
  rw [leaf_min_count, twoTestMin_count D hk] at hparts
  refine (congrArg₂ (· * ·) ?_ ?_).trans (one_mul _)
  · exact (resolvingCount_decidable_congr _ _ _ _ _ _).trans hp
  · exact (resolvingCount_decidable_congr _ _ _ _ _ _).trans hparts

end TwoTests

theorem singleQuery_coefficient (notion : PdimNotion) (s : CoverInput)
    (h : validCoverInput s = true) (r j k : ℕ) :
    resolvingCoefficient notion (singleQuery s r j, k) =
      resolvingCount (Vertex (Fin s.v) (Fin s.e × Fin r) j)
        (resolves notion (Source.ofEdgeList ((edgeListOfInput s h).copies r))) k := by
  let A := singleQuery s r j
  let iso := singleQueryIso s h r j
  have hc := singleQuery_connected s h r j
  refine (resolvingCount_congr (fun S => (infinityResolving_iff_extendedSystem notion A S).symm)
    k).trans ?_
  cases notion with
  | vertex =>
    change resolvingCount _ (infinityVertexSystem (adjacencyGraph A)).Resolving k = _
    rw [infinityVertexSystem_eq hc]
    exact resolvingCount_map_equiv iso.toEquiv _ _ (vertex_resolving_iso iso) k
  | edge =>
    change resolvingCount _ (infinityEdgeSystem (adjacencyGraph A)).Resolving k = _
    rw [infinityEdgeSystem_eq hc]
    exact resolvingCount_map_equiv iso.toEquiv _ _ (edge_resolving_iso iso) k
  | mixed =>
    change resolvingCount _ (infinityMixedSystem (adjacencyGraph A)).Resolving k = _
    rw [infinityMixedSystem_eq hc]
    exact resolvingCount_map_equiv iso.toEquiv _ _ (mixed_resolving_iso iso) k

private def twoTestCentres (s : CoverInput) : ℕ :=
  manuscriptCentres (coronaInput s).v (2 * (coronaInput s).e) 0

def manuscriptMinimumQuery (notion : PdimNotion) (s : CoverInput) : List (List Bool) × ℕ :=
  (singleQuery (coronaInput s) 2 0, profileFactor notion * twoTestCentres s + s.v)

private def manuscriptMinimumFactor (notion : PdimNotion) (s : CoverInput) : ℕ :=
  (if notion = .mixed then 1 else 2) ^ twoTestCentres s

private theorem card_twoTestCentres (s : CoverInput) :
    Fintype.card (Centre (Fin (coronaInput s).v) (Fin (coronaInput s).e × Fin 2) 0) =
      twoTestCentres s := by
  simp [card_manuscriptCentres, twoTestCentres, Nat.mul_comm]

theorem manuscriptMinimum_coefficient (notion : PdimNotion) (s : CoverInput)
    (h : validCoverInput s = true) :
    resolvingCoefficient notion (manuscriptMinimumQuery notion s) =
      manuscriptMinimumFactor notion s * CoverSource.coverCount s := by
  unfold manuscriptMinimumQuery
  rw [singleQuery_coefficient _ _ (coronaInput_valid s h)]
  have hc := twoTestGraph_count (m := 0) notion (coronaList s h) (coronaCover_card_ge s h)
  rw [card_twoTestCentres, card_min_coronaCovers s h] at hc
  exact hc

theorem manuscriptMinimum_isMinimum (notion : PdimNotion) (s : CoverInput)
    (h : validCoverInput s = true) :
    IsMinimumResolvingSize notion (manuscriptMinimumQuery notion s).1
      (manuscriptMinimumQuery notion s).2 := by
  constructor
  · change 0 < resolvingCoefficient notion (manuscriptMinimumQuery notion s)
    unfold manuscriptMinimumQuery
    rw [singleQuery_coefficient _ _ (coronaInput_valid s h)]
    obtain ⟨Y, hY, hcard⟩ := coronaCover_original s h
    obtain ⟨S, hS, hsize⟩ := twoTestGraph_attains (m := 0) notion (coronaList s h) Y hY
    rw [card_twoTestCentres, hcard] at hsize
    exact Finset.card_pos.mpr ⟨S, by simp [Finset.mem_powersetCard, hS, hsize]⟩
  · intro j hj
    change resolvingCoefficient notion (singleQuery (coronaInput s) 2 0, j) = 0
    rw [singleQuery_coefficient _ _ (coronaInput_valid s h)]
    apply resolvingCount_eq_zero_of_lt_min _ hj
    intro S hS
    have hh := twoTestGraphLower notion (coronaList s h) (coronaCover_card_ge s h) S hS
    rwa [card_twoTestCentres] at hh

private theorem polyTime_manuscriptMinimumQuery (notion : PdimNotion) :
    ComputableInPolyTime (manuscriptMinimumQuery notion) CoverInput.enc coefficientEncoding := by
  unfold manuscriptMinimumQuery twoTestCentres manuscriptCentres
  cases notion <;> simp only [profileFactor] <;> fun_prop

private theorem polyTime_manuscriptMinimumFactor (notion : PdimNotion) :
    ComputableInPolyTime (manuscriptMinimumFactor notion) CoverInput.enc encNat := by
  unfold manuscriptMinimumFactor twoTestCentres manuscriptCentres
  cases notion <;> simp <;> fun_prop

private def permanentMinimumInput (notion : PdimNotion) (A : List (List Bool)) :
    List (List Bool) × ℕ := manuscriptMinimumQuery notion (CoverSource.permanentCoverInput A)

private theorem permanentMinimumInput_cert (notion : PdimNotion) (A : List (List Bool)) :
    (adjacencyGraph (permanentMinimumInput notion A).1).Connected ∧
      IsMinimumResolvingSize notion (permanentMinimumInput notion A).1 (permanentMinimumInput notion A).2 := by
  have hv : validCoverInput (CoverSource.permanentCoverInput A) = true := graphCoverInput_valid _ _
  exact ⟨singleQuery_connected _ (coronaInput_valid _ hv) _ _, manuscriptMinimum_isMinimum _ _ hv⟩

private def permanentMinimumAnswer (notion : PdimNotion) (p : List (List Bool) × ℕ) : ℕ :=
  CoverSource.permanentCoverDecode p.1
    (p.2 / manuscriptMinimumFactor notion (CoverSource.permanentCoverInput p.1))

private theorem polyTime_permanentMinimumAnswer (notion : PdimNotion) :
    ComputableInPolyTime (permanentMinimumAnswer notion) (encPair encBoolTable encNat) encNat := by
  have hA := ComputableInPolyTime.fst encBoolTable encNat
  have hD := (polyTime_manuscriptMinimumFactor notion).comp
    (CoverSource.polyTime_permanentCoverInput.comp hA)
  exact CoverSource.polyTime_permanentCoverDecode.comp
    (hA.prod (ComputableInPolyTime.binary_div' (ComputableInPolyTime.snd _ _) hD))

private theorem permanentMinimumAnswer_correct (notion : PdimNotion) (A : List (List Bool)) :
    permanentMinimumAnswer notion (A, resolvingCoefficient notion (permanentMinimumInput notion A)) =
      ZeroOnePermanent A := by
  let s := CoverSource.permanentCoverInput A
  have hv : validCoverInput s = true := graphCoverInput_valid _ _
  have hp : 0 < manuscriptMinimumFactor notion s := by cases notion <;> simp [manuscriptMinimumFactor]
  change CoverSource.permanentCoverDecode A
    (resolvingCoefficient notion (manuscriptMinimumQuery notion s) / manuscriptMinimumFactor notion s) = _
  rw [manuscriptMinimum_coefficient _ _ hv, Nat.mul_div_cancel_left _ hp, CoverSource.permanentCoverReduction_correct]

/-- The single-choice two-copy reduction queries only true minimum sizes of connected graphs. -/
theorem manuscriptCoefficient_hardAtMinimum (notion : PdimNotion)
    {α : Type} {enc : α ↪ List Bool} {f : α → ℕ} (hf : f ∈ SharpP enc) :
    ∃ (q : α → List (List Bool) × ℕ) (decode : α × ℕ → ℕ),
      ComputableInPolyTime q enc coefficientEncoding ∧
      ComputableInPolyTime decode (encPair enc encNat) encNat ∧
      ∀ a, (adjacencyGraph (q a).1).Connected ∧ IsMinimumResolvingSize notion (q a).1 (q a).2 ∧
        f a = decode (a, resolvingCoefficient notion (q a)) := by
  obtain ⟨r, post, hr, hpost, hcorrect⟩ := zeroOnePermanent_sharpPMetricComplete.2 _ _ hf
  have hq := (polyTime_manuscriptMinimumQuery notion).comp CoverSource.polyTime_permanentCoverInput
  refine ⟨permanentMinimumInput notion ∘ r, fun p => post (p.1, permanentMinimumAnswer notion
    (r p.1, p.2)), hq.comp hr, ?_, ?_⟩
  · have hfst := ComputableInPolyTime.fst enc encNat
    exact hpost.comp (hfst.prod ((polyTime_permanentMinimumAnswer notion).comp
      ((hr.comp hfst).prod (ComputableInPolyTime.snd _ _))))
  · intro a
    obtain ⟨hc, hk⟩ := permanentMinimumInput_cert notion (r a)
    refine ⟨hc, hk, ?_⟩
    change f a = post (a, permanentMinimumAnswer notion (r a,
      resolvingCoefficient notion (permanentMinimumInput notion (r a))))
    rw [permanentMinimumAnswer_correct, hcorrect]

theorem manuscriptCoefficient_sharpPMetricComplete (notion : PdimNotion) :
    SharpPMetricComplete coefficientEncoding (resolvingCoefficient notion) := by
  refine ⟨resolvingCoefficient_mem_SharpP_breadthFirst notion, fun _ _ _ hf => ?_⟩
  obtain ⟨q, decode, hq, hd, hcert⟩ := manuscriptCoefficient_hardAtMinimum notion hf
  exact ⟨q, decode, hq, hd, fun a => (hcert a).2.2⟩

theorem manuscriptBasis_sharpPMetricHard (notion : PdimNotion) :
    SharpPMetricHard adjacencyEncoding encNat (resolvingBasisCount notion) := by
  intro α enc f hf
  obtain ⟨q, decode, hq, hd, hcert⟩ := manuscriptCoefficient_hardAtMinimum notion hf
  refine ⟨fun a => (q a).1, decode, (ComputableInPolyTime.fst adjacencyEncoding encUnary).comp hq,
    hd, ?_⟩
  intro a
  rw [resolvingBasisCount_of_minimum notion _ (hcert a).2.1]
  exact (hcert a).2.2

end ProbMetricDimProof.Hardness.Unified
