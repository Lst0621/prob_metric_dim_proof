import ProbMetricDimProof.Complexity.MinimumCover
import ProbMetricDimProof.Complexity.UnifiedEncoding
import ProbMetricDimProof.Complexity.CoefficientReduction
import ProbMetricDimProof.Complexity.UnifiedProfile

set_option backward.isDefEq.respectTransparency false

/-! The shared gadget evaluated at its first feasible size gives a reduction
to counting minimum vertex, edge, or mixed resolving sets. -/

namespace ProbMetricDimProof.Hardness.Unified

open Cslib.Complexity Turing.MultiTapeTM
open ProbMetricDimProof.Counting ProbMetricDimProof.Graph
open scoped CoverInput
attribute [local instance] Classical.propDecidable

section Profile

variable {α ε : Type*} {m : Nat} [Fintype α] [Fintype ε]

private theorem clone_blocks {Q : Type*} [Fintype Q] [DecidableEq Q]
    (S : Finset (Q × Bool)) : blocksHit (fun v => some v.1) S = cloneSupport S := by
  ext q
  simp [mem_blocksHit, cloneSupport, Finset.mem_image, eq_comm]

private theorem clone_block_size {Q : Type*} [Fintype Q] [DecidableEq Q] (q : Q) :
    Fintype.card {v : Q × Bool // some v.1 = some q} = 2 := by
  rw [Fintype.card_subtype]
  have hf : (Finset.univ.filter fun v : Q × Bool => some v.1 = some q) =
      {(q, false), (q, true)} := by
    ext ⟨r, b⟩
    cases b <;> simp
  rw [hf, Finset.card_pair (by simp)]

private theorem card_ge_of_required_blocks {V Q : Type*} [Fintype Q] [DecidableEq Q]
    [DecidableEq V] {ℓ k : Nat} (π : V → Option (Fin ℓ ⊕ Q)) (C : Finset Q → Prop)
    (hk : ∀ T, C T → k ≤ T.card) (S : Finset V)
    (hS : requireLeft ℓ C (blocksHit π S)) : ℓ + k ≤ S.card := by
  have hlow := hk _ hS.2
  have hcard := card_blocksHit_le π S
  rw [card_eq_of_requireLeft hS] at hcard
  omega

private theorem count_required_blocks {V Q : Type*} [Fintype V] [DecidableEq V]
    [Fintype Q] [DecidableEq Q] {ℓ k b : Nat} (π : V → Option (Fin ℓ ⊕ Q))
    (C : Finset Q → Prop) [DecidablePred C]
    (hf : ∀ p, Fintype.card {v // π v = some p} = b)
    (hk : ∀ T, C T → k ≤ T.card) :
    resolvingCount V (fun S => requireLeft ℓ C (blocksHit π S)) (ℓ + k) =
      b ^ (ℓ + k) * resolvingCount Q C k := by
  rw [resolvingCount_min_blocks _ _ b _ hf (fun T hT => by
    rw [card_eq_of_requireLeft hT]
    exact Nat.add_le_add_left (hk _ hT.2) ℓ)]
  rw [resolvingCount_requireLeft, ite_eq_left (by omega), Nat.add_sub_cancel_left]

private theorem mixed_free_card_ge (D : EdgeList α ε) {k : Nat}
    (hk : ∀ T, coverConstraint D T → k ≤ T.card)
    (S : Finset ((α ⊕ ε) × Bool)) (hS : forkMixedFreeFamily D S) : k ≤ S.card := by
  have hc := card_blocksHit_le (fun v : (α ⊕ ε) × Bool => some v.1) S
  rw [clone_blocks] at hc
  exact (hk _ hS).trans hc

private theorem mixed_free_count (D : EdgeList α ε) {k : Nat}
    (hk : ∀ T, coverConstraint D T → k ≤ T.card) :
    resolvingCount ((α ⊕ ε) × Bool) (forkMixedFreeFamily D) k =
      2 ^ k * resolvingCount (α ⊕ ε) (coverConstraint D) k := by
  refine (resolvingCount_congr (fun S => ?_) k).trans
    (resolvingCount_min_blocks (fun v : (α ⊕ ε) × Bool => some v.1)
      (coverConstraint D) 2 k clone_block_size hk)
  rw [clone_blocks]
  rfl

private def minimumExponent (notion : PdimNotion) (ℓ k : Nat) : Nat :=
  if notion = .mixed then k else ℓ + k

theorem resolves_card_ge (notion : PdimNotion) (D : EdgeList α ε) {k : Nat}
    (hk : ∀ T, coverConstraint D T → k ≤ T.card) (S : Finset (PairedVertex α ε m))
    (hS : resolves notion (Source.paired D) S) :
    profileFactor notion * Fintype.card (PairedCentre α ε m) + k ≤ S.card := by
  by_cases hn : notion = .mixed
  · subst notion
    have h := card_ge_of_required_blocks mixedCouponOf _ (mixed_free_card_ge D hk) S
      ((mixed_resolves D S).mp hS)
    simpa [profileFactor, Fintype.card_prod, Nat.mul_comm] using h
  · have h := card_ge_of_required_blocks pairOf _ hk S ((plain_resolves notion hn D S).mp hS)
    cases notion <;> simp_all [profileFactor]

theorem resolvingCount_min_resolves (notion : PdimNotion) (D : EdgeList α ε) {k : Nat}
    (hk : ∀ T, coverConstraint D T → k ≤ T.card) :
    resolvingCount (PairedVertex α ε m) (resolves notion (Source.paired D))
      (profileFactor notion * Fintype.card (PairedCentre α ε m) + k) =
      2 ^ minimumExponent notion (Fintype.card (PairedCentre α ε m)) k *
        resolvingCount (α ⊕ ε) (coverConstraint D) k := by
  by_cases hn : notion = .mixed
  · subst notion
    have hf (p : MixedCoupon α ε m) : Fintype.card {v // mixedCouponOf v = some p} = 1 := by
      rw [Fintype.card_subtype]
      exact mixedCoupon_fiber p
    have hcount := count_required_blocks mixedCouponOf _ hf (mixed_free_card_ge D hk)
    have h := (resolvingCount_congr (mixed_resolves (m := m) D) _).trans
      hcount
    rw [mixed_free_count D hk] at h
    simpa [minimumExponent, profileFactor, Fintype.card_prod, Nat.mul_comm] using h
  · have hf (p : PairCoupon α ε m) : Fintype.card {v // pairOf v = some p} = 2 := by
      rw [Fintype.card_subtype]
      exact pairOf_fiber p
    have hcount := count_required_blocks pairOf _ hf hk
    have h := (resolvingCount_congr (plain_resolves (m := m) notion hn D) _).trans hcount
    cases notion <;> simp_all [minimumExponent, profileFactor]

end Profile

end ProbMetricDimProof.Hardness.Unified

namespace ProbMetricDimProof.Counting

open Graph
attribute [local instance] Classical.propDecidable

/-- Size `k` is feasible and every smaller size is infeasible. -/
def IsMinimumResolvingSize (notion : PdimNotion) (A : List (List Bool)) (k : Nat) : Prop :=
  0 < resolvingCoefficient notion (A, k) ∧
    ∀ j < k, resolvingCoefficient notion (A, j) = 0

private theorem exists_pos_coefficient (notion : PdimNotion) (A : List (List Bool)) :
    ∃ k, 0 < resolvingCoefficient notion (A, k) := by
  have hfull : (extendedSystem notion A).Resolving Finset.univ := by
    cases notion
    · exact full_extendedVertex_resolving _
    · exact full_extendedEdge_resolving _
    · exact full_extendedMixed_resolving _
  refine ⟨(Finset.univ : Finset (Fin A.length)).card, ?_⟩
  unfold resolvingCoefficient
  exact resolvingCount_pos_of_mem (extendedSystem notion A).Resolving Finset.univ hfull

/-- The graph-only count of minimum resolving sets, using extended distances. -/
noncomputable def resolvingBasisCount (notion : PdimNotion) (A : List (List Bool)) : Nat :=
  resolvingCoefficient notion (A, Nat.find (exists_pos_coefficient notion A))

theorem resolvingBasisCount_of_minimum (notion : PdimNotion) (A : List (List Bool))
    {k : Nat} (hk : IsMinimumResolvingSize notion A k) :
    resolvingBasisCount notion A = resolvingCoefficient notion (A, k) := by
  have hlo := Nat.find_min' (exists_pos_coefficient notion A) hk.1
  have hhi : k ≤ Nat.find (exists_pos_coefficient notion A) := by
    by_contra! h
    have hp := Nat.find_spec (exists_pos_coefficient notion A)
    rw [hk.2 _ h] at hp
    exact (Nat.lt_irrefl _) hp
  unfold resolvingBasisCount
  rw [Nat.le_antisymm hlo hhi]

theorem resolvingBasisCount_le_total (notion : PdimNotion) (A : List (List Bool)) :
    resolvingBasisCount notion A ≤ resolvingSetCount notion A := by
  unfold resolvingBasisCount resolvingCoefficient resolvingCount resolvingSetCount resolvingSetTotal
  exact Finset.card_le_card fun _ hS => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2⟩

end ProbMetricDimProof.Counting

namespace ProbMetricDimProof.Hardness.Unified

open Cslib.Complexity Turing.MultiTapeTM
open ProbMetricDimProof.Counting ProbMetricDimProof.Graph
open scoped CoverInput
attribute [local instance] Classical.propDecidable

private theorem resolvingCount_map_equiv {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) (C : Finset V → Prop) (D : Finset W → Prop)
    (h : ∀ S, C S ↔ D (S.map e.toEmbedding)) (k : Nat) :
    resolvingCount V C k = resolvingCount W D k := by
  rw [resolvingCount_eq_card_sizedFamily, resolvingCount_eq_card_sizedFamily,
    Fintype.card_subtype, Fintype.card_subtype]
  exact card_filter_finset_equiv e _ _ (fun S => by simp [h S, Finset.card_map])

private theorem query_coefficient (notion : PdimNotion) (s : CoverInput)
    (h : validCoverInput s = true) (r k : Nat) :
    resolvingCoefficient notion (query s r 0, k) =
      resolvingCount (PairedVertex (Fin s.v) (Fin s.e × Fin r) 0)
        (resolves notion (Source.paired ((edgeListOfInput s h).copies r))) k := by
  rw [query_eq s h]
  let D := edgeListOfInput s h
  let A := adjacencyTable (forkQueryParameters D r 0)
  let iso := queryIso D r 0
  have hc : (adjacencyGraph A).Connected :=
    iso.connected_iff.mpr (connected (Source.paired (D.copies r)))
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

private def minimumCentres (s : CoverInput) : Nat :=
  centreCount (coronaInput s).v ((coronaInput s).e * minimumCopies s) 0

def minimumQuerySize (notion : PdimNotion) (s : CoverInput) : Nat :=
  profileFactor notion * minimumCentres s + s.v

def minimumQueryDivisor (notion : PdimNotion) (s : CoverInput) : Nat :=
  2 ^ minimumExponent notion (minimumCentres s) s.v

def minimumQuery (notion : PdimNotion) (s : CoverInput) : List (List Bool) × Nat :=
  (query (coronaInput s) (minimumCopies s) 0, minimumQuerySize notion s)

theorem minimumQuery_connected (notion : PdimNotion) (s : CoverInput)
    (h : validCoverInput s = true) : (adjacencyGraph (minimumQuery notion s).1).Connected :=
  query_connected _ (coronaInput_valid s h) _ _

private theorem card_minimumCentres (s : CoverInput) :
    Fintype.card (PairedCentre (Fin (coronaInput s).v)
      (Fin (coronaInput s).e × Fin (minimumCopies s)) 0) = minimumCentres s := by
  simp [card_paired_centre, minimumCentres]

private theorem resolvingCount_decidable_congr {V : Type*} [Fintype V]
    (C : Finset V → Prop) (k : Nat) (d₁ d₂ : DecidableEq V) (p₁ p₂ : DecidablePred C) :
    @resolvingCount V _ d₁ C p₁ k = @resolvingCount V _ d₂ C p₂ k := by
  rw [Subsingleton.elim d₁ d₂, Subsingleton.elim p₁ p₂]

theorem minimumQuery_coefficient (notion : PdimNotion) (s : CoverInput)
    (h : validCoverInput s = true) :
    resolvingCoefficient notion (minimumQuery notion s) =
      minimumQueryDivisor notion s * CoverSource.coverCount s := by
  unfold minimumQuery
  rw [query_coefficient _ _ (coronaInput_valid s h)]
  have hc := resolvingCount_min_resolves (m := 0) notion _
    (min_coronaConstraint_card_ge s h)
  rw [card_minimumCentres] at hc
  refine hc.trans (congrArg (fun n => minimumQueryDivisor notion s * n) ?_)
  exact (resolvingCount_decidable_congr _ _ _ _ _ _).trans (min_coronaConstraint_count s h)

theorem minimumQuery_isMinimum (notion : PdimNotion) (s : CoverInput)
    (h : validCoverInput s = true) :
    IsMinimumResolvingSize notion (minimumQuery notion s).1 (minimumQuery notion s).2 := by
  constructor
  · change 0 < resolvingCoefficient notion (minimumQuery notion s)
    rw [minimumQuery_coefficient notion s h]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (coverCount_pos s h)
  · intro j hj
    change resolvingCoefficient notion (query (coronaInput s) (minimumCopies s) 0, j) = 0
    rw [query_coefficient _ _ (coronaInput_valid s h)]
    apply resolvingCount_eq_zero_of_lt_min _ hj
    intro S hS
    have hc := resolves_card_ge notion _ (min_coronaConstraint_card_ge s h) S hS
    rwa [card_minimumCentres] at hc

private theorem polyTime_minimumQuery (notion : PdimNotion) :
    ComputableInPolyTime (minimumQuery notion) CoverInput.enc coefficientEncoding := by
  apply ComputableInPolyTime.prod
  · exact polyTime_query.comp
      (g := fun s => (coronaInput s, (minimumCopies s, 0))) (by
        unfold coronaInput minimumCopies
        fun_prop)
  · unfold minimumQuerySize minimumCentres centreCount minimumCopies
    cases notion <;> simp only [profileFactor] <;> fun_prop

private theorem polyTime_minimumQueryDivisor (notion : PdimNotion) :
    ComputableInPolyTime (minimumQueryDivisor notion) CoverInput.enc encNat := by
  unfold minimumQueryDivisor
  apply ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 2)
  cases notion <;>
    simp [minimumExponent, minimumCentres, centreCount, minimumCopies] <;> fun_prop

/-- The sole coefficient query of the permanent reduction. -/
def permanentMinimumQuery (notion : PdimNotion) (A : List (List Bool)) :
    List (List Bool) × Nat :=
  minimumQuery notion (CoverSource.permanentCoverInput A)

private theorem permanentCoverInput_valid (A : List (List Bool)) :
    validCoverInput (CoverSource.permanentCoverInput A) = true :=
  graphCoverInput_valid _ _

theorem permanentMinimumQuery_promise (notion : PdimNotion) (A : List (List Bool)) :
    (adjacencyGraph (permanentMinimumQuery notion A).1).Connected ∧
    IsMinimumResolvingSize notion (permanentMinimumQuery notion A).1
      (permanentMinimumQuery notion A).2 :=
  ⟨minimumQuery_connected _ _ (permanentCoverInput_valid A),
    minimumQuery_isMinimum _ _ (permanentCoverInput_valid A)⟩

private def permanentMinimumDecode (notion : PdimNotion) (p : List (List Bool) × Nat) : Nat :=
  CoverSource.permanentCoverDecode p.1
    (p.2 / minimumQueryDivisor notion (CoverSource.permanentCoverInput p.1))

private theorem polyTime_permanentMinimumQuery (notion : PdimNotion) :
    ComputableInPolyTime (permanentMinimumQuery notion) encBoolTable coefficientEncoding :=
  (polyTime_minimumQuery notion).comp CoverSource.polyTime_permanentCoverInput

private theorem polyTime_permanentMinimumDecode (notion : PdimNotion) :
    ComputableInPolyTime (permanentMinimumDecode notion) (encPair encBoolTable encNat) encNat := by
  have hA := ComputableInPolyTime.fst encBoolTable encNat
  have hs := CoverSource.polyTime_permanentCoverInput.comp hA
  have hd := (polyTime_minimumQueryDivisor notion).comp hs
  exact CoverSource.polyTime_permanentCoverDecode.comp
    (hA.prod (ComputableInPolyTime.binary_div' (ComputableInPolyTime.snd _ _) hd))

private theorem permanentMinimumDecode_correct (notion : PdimNotion) (A : List (List Bool)) :
    permanentMinimumDecode notion (A, resolvingCoefficient notion (permanentMinimumQuery notion A)) =
      ZeroOnePermanent A := by
  unfold permanentMinimumDecode permanentMinimumQuery
  dsimp only
  have hpos : 0 < minimumQueryDivisor notion (CoverSource.permanentCoverInput A) :=
    Nat.pow_pos (by decide)
  rw [minimumQuery_coefficient _ _ (permanentCoverInput_valid A), Nat.mul_div_cancel_left _ hpos,
    CoverSource.permanentCoverReduction_correct]

/-- Every #P function has a single-query metric reduction to a coefficient of a
connected graph, with the queried size certified to be its minimum. -/
theorem resolvingCoefficient_sharpPHard_at_minimum (notion : PdimNotion)
    {α : Type} {enc : α ↪ List Bool} {f : α → Nat} (hf : f ∈ SharpP enc) :
    ∃ (q : α → List (List Bool) × Nat) (decode : α × Nat → Nat),
      ComputableInPolyTime q enc coefficientEncoding ∧
      ComputableInPolyTime decode (encPair enc encNat) encNat ∧
      ∀ a, (adjacencyGraph (q a).1).Connected ∧ IsMinimumResolvingSize notion (q a).1 (q a).2 ∧
        f a = decode (a, resolvingCoefficient notion (q a)) := by
  obtain ⟨r, post, hr, hpost, hcorrect⟩ := zeroOnePermanent_sharpPMetricComplete.2 _ _ hf
  refine ⟨permanentMinimumQuery notion ∘ r, fun p => post (p.1, permanentMinimumDecode notion
    (r p.1, p.2)), (polyTime_permanentMinimumQuery notion).comp hr, ?_, ?_⟩
  · have hfst := ComputableInPolyTime.fst enc encNat
    exact hpost.comp (hfst.prod ((polyTime_permanentMinimumDecode notion).comp
      ((hr.comp hfst).prod (ComputableInPolyTime.snd _ _))))
  · intro a
    obtain ⟨hc, hk⟩ := permanentMinimumQuery_promise notion (r a)
    refine ⟨hc, hk, ?_⟩
    change f a = post (a, permanentMinimumDecode notion (r a,
      resolvingCoefficient notion (permanentMinimumQuery notion (r a))))
    rw [permanentMinimumDecode_correct, hcorrect]

/-- Counting minimum resolving sets from the graph alone is #P-hard under metric reductions. -/
theorem resolvingBasisCount_sharpPMetricHard (notion : PdimNotion) :
    SharpPMetricHard adjacencyEncoding encNat (resolvingBasisCount notion) := by
  apply zeroOnePermanent_sharpPMetricComplete.2.trans
  refine ⟨fun A => (permanentMinimumQuery notion A).1, permanentMinimumDecode notion, ?_,
    polyTime_permanentMinimumDecode notion, ?_⟩
  · exact (ComputableInPolyTime.fst adjacencyEncoding encUnary).comp
      (polyTime_permanentMinimumQuery notion)
  · intro A
    rw [resolvingBasisCount_of_minimum notion _ (permanentMinimumQuery_promise notion A).2]
    exact (permanentMinimumDecode_correct notion A).symm

/-- Counting minimum resolving sets is #P-hard in the bit-oracle formulation as well. -/
theorem resolvingBasisCount_sharpPHard (notion : PdimNotion)
    {α : Type} {enc : α ↪ List Bool} {f : α → Nat} (hf : f ∈ SharpP enc) :
    ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding (resolvingBasisCount notion))
      f enc encNat := by
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow (resolvingSetCount_mem_SharpP notion)
  refine (resolvingBasisCount_sharpPMetricHard notion _ _ hf).computableInPolyTimeWithOracle
    (p := p + 1) fun A => ?_
  calc
    resolvingBasisCount notion A ≤ resolvingSetCount notion A := resolvingBasisCount_le_total notion A
    _ ≤ 2 ^ p.eval (adjacencyEncoding A).length := hp A
    _ < 2 ^ (p + 1).eval (adjacencyEncoding A).length :=
      Nat.pow_lt_pow_right (by norm_num) (by simp)

end ProbMetricDimProof.Hardness.Unified
