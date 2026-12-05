import ProbMetricDimProof.Complexity.PermanentProfile
import ProbMetricDimProof.Complexity.GadgetCounts
import ProbMetricDimProof.Complexity.ResolvingCounts
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

set_option backward.isDefEq.respectTransparency true

/-!
# A polynomial-time metric reduction from the permanent to vertex-cover counting

The conflict graph has one vertex for each true matrix cell, cloned `v + 2`
times. Independent sets activate a partial matching. Their total number is
the matching polynomial evaluated at `2^(v+2) - 1`; integer division extracts
the perfect-matching coefficient. This closes the source-hardness obligation
using CSLib's verified Valiant theorem.
-/

namespace ProbMetricDimProof.Hardness.CoverSource

open Turing.MultiTapeTM Cslib.Complexity ProbMetricDimProof.Counting
open scoped CoverInput BigOperators

section WeightedSubsets

variable {V : Type*} [Fintype V] [DecidableEq V]

def weightedSubsetCount (C : Finset V → Prop) [DecidablePred C] (B : Nat) : Nat :=
  ∑ I : Finset V, if C I then B ^ I.card else 0

theorem weightedSubsetCount_div (C : Finset V → Prop) [DecidablePred C]
    (n B : Nat) (hsize : ∀ I, C I → I.card ≤ n) (hB : 2 ^ Fintype.card V < B) :
    weightedSubsetCount C B / B ^ n = sizedSubsetCount C n := by
  let lower : Nat := ∑ I : Finset V, if C I ∧ I.card < n then B ^ I.card else 0
  have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  have hsplit : weightedSubsetCount C B = B ^ n * sizedSubsetCount C n + lower := by
    have htop : B ^ n * sizedSubsetCount C n =
        ∑ I : Finset V, if C I ∧ I.card = n then B ^ n else 0 := by
      simp [sizedSubsetCount, Finset.sum_ite, Finset.sum_const, Nat.mul_comm]
    rw [htop]
    dsimp only [lower]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro I _
    by_cases hC : C I
    · have hI := hsize I hC
      rcases lt_or_eq_of_le hI with hlt | heq
      · simp [hC, hlt, Nat.ne_of_lt hlt]
      · simp [hC, heq]
    · simp [hC]
  have hlower : lower < B ^ n := by
    by_cases hn : n = 0
    · simp [lower, hn]
    · have hbound : lower ≤ 2 ^ Fintype.card V * B ^ (n - 1) := by
        calc
          lower ≤ ∑ _I : Finset V, B ^ (n - 1) := by
            apply Finset.sum_le_sum
            intro I _
            split_ifs with hI
            · exact Nat.pow_le_pow_right (by omega : 1 ≤ B) (by omega)
            · exact Nat.zero_le _
          _ = _ := by simp [Nat.mul_comm]
      calc
        lower ≤ 2 ^ Fintype.card V * B ^ (n - 1) := hbound
        _ < B * B ^ (n - 1) := Nat.mul_lt_mul_of_pos_right hB (pow_pos hBpos _)
        _ = B ^ n := by rw [← pow_succ']; congr 1; omega
  rw [hsplit, Nat.mul_add_div (pow_pos hBpos _), Nat.div_eq_of_lt hlower, Nat.add_zero]

end WeightedSubsets

/-- A polynomial number of independent copies realizes an exponentially large base. -/
def cloneWidth (v : Nat) : Nat := v + 2

def cloneBase (v : Nat) : Nat := 2 ^ cloneWidth v - 1

theorem cloneBase_gt (v : Nat) : 2 ^ v < cloneBase v := by
  unfold cloneBase cloneWidth
  rw [pow_add]
  have hp : 0 < (2 : Nat) ^ v := pow_pos (by decide) _
  norm_num
  omega

theorem partialMatching_cloneSupport_iff {A : List (List Bool)} {T : Type*}
    [Fintype T] [DecidableEq T] (S : Finset (MatrixCell A × T)) :
    IsPartialMatching (cloneSupport S) ↔
      ∀ x ∈ S, ∀ y ∈ S, ¬ CellConflict x.1 y.1 := by
  rw [partialMatching_iff_no_conflicts]
  constructor
  · intro h x hx y hy
    exact h x.1 (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      y.1 (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
  · intro h x hx y hy
    obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, hvy⟩ := Finset.mem_image.mp hy
    simpa only [hux, hvy] using h u hu v hv

/-- The contribution of a vertex-selection mask. -/
def coverMaskWeight (s : CoverInput) (w : List Bool) : Nat :=
  if (List.range s.e).all (fun g => w.getD (s.src.getD g 0) false || w.getD (s.dst.getD g 0) false)
  then 1 else 0

/-- The vertex-cover count on the edge-list encoding. -/
def coverCount (s : CoverInput) : Nat :=
  ∑ w : Fin s.v → Bool, coverMaskWeight s (List.ofFn w)

theorem coverCount_eq (s : CoverInput) (h : validCoverInput s = true) :
    coverCount s = ((Finset.univ : Finset (Finset (Fin s.v))).filter
      (edgeListOfInput s h).IsVertexCover).card := by
  unfold coverCount
  have hw (w : Fin s.v → Bool) : coverMaskWeight s (List.ofFn w) =
      if (edgeListOfInput s h).IsVertexCover (boolMaskEquivFinset w) then 1 else 0 := by
    have getMask (i : Nat) (hi : i < s.v) :
        (List.ofFn w).getD i false = w ⟨i, hi⟩ := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
    have hpred : (List.range s.e).all (fun g => (List.ofFn w).getD (s.src.getD g 0) false ||
        (List.ofFn w).getD (s.dst.getD g 0) false) = true ↔
        (edgeListOfInput s h).IsVertexCover (boolMaskEquivFinset w) := by
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, EdgeList.IsVertexCover,
        mem_boolMaskEquivFinset]
      constructor
      · intro hp g
        have hv := (validCoverInput_spec s).mp h g
        simpa only [getMask _ hv.1, getMask _ hv.2.1, edgeListOfInput] using hp g.val g.isLt
      · intro hp g hg
        have hv := (validCoverInput_spec s).mp h ⟨g, hg⟩
        rw [getMask _ hv.1, getMask _ hv.2.1]
        exact hp ⟨g, hg⟩
    rw [coverMaskWeight, if_congr hpred rfl rfl]
  simp_rw [hw]
  rw [(boolMaskEquivFinset (V := Fin s.v)).sum_comp
     (fun S => if (edgeListOfInput s h).IsVertexCover S then 1 else 0), Finset.sum_boole]
  rfl

private theorem polyTime_coverMaskWeight :
    ComputableInPolyTime (fun p : CoverInput × List Bool => coverMaskWeight p.1 p.2)
      (encProd CoverInput.enc encBits) encNat := by
  unfold coverMaskWeight
  fun_prop

theorem coverCount_mem_SharpP : coverCount ∈ SharpP CoverInput.enc :=
  SharpP.sum_bits_mem (mem_SharpP_of_polyTime polyTime_coverMaskWeight) (by fun_prop)

set_option backward.isDefEq.respectTransparency false in
theorem coverCount_graphCoverInput (n : Nat) (adj : Nat → Nat → Bool) :
    coverCount (graphCoverInput n adj) =
      ((Finset.univ : Finset (Finset (Fin n))).filter (GraphIndependent n adj)).card := by
  classical
  have coverIff (S : Finset (Fin n)) :
      (edgeListOfInput (graphCoverInput n adj) (graphCoverInput_valid n adj)).IsVertexCover S ↔
        GraphIndependent n adj Sᶜ := by
    rw [graphCoverInput_covers_iff]
    simp only [GraphIndependent, Finset.mem_compl, not_and_or, not_not]
  rw [coverCount_eq _ (graphCoverInput_valid n adj)]
  apply Finset.card_nbij' (fun S : Finset (Fin n) => Sᶜ) (fun S : Finset (Fin n) => Sᶜ)
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact (coverIff S).mp hS
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact (coverIff Sᶜ).mpr (by simpa only [compl_compl] using hS)
  · intro S _
    exact compl_compl S
  · intro S _
    exact compl_compl S

def clonedCellIndex (A : List (List Bool)) (u : Nat) : Nat :=
  let cells := trueCells A
  let t := cloneWidth cells.length
  cells.getD (u / t) 0

def clonedCellAdj (A : List (List Bool)) (u v : Nat) : Bool :=
  matrixCellConflictTest ((clonedCellIndex A u, clonedCellIndex A v), A.length)

def permanentCoverInput (A : List (List Bool)) : CoverInput :=
  graphCoverInput ((trueCells A).length * cloneWidth (trueCells A).length) (clonedCellAdj A)

def permanentCoverDecode (A : List (List Bool)) (count : Nat) : Nat :=
  count / cloneBase (trueCells A).length ^ A.length

noncomputable def clonedCellEquiv (A : List (List Bool)) :
    Fin ((trueCells A).length * cloneWidth (trueCells A).length) ≃
      MatrixCell A × Fin (cloneWidth (trueCells A).length) :=
  finProdFinEquiv.symm.trans ((matrixCellEquiv A).prodCongr (Equiv.refl _))

theorem clonedCellEquiv_row (A : List (List Bool))
    (u : Fin ((trueCells A).length * cloneWidth (trueCells A).length)) :
    (clonedCellEquiv A u).1.val.1.val =
      ((trueCells A).getD (u.val / cloneWidth (trueCells A).length) 0) / A.length := by
  change (indexedMatrixCell A (finProdFinEquiv.symm u).1).val.1.val = _
  rw [indexedMatrixCell_row]
  have hdiv : u.val / cloneWidth (trueCells A).length < (trueCells A).length :=
    (finProdFinEquiv.symm u).1.isLt
  rw [List.getD_eq_getElem _ _ hdiv]
  rfl

theorem clonedCellEquiv_column (A : List (List Bool))
    (u : Fin ((trueCells A).length * cloneWidth (trueCells A).length)) :
    (clonedCellEquiv A u).1.val.2.val =
      ((trueCells A).getD (u.val / cloneWidth (trueCells A).length) 0) % A.length := by
  change (indexedMatrixCell A (finProdFinEquiv.symm u).1).val.2.val = _
  rw [indexedMatrixCell_column]
  have hdiv : u.val / cloneWidth (trueCells A).length < (trueCells A).length :=
    (finProdFinEquiv.symm u).1.isLt
  rw [List.getD_eq_getElem _ _ hdiv]
  rfl

theorem clonedCellEquiv_flat (A : List (List Bool))
    (u : Fin ((trueCells A).length * cloneWidth (trueCells A).length)) :
    (clonedCellEquiv A u).1.val.1.val * A.length + (clonedCellEquiv A u).1.val.2.val =
      (trueCells A).getD (u.val / cloneWidth (trueCells A).length) 0 := by
  rw [clonedCellEquiv_row, clonedCellEquiv_column]
  simpa only [Nat.mul_comm] using Nat.div_add_mod
    ((trueCells A).getD (u.val / cloneWidth (trueCells A).length) 0) A.length

theorem clonedCellAdj_correct (A : List (List Bool))
    (u v : Fin ((trueCells A).length * cloneWidth (trueCells A).length)) :
    clonedCellAdj A u.val v.val = true ↔
      CellConflict (clonedCellEquiv A u).1 (clonedCellEquiv A v).1 := by
  have hne : (trueCells A).getD (u.val / cloneWidth (trueCells A).length) 0 ≠
        (trueCells A).getD (v.val / cloneWidth (trueCells A).length) 0 ↔
      (clonedCellEquiv A u).1 ≠ (clonedCellEquiv A v).1 := by
    rw [← clonedCellEquiv_flat A u, ← clonedCellEquiv_flat A v]
    exact (matrixCellFlat_injective A).ne_iff
  simp only [clonedCellAdj, matrixCellConflictTest, clonedCellIndex,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
  change _ ↔ CellConflict (clonedCellEquiv A u).1 (clonedCellEquiv A v).1
  rw [CellConflict, hne]
  simp only [← clonedCellEquiv_row, ← clonedCellEquiv_column, Fin.val_inj]

theorem permanentCoverInput_count (A : List (List Bool)) :
    coverCount (permanentCoverInput A) =
      ((Finset.univ : Finset (Finset (MatrixCell A × Fin (cloneWidth (trueCells A).length)))).filter
        fun S => IsPartialMatching (cloneSupport S)).card := by
  rw [permanentCoverInput, coverCount_graphCoverInput]
  apply card_filter_finset_equiv (clonedCellEquiv A)
  intro S
  rw [graphIndependent_map_iff _ _ (clonedCellEquiv A)
    (fun x y => CellConflict x.1 y.1)
    (fun _ _ h => cellConflict_symm h) (fun x => cellConflict_irrefl x.1)
    (clonedCellAdj_correct A)]
  exact (partialMatching_cloneSupport_iff _).symm

/-- One graph-cover answer recovers the 0/1 permanent, including empty and zero matrices. -/
theorem permanentCoverReduction_correct (A : List (List Bool)) :
    permanentCoverDecode A (coverCount (permanentCoverInput A)) = ZeroOnePermanent A := by
  rw [permanentCoverDecode, permanentCoverInput_count, card_filter_cloneSupport]
  have hB : 2 ^ Fintype.card (MatrixCell A) < cloneBase (trueCells A).length := by
    rw [← length_trueCells_eq_card]
    exact cloneBase_gt _
  have h := weightedSubsetCount_div (IsPartialMatching (A := A)) A.length
    (cloneBase (trueCells A).length) partialMatching_card_le hB
  rw [sizedPartialMatchingCount_eq_permanent] at h
  simpa only [weightedSubsetCount, Fintype.card_fin, cloneBase] using h

@[fun_prop]
theorem polyTime_cloneWidth :
    ComputableInPolyTime cloneWidth encUnary encUnary := by
  unfold cloneWidth
  fun_prop

@[fun_prop]
theorem polyTime_cloneBase :
    ComputableInPolyTime cloneBase encUnary encNat := by
  unfold cloneBase
  fun_prop

@[fun_prop]
theorem polyTime_clonedCellIndex :
    ComputableInPolyTime (fun p : List (List Bool) × Nat => clonedCellIndex p.1 p.2)
      (encProd encBoolTable encUnary) encUnary := by
  unfold clonedCellIndex
  fun_prop

@[fun_prop]
theorem polyTime_clonedCellIndex' {X : Type} {enc : X ↪ List Bool}
    {A : X → List (List Bool)} {u : X → Nat}
    (hA : ComputableInPolyTime A enc encBoolTable)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x => clonedCellIndex (A x) (u x)) enc encUnary :=
  polyTime_clonedCellIndex.comp (g := fun x => (A x, u x)) (hA.prod hu)

@[fun_prop]
theorem polyTime_clonedCellAdj :
    ComputableInPolyTime (fun p : List (List Bool) × (Nat × Nat) =>
      clonedCellAdj p.1 p.2.1 p.2.2)
      (encProd encBoolTable (encProd encUnary encUnary)) encBool := by
  unfold clonedCellAdj
  apply polyTime_matrixCellConflictTest.comp
    (g := fun p : List (List Bool) × (Nat × Nat) =>
      ((clonedCellIndex p.1 p.2.1, clonedCellIndex p.1 p.2.2), p.1.length))
  fun_prop

@[fun_prop]
theorem polyTime_clonedCellAdj' {X : Type} {enc : X ↪ List Bool}
    {A : X → List (List Bool)} {u v : X → Nat}
    (hA : ComputableInPolyTime A enc encBoolTable)
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => clonedCellAdj (A x) (u x) (v x)) enc encBool :=
  polyTime_clonedCellAdj.comp (g := fun x => (A x, (u x, v x))) (hA.prod (hu.prod hv))

theorem polyTime_permanentCoverInput :
    ComputableInPolyTime permanentCoverInput encBoolTable CoverInput.enc := by
  have he : ComputableInPolyTime
      (fun A => graphEdges ((trueCells A).length * cloneWidth (trueCells A).length) (clonedCellAdj A))
      encBoolTable (encList (encProd encUnary encUnary)) := by
    unfold graphEdges
    fun_prop
  unfold permanentCoverInput graphCoverInput
  fun_prop

theorem polyTime_permanentCoverDecode :
    ComputableInPolyTime (fun p : List (List Bool) × Nat => permanentCoverDecode p.1 p.2)
      (encProd encBoolTable encNat) encNat := by
  unfold permanentCoverDecode
  fun_prop

theorem metricReducible_permanent_coverCount :
    MetricReducible encBoolTable CoverInput.enc encNat encNat ZeroOnePermanent coverCount :=
  ⟨permanentCoverInput, (fun p => permanentCoverDecode p.1 p.2),
    polyTime_permanentCoverInput, polyTime_permanentCoverDecode,
    fun A => (permanentCoverReduction_correct A).symm⟩

/-- Source hardness obtained from CSLib's verified Valiant theorem. -/
theorem coverCount_sharpPMetricHard : SharpPMetricHard CoverInput.enc encNat coverCount :=
  zeroOnePermanent_sharpPMetricComplete.2.trans metricReducible_permanent_coverCount

/-- Vertex-cover counting is #P-complete under polynomial-time metric reductions. -/
theorem coverCount_sharpPMetricComplete : SharpPMetricComplete CoverInput.enc coverCount :=
  ⟨coverCount_mem_SharpP, coverCount_sharpPMetricHard⟩

end ProbMetricDimProof.Hardness.CoverSource
