import ProbMetricDimProof.Complexity.UnifiedEncoding
import ProbMetricDimProof.Complexity.SingleChoiceFamily
import ProbMetricDimProof.Complexity.CoverCountSource
import ProbMetricDimProof.Complexity.CountReduction
import ProbMetricDimProof.Complexity.PermutationMembership

set_option backward.isDefEq.respectTransparency false

/-! Section 7.3. One total-count query on the single-choice graph recovers
the unweighted number of vertex covers by integer division. -/

namespace ProbMetricDimProof.Hardness.Unified

open Cslib.Complexity Turing.MultiTapeTM
open ProbMetricDimProof.Counting ProbMetricDimProof.Graph
open scoped CoverInput
attribute [local instance] Classical.propDecidable

theorem singleQuery_count (notion : PdimNotion) (s : CoverInput)
    (h : validCoverInput s = true) (r j : ℕ) :
    resolvingSetCount notion (singleQuery s r j) =
      singleCountFactor notion s.v (s.e * r) j *
        singleChoiceCoverCount ((edgeListOfInput s h).copies r) := by
  let D := (edgeListOfInput s h).copies r
  let A := singleQuery s r j
  let iso := singleQueryIso s h r j
  have hc := singleQuery_connected s h r j
  have he : resolvingSetCount notion A =
      resolvingSetTotal (Vertex (Fin s.v) (Fin s.e × Fin r) j) (resolves notion (Source.ofEdgeList D)) := by
    cases notion with
    | vertex =>
      rw [resolvingSetCount_vertex_of_connected A hc]
      exact card_filter_map_equiv iso.toEquiv _ _ (vertex_resolving_iso iso)
    | edge =>
      rw [resolvingSetCount_edge_of_connected A hc]
      exact card_filter_map_equiv iso.toEquiv _ _ (edge_resolving_iso iso)
    | mixed =>
      rw [resolvingSetCount_mixed_of_connected A hc]
      exact card_filter_map_equiv iso.toEquiv _ _ (mixed_resolving_iso iso)
  rw [he, single_count_factor]
  simp [D]

def manuscriptTotalQuery : CoverInput → List (List Bool) :=
  (fun p : CoverInput × (ℕ × ℕ) => singleQuery p.1 p.2.1 p.2.2) ∘
    (fun s => (s, (singleChoiceCopies s.v, 0)))

theorem manuscriptTotalQuery_connected (s : CoverInput) (h : validCoverInput s = true) :
    (adjacencyGraph (manuscriptTotalQuery s)).Connected :=
  singleQuery_connected s h _ _

private def manuscriptTotalDivisor (notion : PdimNotion) (s : CoverInput) : ℕ :=
  singleCountFactor notion s.v (s.e * singleChoiceCopies s.v) 0 * 4 ^ (s.e * singleChoiceCopies s.v)

def manuscriptTotalDecode (notion : PdimNotion) (s : CoverInput) (a : ℕ) : ℕ :=
  a / manuscriptTotalDivisor notion s

@[fun_prop] theorem polyTime_singleCountFactor (notion : PdimNotion) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => singleCountFactor notion p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encUnary) encNat := by
  cases notion <;> simp [singleCountFactor, manuscriptCentres] <;> fun_prop

theorem manuscriptTotalDecode_correct (notion : PdimNotion) (s : CoverInput)
    (h : validCoverInput s = true) :
    manuscriptTotalDecode notion s (resolvingSetCount notion (manuscriptTotalQuery s)) =
      CoverSource.coverCount s := by
  unfold manuscriptTotalDecode manuscriptTotalQuery manuscriptTotalDivisor Function.comp
  rw [singleQuery_count _ _ h]
  have hpos : 0 < singleCountFactor notion s.v (s.e * singleChoiceCopies s.v) 0 := by
    cases notion <;> simp [singleCountFactor]
  rw [Nat.mul_div_mul_left _ _ hpos, Nat.mul_comm s.e (singleChoiceCopies s.v),
    CoverSource.coverCount_eq s h]
  have hh := singleChoiceCoverCount_copies_div (edgeListOfInput s h)
  dsimp only at hh
  rw [Fintype.card_fin, Fintype.card_fin] at hh
  exact hh

@[fun_prop] theorem polyTime_manuscriptTotalQuery :
    ComputableInPolyTime manuscriptTotalQuery CoverInput.enc adjacencyEncoding := by
  have hc : ComputableInPolyTime (fun s : CoverInput => singleChoiceCopies s.v)
      CoverInput.enc encUnary := by
    unfold singleChoiceCopies
    fun_prop
  have hzero : ComputableInPolyTime (fun _ : CoverInput => (0 : ℕ)) CoverInput.enc encUnary :=
    ComputableInPolyTime.const 0
  have hid : ComputableInPolyTime (fun s : CoverInput => s) CoverInput.enc CoverInput.enc :=
    ComputableInPolyTime.id'
  have hparams : ComputableInPolyTime (fun s : CoverInput => (s, (singleChoiceCopies s.v, 0)))
      CoverInput.enc (encProd CoverInput.enc (encProd encUnary encUnary)) :=
    hid.prod (hc.prod hzero)
  exact polyTime_singleQuery.comp hparams

set_option maxHeartbeats 700000 in
@[fun_prop] theorem polyTime_manuscriptTotalDecode (notion : PdimNotion) :
    ComputableInPolyTime (fun p : CoverInput × ℕ => manuscriptTotalDecode notion p.1 p.2)
      (encProd CoverInput.enc encNat) encNat := by
  have hparams : ComputableInPolyTime
      (fun p : CoverInput × ℕ => ((p.1.v, p.1.e * singleChoiceCopies p.1.v), 0))
      (encProd CoverInput.enc encNat) (encProd (encProd encUnary encUnary) encUnary) := by
    unfold singleChoiceCopies
    fun_prop
  have hc := (polyTime_singleCountFactor notion).comp hparams
  have hr : ComputableInPolyTime (fun p : CoverInput × ℕ => p.1.e * singleChoiceCopies p.1.v)
      (encProd CoverInput.enc encNat) encUnary := by unfold singleChoiceCopies; fun_prop
  have hp := ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 4) hr
  exact ComputableInPolyTime.binary_div' (ComputableInPolyTime.snd _ _) (hc.binary_mul' hp)

theorem permanentInput_valid (A : List (List Bool)) :
    validCoverInput (CoverSource.permanentCoverInput A) = true := graphCoverInput_valid _ _

private def permanentTotalQuery (A : List (List Bool)) : List (List Bool) :=
  manuscriptTotalQuery (CoverSource.permanentCoverInput A)

private def permanentTotalAnswer (notion : PdimNotion) (p : List (List Bool) × ℕ) : ℕ :=
  CoverSource.permanentCoverDecode p.1
    (manuscriptTotalDecode notion (CoverSource.permanentCoverInput p.1) p.2)

set_option backward.isDefEq.respectTransparency true in
private theorem permanentTotal_correct (notion : PdimNotion) (A : List (List Bool)) :
    ZeroOnePermanent A = permanentTotalAnswer notion (A, resolvingSetCount notion (permanentTotalQuery A)) := by
  have hr := manuscriptTotalDecode_correct notion (CoverSource.permanentCoverInput A) (permanentInput_valid A)
  have he := congrArg (CoverSource.permanentCoverDecode A) hr
  have hf := (CoverSource.permanentCoverReduction_correct A).symm.trans he.symm
  simpa only [permanentTotalAnswer, permanentTotalQuery, Prod.fst, Prod.snd] using hf

private theorem polyTime_permanentTotalAnswer (notion : PdimNotion) :
    ComputableInPolyTime (permanentTotalAnswer notion) (encProd encBoolTable encNat) encNat := by
  have hs := CoverSource.polyTime_permanentCoverInput
  have hfst := ComputableInPolyTime.fst encBoolTable encNat
  have hpair : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ => (CoverSource.permanentCoverInput p.1, p.2))
      (encProd encBoolTable encNat) (encProd CoverInput.enc encNat) :=
    (hs.comp hfst).prod (ComputableInPolyTime.snd encBoolTable encNat)
  have hcover : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ => manuscriptTotalDecode notion (CoverSource.permanentCoverInput p.1) p.2)
      (encProd encBoolTable encNat) encNat := (polyTime_manuscriptTotalDecode notion).comp hpair
  exact CoverSource.polyTime_permanentCoverDecode.comp (hfst.prod hcover)

theorem metricReducible_permanent_manuscriptTotal (notion : PdimNotion) :
    MetricReducible encBoolTable adjacencyEncoding encNat encNat ZeroOnePermanent
      (resolvingSetCount notion) :=
  ⟨permanentTotalQuery, permanentTotalAnswer notion,
    polyTime_manuscriptTotalQuery.comp CoverSource.polyTime_permanentCoverInput,
    polyTime_permanentTotalAnswer notion, permanentTotal_correct notion⟩

/-- The manuscript's total resolving-set count is #P-complete by metric reductions. -/
theorem manuscriptTotal_sharpPMetricComplete (notion : PdimNotion) :
    SharpPMetricComplete adjacencyEncoding (resolvingSetCount notion) :=
  ⟨resolvingSetCount_mem_SharpP_breadthFirst notion, zeroOnePermanent_sharpPMetricComplete.2.trans
    (metricReducible_permanent_manuscriptTotal notion)⟩

end ProbMetricDimProof.Hardness.Unified
