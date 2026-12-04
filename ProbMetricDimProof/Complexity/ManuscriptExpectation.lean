import ProbMetricDimProof.Complexity.ManuscriptMatrices
import ProbMetricDimProof.Complexity.ManuscriptCountReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose

set_option backward.isDefEq.respectTransparency false

/-! Recover the test polynomial from scaled expectations on the paper's query graphs. -/

namespace ProbMetricDimProof.Hardness.Unified

open Polynomial Cslib.Complexity Turing.MultiTapeTM ProbMetricDimProof.Counting ProbMetricDimProof.Graph
open scoped CoverInput Matrix BigOperators
attribute [local instance] Classical.propDecidable

private def leafCorrectionCoefficient (t i : ℕ) : ℚ :=
  if i % 2 = 0 then t.choose (i + 1) else -(t.choose (i + 1) : ℚ)

private theorem leafCorrectionCoefficient_eq (t i : ℕ) :
    leafCorrectionCoefficient t i = (-1 : ℚ) ^ i * (t.choose (i + 1) : ℚ) := by
  rw [leafCorrectionCoefficient, ← Nat.mod_add_div i 2, pow_add, pow_mul]
  have hi : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hi with h | h <;> simp [h]

private def leafCorrectionBlock (d t : ℕ) : ℚ :=
  rationalSum ((List.range t).map fun i => leafCorrectionCoefficient t i / ((d * (i + 1) : ℕ) : ℚ))

private theorem leafCorrectionBlock_eq (d t : ℕ) (hd : 0 < d) :
    coefficientAverage ((1 - (1 - (X : ℚ[X]) ^ d) ^ t).divX) = leafCorrectionBlock d t := by
  let a := leafCorrectionCoefficient t
  let p := 1 - (1 - (X : ℚ[X]) ^ d) ^ t
  have h0 : p.coeff 0 = 0 := by simp [coeff_zero_eq_eval_zero, p, zero_pow hd.ne']
  have hmul : X * p.divX = p := by
    have h := X_mul_divX_add p
    rw [h0, C_0, add_zero] at h
    exact h
  have hbin : p = ∑ i ∈ Finset.range t, C (a i) * X ^ (d * (i + 1)) := by
    unfold p
    rw [sub_eq_add_neg (1 : ℚ[X]) (X ^ d), add_comm (1 : ℚ[X]) (-(X ^ d)),
      add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_comm _ (1 : ℚ[X]),
      sub_add_cancel_left, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [a]
    rw [leafCorrectionCoefficient_eq, map_mul, map_pow, map_neg, map_one, map_natCast,
      neg_pow, ← pow_mul, pow_succ (-1 : ℚ[X]) i]
    ring
  have hdiv : p.divX = ∑ i ∈ Finset.range t, C (a i) * X ^ (d * (i + 1) - 1) := by
    apply mul_left_cancel₀ X_ne_zero
    rw [hmul, hbin, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.mul_pos hd (by omega : 0 < i + 1))]
  change coefficientAverage p.divX = _
  rw [hdiv, map_sum, leafCorrectionBlock, rationalSum_eq_sum, map_range_eq_ofFn, List.sum_ofFn]
  rw [Fin.sum_univ_eq_sum_range (fun i => a i / ((d * (i + 1) : ℕ) : ℚ)) t]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, coefficientAverage_X_pow]
  have hi : ((d * (i + 1) - 1 : ℕ) : ℚ) + 1 = ((d * (i + 1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_add_cancel (Nat.mul_pos hd (by omega : 0 < i + 1))
  rw [hi]
  ring

/-- Apply the coefficient functional term by term to the leaves-only quotient. -/
def manuscriptLeafCorrection (notion : PdimNotion) (eta : ℕ) : ℚ :=
  if notion = .mixed then leafCorrectionBlock 1 (2 * eta) else leafCorrectionBlock 2 eta

private theorem manuscriptLeafCorrection_eq (notion : PdimNotion) (eta : ℕ) :
    manuscriptLeafCorrection notion eta =
      coefficientAverage ((1 - leafProbability notion ^ eta).divX) := by
  by_cases h : notion = .mixed
  · subst notion
    rw [manuscriptLeafCorrection, ite_eq_left rfl, leafProbability, ite_eq_left rfl, ← pow_mul]
    simpa using (leafCorrectionBlock_eq 1 (2 * eta) (by decide)).symm
  · rw [manuscriptLeafCorrection, ite_eq_right h, leafProbability, ite_eq_right h,
      leafCorrectionBlock_eq 2 eta (by decide)]

private noncomputable def basisCoeffs (notion : PdimNotion) (p : ℚ[X]) (k : ℕ) : ℚ :=
  if notion = .mixed then (p.comp (1 - X)).coeff k else p.coeff k

private theorem basisCoeffs_expansion (notion : PdimNotion) (p : ℚ[X]) {q : ℕ}
    (h : p.natDegree < q) :
    p = ∑ k : Fin q, C (basisCoeffs notion p k.val) * testBasis notion k.val := by
  by_cases hn : notion = .mixed
  · subst notion
    have h1 : (1 - (X : ℚ[X])).natDegree ≤ 1 := by compute_degree
    have hdeg : (p.comp (1 - X)).natDegree < q :=
      (natDegree_comp_le (p := p) (q := 1 - X)).trans_lt
        ((by simpa using Nat.mul_le_mul_left p.natDegree h1 : _ ≤ p.natDegree).trans_lt h)
    have he := congrArg (fun s : ℚ[X] => s.comp (1 - X)) ((p.comp (1 - X)).as_sum_range_C_mul_X_pow' hdeg)
    rw [← Fin.sum_univ_eq_sum_range (fun i => C ((p.comp (1 - X)).coeff i) * X ^ i) q] at he
    simpa [comp_assoc, sub_comp, one_comp, X_comp, comp_X, sum_comp, mul_comp,
      C_comp, pow_comp, testBasis, basisCoeffs] using he
  · have he := p.as_sum_range_C_mul_X_pow' h
    rw [← Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) q] at he
    simpa [testBasis, basisCoeffs, hn] using he

theorem manuscriptMatrix_mulVec_coeffs (notion : PdimNotion) (p : ℚ[X]) {q : ℕ}
    (h : p.natDegree < q) (base : ℕ) :
    (manuscriptMatrix notion q base).mulVec (fun k => basisCoeffs notion p k.val) =
      fun j => coefficientAverage (leafProbability notion ^ (base + j.val) * p) := by
  funext j
  conv_rhs => rw [basisCoeffs_expansion notion p h]
  simp only [Matrix.mulVec, dotProduct, manuscriptMatrix, Matrix.of_apply, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [show leafProbability notion ^ (base + j.val) * (C (basisCoeffs notion p k.val) * testBasis notion k.val) =
      C (basisCoeffs notion p k.val) * (testBasis notion k.val * leafProbability notion ^ (base + j.val)) by ring,
    ← smul_eq_C_mul, map_smul, smul_eq_mul]
  ring

private def evalHalf (q : ℕ) (xs : List ℚ) : ℚ :=
  rationalSum ((List.range q).map fun k => xs.getD k 0 / ((2 ^ k : ℕ) : ℚ))

private theorem evalHalf_eq (notion : PdimNotion) (p : ℚ[X]) {q : ℕ}
    (hp : p.natDegree < q) :
    evalHalf q (List.ofFn (fun k : Fin q => basisCoeffs notion p k.val)) = p.eval (1 / 2) := by
  unfold evalHalf
  rw [rationalSum_eq_sum, map_range_eq_ofFn, List.sum_ofFn]
  conv_rhs => rw [basisCoeffs_expansion notion p hp]
  simp only [eval_finsetSum, eval_mul, eval_C]
  apply Finset.sum_congr rfl
  intro k _
  have h : (testBasis notion k.val).eval (1 / 2) = 1 / ((2 ^ k.val : ℕ) : ℚ) := by
    by_cases hn : notion = .mixed
    · simp only [testBasis, hn, ite_true, eval_pow, eval_sub, eval_one, eval_X]
      rw [show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num, div_pow]
      norm_num
    · simp [testBasis, hn]
  rw [h]
  simp [div_eq_mul_inv]

private def manuscriptTestOrder (v f : ℕ) : ℕ := v + 2 * f

def manuscriptPdimRow : CoverInput → List (List (List Bool)) :=
  (fun p : CoverInput × ℕ =>
    profileQueryRow (fun t r => manuscriptTestOrder t.v (t.e * r)) singleQuery p.1 p.2) ∘
    (fun s => (s, singleChoiceCopies s.v))

private def normalizedManuscriptAnswers (notion : PdimNotion) (v f : ℕ) (xs : List ℕ) : List ℚ :=
  (List.range (manuscriptTestOrder v f)).map fun j =>
    (xs.getD j 0 : ℚ) / ((manuscriptOrder v f j).factorial : ℚ) -
      manuscriptLeafCorrection notion (manuscriptCentres v f j)

private def exactNatural (a : ℚ) : ℕ := a.num.toNat / a.den

private theorem exactNatural_cast (n : ℕ) : exactNatural (n : ℚ) = n := by
  simp [exactNatural]

private def decodeTestCount (q : ℕ) (coeffs : List ℚ) : ℕ :=
  exactNatural ((1 - evalHalf q coeffs / 2) * ((2 ^ q : ℕ) : ℚ))

/-- Recover the coefficients of the test failure quotient, then evaluate at one half. -/
def manuscriptCountFromPdim (notion : PdimNotion) (v f : ℕ) (xs : List ℕ) : ℕ :=
  let q := manuscriptTestOrder v f
  let coeffs := solveManuscript notion q (manuscriptCentres v f 0)
    (normalizedManuscriptAnswers notion v f xs)
  singleCountFactor notion v f 0 * decodeTestCount q coeffs

private theorem singleQuery_pdim (notion : PdimNotion) (s : CoverInput)
    (h : validCoverInput s = true) (r j : ℕ) :
    (scaledInfinityAdjacencyPdim notion (singleQuery s r j) : ℚ) =
      ((manuscriptOrder s.v (s.e * r) j - 1).factorial : ℚ) *
        pdimClosedForm (Vertex (Fin s.v) (Fin s.e × Fin r) j)
          (resolves notion (Source.ofEdgeList ((edgeListOfInput s h).copies r))) := by
  let A := singleQuery s r j
  let D := (edgeListOfInput s h).copies r
  let iso := singleQueryIso s h r j
  have hc := singleQuery_connected s h r j
  have hcard := Fintype.card_congr iso.toEquiv
  simp only [Fintype.card_fin, card_manuscriptOrder, Fintype.card_prod] at hcard
  have hh := factorial_mul_infinity_pdimClosedForm_adjacency notion A
  cases notion with
  | vertex =>
    change _ * pdimClosedForm _ (infinityVertexSystem (adjacencyGraph A)).Resolving = _ at hh
    rw [infinityVertexSystem_eq hc, vertex_pdimClosedForm_iso iso, hcard] at hh
    exact hh.symm
  | edge =>
    change _ * pdimClosedForm _ (infinityEdgeSystem (adjacencyGraph A)).Resolving = _ at hh
    rw [infinityEdgeSystem_eq hc, edge_pdimClosedForm_iso iso, hcard] at hh
    exact hh.symm
  | mixed =>
    change _ * pdimClosedForm _ (infinityMixedSystem (adjacencyGraph A)).Resolving = _ at hh
    have hm := mixedPDimClosedForm_iso iso
    change pdimClosedForm _ (mixedSystem (adjacencyGraph A)).Resolving =
      pdimClosedForm _ (mixedSystem (graph (m := j) (Source.ofEdgeList D))).Resolving at hm
    rw [infinityMixedSystem_eq hc, hm, hcard] at hh
    exact hh.symm

private theorem scale_factorial (n : ℕ) (hn : 0 < n) (y : ℚ) :
    ((n - 1).factorial : ℚ) * y / (n.factorial : ℚ) = y / n := by
  have hh := Nat.factorial_succ (n - 1)
  rw [Nat.sub_add_cancel hn] at hh
  rw [hh, Nat.cast_mul]
  have hf : ((n - 1).factorial : ℚ) ≠ 0 := by positivity
  have h : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hf, h]

theorem manuscriptCountFromPdim_correct (notion : PdimNotion) (s : CoverInput)
    (h : validCoverInput s = true) (hV : 0 < s.v) :
    manuscriptCountFromPdim notion s.v (s.e * singleChoiceCopies s.v)
      ((manuscriptPdimRow s).map (scaledInfinityAdjacencyPdim notion)) =
      resolvingSetCount notion (manuscriptTotalQuery s) := by
  let r := singleChoiceCopies s.v
  let f := s.e * r
  let q := manuscriptTestOrder s.v f
  let base := manuscriptCentres s.v f 0
  let D := (edgeListOfInput s h).copies r
  let C := testCondition D
  let p := failureQuotient C
  have hq : 0 < q := by unfold q manuscriptTestOrder; omega
  have hcard : Fintype.card (TestVertex (Fin s.v) (Fin s.e × Fin r)) = q := by
    simp [q, f, manuscriptTestOrder, Fintype.card_prod, Nat.mul_comm]
  have hdeg : p.natDegree < q := by
    have hh := failureQuotient_degree C
    rw [hcard] at hh
    have : p.natDegree ≤ q - 1 := hh
    omega
  let xs := (manuscriptPdimRow s).map (scaledInfinityAdjacencyPdim notion)
  have hnorm :
      solveManuscript notion q base (normalizedManuscriptAnswers notion s.v f xs) =
        List.ofFn (fun k : Fin q => basisCoeffs notion p k.val) := by
    apply solveManuscript_eq
    rw [manuscriptMatrix_mulVec_coeffs notion p hdeg base]
    funext j
    have hj : j.val < manuscriptTestOrder s.v f := j.isLt
    have hn : 0 < manuscriptOrder s.v f j.val := by unfold manuscriptOrder; omega
    rw [normalizedManuscriptAnswers, List.getD_map_range _ _ hj]
    have hx : xs.getD j.val 0 =
        scaledInfinityAdjacencyPdim notion (singleQuery s r j.val) := by
      unfold xs manuscriptPdimRow Function.comp profileQueryRow
      rw [List.map_map, List.getD_map_range _ _ hj]
      rfl
    rw [hx, singleQuery_pdim _ _ h, scale_factorial _ hn, manuscriptLeafCorrection_eq]
    have he := single_normalized (m := j.val) notion D
    simp only [card_manuscriptOrder, card_manuscriptCentres, Fintype.card_fin, Fintype.card_prod] at he
    have hb : base + j.val = manuscriptCentres s.v f j.val := by
      unfold base manuscriptCentres
      omega
    rw [hb]
    exact he.symm
  unfold manuscriptCountFromPdim decodeTestCount
  change singleCountFactor notion s.v f 0 * exactNatural
    ((1 - evalHalf q (solveManuscript notion q base (normalizedManuscriptAnswers notion s.v f xs)) / 2) *
      ((2 ^ q : ℕ) : ℚ)) = _
  rw [hnorm, evalHalf_eq notion p hdeg, manuscriptTotalQuery, Function.comp_apply, singleQuery_count _ _ h]
  have hhalf := congrArg (Polynomial.eval (1 / 2)) (X_mul_failureQuotient C (testCondition_univ D))
  simp only [eval_mul, eval_X, eval_sub, eval_one] at hhalf
  have hψ : 1 - p.eval (1 / 2) / 2 = (selectionPolynomial C).eval (1 / 2) := by
    change (1 / 2 : ℚ) * p.eval (1 / 2) = 1 - (selectionPolynomial C).eval (1 / 2) at hhalf
    linarith
  have htotal := selectionPolynomial_half C
  simp only [hψ, Nat.cast_pow, Nat.cast_ofNat, ← hcard, htotal, exactNatural_cast]
  rw [← subsetWeight_one, subsetWeight_test_one]

@[fun_prop] private theorem polyTime_leafCorrectionCoefficient :
    ComputableInPolyTime (fun p : ℕ × ℕ => leafCorrectionCoefficient p.1 p.2)
      (encPair encUnary encUnary) encRat := by
  unfold leafCorrectionCoefficient
  fun_prop

@[fun_prop] private theorem polyTime_leafCorrectionBlock :
    ComputableInPolyTime (fun p : ℕ × ℕ => leafCorrectionBlock p.1 p.2)
      (encPair encUnary encUnary) encRat := by
  unfold leafCorrectionBlock
  fun_prop

@[fun_prop] private theorem polyTime_manuscriptLeafCorrection (notion : PdimNotion) :
    ComputableInPolyTime (manuscriptLeafCorrection notion) encUnary encRat := by
  cases notion <;> unfold manuscriptLeafCorrection <;> simp <;> fun_prop

@[fun_prop] private theorem polyTime_exactNatural :
    ComputableInPolyTime exactNatural encRat encNat := by
  unfold exactNatural
  fun_prop

@[fun_prop] private theorem polyTime_evalHalf :
    ComputableInPolyTime (fun p : ℕ × List ℚ => evalHalf p.1 p.2)
      (encPair encUnary (encList encRat)) encRat := by
  unfold evalHalf
  fun_prop

private abbrev ExpectationDecodeInput := (ℕ × ℕ) × List ℕ

private abbrev expectationDecodeEncoding : ExpectationDecodeInput ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encList encNat)

private theorem polyTime_normalizedAnswers (notion : PdimNotion) :
    ComputableInPolyTime
      (fun p : ExpectationDecodeInput => normalizedManuscriptAnswers notion p.1.1 p.1.2 p.2)
      expectationDecodeEncoding (encList encRat) := by
  have hq : ComputableInPolyTime (fun p : ExpectationDecodeInput => manuscriptTestOrder p.1.1 p.1.2)
      expectationDecodeEncoding encUnary := by unfold manuscriptTestOrder; fun_prop
  let enc := encPair expectationDecodeEncoding encUnary
  have hcentres : ComputableInPolyTime (fun p : ExpectationDecodeInput × ℕ =>
      manuscriptCentres p.1.1.1 p.1.1.2 p.2) enc encUnary := by
    unfold manuscriptCentres enc
    fun_prop
  have horder : ComputableInPolyTime (fun p : ExpectationDecodeInput × ℕ =>
      manuscriptOrder p.1.1.1 p.1.1.2 p.2) enc encUnary := by
    unfold manuscriptOrder enc
    fun_prop
  have hfactorial := ComputableInPolyTime.binary_factorial.comp horder
  have hleaf := (polyTime_manuscriptLeafCorrection notion).comp hcentres
  unfold normalizedManuscriptAnswers
  apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hq)
  exact (show ComputableInPolyTime (fun p : ExpectationDecodeInput × ℕ =>
    (p.1.2.getD p.2 0 : ℚ) / ((manuscriptOrder p.1.1.1 p.1.1.2 p.2).factorial : ℚ) -
      manuscriptLeafCorrection notion (manuscriptCentres p.1.1.1 p.1.1.2 p.2)) enc encRat by
    fun_prop)

private theorem polyTime_decodeTestCount :
    ComputableInPolyTime (fun p : ℕ × List ℚ => decodeTestCount p.1 p.2)
      (encPair encUnary (encList encRat)) encNat := by
  unfold decodeTestCount
  fun_prop

set_option backward.isDefEq.respectTransparency true in
private theorem polyTime_manuscriptCountFromPdim (notion : PdimNotion) :
    ComputableInPolyTime (fun p : ExpectationDecodeInput => manuscriptCountFromPdim notion p.1.1 p.1.2 p.2)
      expectationDecodeEncoding encNat := by
  have hq : ComputableInPolyTime (fun p : ExpectationDecodeInput => manuscriptTestOrder p.1.1 p.1.2)
      expectationDecodeEncoding encUnary := by unfold manuscriptTestOrder; fun_prop
  have hb : ComputableInPolyTime (fun p : ExpectationDecodeInput => manuscriptCentres p.1.1 p.1.2 0)
      expectationDecodeEncoding encUnary := by unfold manuscriptCentres; fun_prop
  have hs : ComputableInPolyTime
      (fun p : ExpectationDecodeInput => solveManuscript notion (manuscriptTestOrder p.1.1 p.1.2)
        (manuscriptCentres p.1.1 p.1.2 0) (normalizedManuscriptAnswers notion p.1.1 p.1.2 p.2))
      expectationDecodeEncoding (encList encRat) :=
    (polyTime_solveManuscript notion).comp ((hq.prod hb).prod (polyTime_normalizedAnswers notion))
  have hf : ComputableInPolyTime (fun p : ExpectationDecodeInput => (p.1, (0 : ℕ)))
      expectationDecodeEncoding (encPair (encPair encUnary encUnary) encUnary) := by
    exact (ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.const 0)
  have hfactor := (polyTime_singleCountFactor notion).comp hf
  have hdecoded := polyTime_decodeTestCount.comp (hq.prod hs)
  have hproduct := ComputableInPolyTime.binary_mul' hfactor hdecoded
  simpa only [manuscriptCountFromPdim, Function.comp_apply] using hproduct

set_option maxHeartbeats 500000 in
private theorem polyTime_manuscriptPdimRow :
    ComputableInPolyTime manuscriptPdimRow CoverInput.enc (encList adjacencyEncoding) := by
  have hq : ComputableInPolyTime (fun p : CoverInput × ℕ => manuscriptTestOrder p.1.v (p.1.e * p.2))
      (encPair CoverInput.enc encUnary) encUnary := by unfold manuscriptTestOrder; fun_prop
  have hin : ComputableInPolyTime (fun s : CoverInput => (s, singleChoiceCopies s.v))
      CoverInput.enc (encPair CoverInput.enc encUnary) := by unfold singleChoiceCopies; fun_prop
  exact (polyTime_profileQueryRow hq polyTime_singleQuery).comp hin

private def manuscriptPdimCoverDecode (notion : PdimNotion) (s : CoverInput) (xs : List ℕ) : ℕ :=
  if s.v = 0 then 1 else
    manuscriptTotalDecode notion s
      (manuscriptCountFromPdim notion s.v (s.e * singleChoiceCopies s.v) xs)

private theorem manuscriptPdimCoverDecode_correct (notion : PdimNotion) (s : CoverInput)
    (h : validCoverInput s = true) :
    manuscriptPdimCoverDecode notion s ((manuscriptPdimRow s).map (scaledInfinityAdjacencyPdim notion)) =
      CoverSource.coverCount s := by
  unfold manuscriptPdimCoverDecode
  split_ifs with hv
  · have he : s.e = 0 := by
      by_contra! he
      have g : Fin s.e := ⟨0, by omega⟩
      have hi := ((validCoverInput_spec s).mp h g).1
      omega
    rw [CoverSource.coverCount_eq s h]
    have hcovers (Y : Finset (Fin s.v)) : (edgeListOfInput s h).IsVertexCover Y := by
      intro g
      have := g.isLt
      omega
    simp [hcovers, hv]
  · rw [manuscriptCountFromPdim_correct _ _ h (by omega), manuscriptTotalDecode_correct _ _ h]

private def permanentManuscriptPdimRow (A : List (List Bool)) : List (List (List Bool)) :=
  manuscriptPdimRow (CoverSource.permanentCoverInput A)

private def permanentManuscriptPdimDecode (notion : PdimNotion) (A : List (List Bool))
    (xs : List (List ℕ)) : ℕ :=
  CoverSource.permanentCoverDecode A
    (manuscriptPdimCoverDecode notion (CoverSource.permanentCoverInput A) (xs.getD 0 []))

private theorem polyTime_permanentManuscriptPdimRow :
    ComputableInPolyTime permanentManuscriptPdimRow encBoolTable (encList adjacencyEncoding) :=
  polyTime_manuscriptPdimRow.comp CoverSource.polyTime_permanentCoverInput

private theorem polyTime_permanentManuscriptPdimDecode (notion : PdimNotion) :
    ComputableInPolyTime
      (fun p : List (List Bool) × List (List ℕ) => permanentManuscriptPdimDecode notion p.1 p.2)
      (encPair encBoolTable (encList (encList encNat))) encNat := by
  have hcover : ComputableInPolyTime
      (fun p : CoverInput × List ℕ => manuscriptPdimCoverDecode notion p.1 p.2)
      (encPair CoverInput.enc (encList encNat)) encNat := by
    have hargs : ComputableInPolyTime
        (fun p : CoverInput × List ℕ => ((p.1.v, p.1.e * singleChoiceCopies p.1.v), p.2))
        (encPair CoverInput.enc (encList encNat)) expectationDecodeEncoding := by
      unfold singleChoiceCopies expectationDecodeEncoding
      fun_prop
    have hcounts := (polyTime_manuscriptCountFromPdim notion).comp hargs
    unfold manuscriptPdimCoverDecode
    fun_prop
  have hA := ComputableInPolyTime.fst encBoolTable (encList (encList encNat))
  have hget : ComputableInPolyTime (fun p : List (List Bool) × List (List ℕ) => p.2.getD 0 [])
      (encPair encBoolTable (encList (encList encNat))) (encList encNat) := by fun_prop
  have hs := hcover.comp ((CoverSource.polyTime_permanentCoverInput.comp hA).prod hget)
  exact CoverSource.polyTime_permanentCoverDecode.comp (hA.prod hs)

/-- The oracle program from Section 7.5, using only connected single-choice queries. -/
theorem manuscriptPdimOracleProgram (notion : PdimNotion) :
    PolyTimeOracleProgram encBoolTable encNat (AnswersConnectedInfinityPdimBits notion)
      (· = ZeroOnePermanent) := by
  refine connected_polyTimeOracleProgram_of (queries := fun A => [permanentManuscriptPdimRow A])
    (scaledInfinityAdjacencyPdim_mem_SharpP_permutation notion) ?_
      (polyTime_permanentManuscriptPdimDecode notion) ?_ ?_
  · exact ComputableInPolyTime.cons' polyTime_permanentManuscriptPdimRow (ComputableInPolyTime.const [])
  · intro A
    simp only [List.map_cons, List.map_nil, permanentManuscriptPdimDecode, List.getD_cons_zero,
      permanentManuscriptPdimRow]
    rw [manuscriptPdimCoverDecode_correct _ _ (permanentInput_valid A),
      CoverSource.permanentCoverReduction_correct]
  · intro A row hrow G hG
    have hr : row = permanentManuscriptPdimRow A := by simpa using hrow
    rw [hr] at hG
    change G ∈ (List.range _).map (singleQuery _ _) at hG
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hG
    exact singleQuery_connected _ (permanentInput_valid A) _ _

theorem manuscriptPdim_sharpPComplete (notion : PdimNotion) :
    scaledInfinityAdjacencyPdim notion ∈ SharpP adjacencyEncoding ∧
      ∀ (α : Type) (enc : α ↪ List Bool) (f : α → ℕ), f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle
          (bitGraph adjacencyEncoding (scaledInfinityAdjacencyPdim notion)) f enc encNat :=
  ⟨scaledInfinityAdjacencyPdim_mem_SharpP_permutation notion, fun _ _ _ hf =>
    computableInPolyTimeWithGraphOracle
      (sharpPHard_of_permanentOracleProgram hf (manuscriptPdimOracleProgram notion))⟩

end ProbMetricDimProof.Hardness.Unified
