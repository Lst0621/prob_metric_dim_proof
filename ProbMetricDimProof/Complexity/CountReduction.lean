import ProbMetricDimProof.Complexity.VandermondeSolve
import ProbMetricDimProof.Complexity.CoefficientReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

set_option backward.isDefEq.respectTransparency false

/-!
# Counting resolving sets is #P-hard

Query one gadget for each `t = 0, …, N`. Its input is the conflict graph `H` of the matrix, with
every edge repeated `r_t` times and `t` pendants attached to every vertex. The number of resolving
sets is a known constant times the cover weight. Integer division by `4^{r_t |E|}` keeps exactly the
vertex covers, and the resulting values at the points `3 · 16^t / 15^t` determine the numbers of
vertex covers of each size. The covers of size `N - n` are the complements of the permutations.
-/

namespace ProbMetricDimProof.Hardness

open Cslib.Complexity Turing.MultiTapeTM ProbMetricDimProof.Counting ProbMetricDimProof.Graph
open scoped BigOperators CoverInput

/-! ### Pendant inputs -/

/-- `s` with every edge repeated `r` times and `t` pendants on every vertex. Pendant `(x, i)` is
vertex `v + (i + t x)`, and its edge is edge `e r + (i + t x)`. -/
def pendantInput (s : CoverInput) (r t : Nat) : CoverInput where
  v := s.v + s.v * t
  e := s.e * r + s.v * t
  src := (List.range (s.e * r)).map (fun k => s.src.getD (k / r) 0) ++
    (List.range (s.v * t)).map (fun k => k / t)
  dst := (List.range (s.e * r)).map (fun k => s.dst.getD (k / r) 0) ++
    (List.range (s.v * t)).map (fun k => s.v + k)

theorem getD_range_append {β : Type*} (n m : Nat) (f g : Nat → β) (d : β) {k : Nat}
    (hk : k < n + m) :
    ((List.range n).map f ++ (List.range m).map g).getD k d = if k < n then f k else g (k - n) := by
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_map_range _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_map, List.length_range,
      List.getD_map_range _ _ (by omega)]

theorem pendantInput_src (s : CoverInput) (r t : Nat) {k : Nat} (hk : k < s.e * r + s.v * t) :
    (pendantInput s r t).src.getD k 0 =
      if k < s.e * r then s.src.getD (k / r) 0 else (k - s.e * r) / t :=
  getD_range_append _ _ _ _ _ hk

theorem pendantInput_dst (s : CoverInput) (r t : Nat) {k : Nat} (hk : k < s.e * r + s.v * t) :
    (pendantInput s r t).dst.getD k 0 =
      if k < s.e * r then s.dst.getD (k / r) 0 else s.v + (k - s.e * r) :=
  getD_range_append _ _ _ _ _ hk

theorem pendantInput_valid (s : CoverInput) (h : validCoverInput s = true) (r t : Nat) :
    validCoverInput (pendantInput s r t) = true := by
  rw [validCoverInput_spec]
  intro k
  have hs := (validCoverInput_spec s).mp h
  have hk : k.val < s.e * r + s.v * t := k.isLt
  change (pendantInput s r t).src.getD k.val 0 < s.v + s.v * t ∧
    (pendantInput s r t).dst.getD k.val 0 < s.v + s.v * t ∧
      (pendantInput s r t).src.getD k.val 0 ≠ (pendantInput s r t).dst.getD k.val 0
  rw [pendantInput_src s r t hk, pendantInput_dst s r t hk]
  split_ifs with hl
  · have hg : k.val / r < s.e := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hl)
    obtain ⟨h1, h2, h3⟩ := hs ⟨k.val / r, hg⟩
    simp only at h1 h2 h3
    exact ⟨by omega, by omega, h3⟩
  · have hlt : k.val - s.e * r < t * s.v := by
      have hc : s.v * t = t * s.v := Nat.mul_comm _ _
      omega
    have hx : (k.val - s.e * r) / t < s.v := Nat.div_lt_of_lt_mul hlt
    refine ⟨by omega, by omega, ?_⟩
    omega

/-! ### The pendant edge list -/

/-- Vertex `x < v` is `inl x`; vertex `v + (i + t x)` is pendant `inr (x, i)`. -/
def pendantVertexEquiv (v t : Nat) : Fin (v + v * t) ≃ Fin v ⊕ (Fin v × Fin t) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)

/-- Edge `g r + c` is copy `c` of edge `g`; edge `e r + (i + t x)` is the edge of pendant `(x, i)`. -/
def pendantEdgeEquiv (v e r t : Nat) : Fin (e * r + v * t) ≃ (Fin e × Fin r) ⊕ (Fin v × Fin t) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)

theorem pendantInput_endpoints (s : CoverInput) (h : validCoverInput s = true) (r t : Nat) :
    let D := edgeListOfInput (pendantInput s r t) (pendantInput_valid s h r t)
    let D' := pendantList (edgeListOfInput s h) r t
    (∀ k, D'.src (pendantEdgeEquiv s.v s.e r t k) = pendantVertexEquiv s.v t (D.src k)) ∧
    (∀ k, D'.dst (pendantEdgeEquiv s.v s.e r t k) = pendantVertexEquiv s.v t (D.dst k)) := by
  refine ⟨?_, ?_⟩
  · intro k
    rw [← Equiv.symm_apply_eq]
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective k
    apply Fin.ext
    rcases x with a | b
    · have ha := a.isLt
      simp only [pendantEdgeEquiv, pendantVertexEquiv, Equiv.trans_apply, Equiv.symm_trans_apply,
        Equiv.sumCongr_apply, Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.refl_symm,
        Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_symm_apply_castAdd,
        Sum.map_inl, pendantList, Fin.val_castAdd, edgeListOfInput, finProdFinEquiv_symm_apply,
        Fin.coe_divNat]
      rw [pendantInput_src s r t (by omega)]
      simp only [ha, ↓reduceIte]
    · have hb := b.isLt
      simp only [pendantEdgeEquiv, pendantVertexEquiv, Equiv.trans_apply, Equiv.symm_trans_apply,
        Equiv.sumCongr_apply, Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.refl_symm,
        Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        finSumFinEquiv_symm_apply_natAdd, Sum.map_inr, Sum.map_inl, pendantList, Fin.val_castAdd,
        Fin.val_natAdd, edgeListOfInput, finProdFinEquiv_symm_apply, Fin.coe_divNat]
      rw [pendantInput_src s r t (by omega)]
      simp only [show ¬ (s.e * r + b.val < s.e * r) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  · intro k
    rw [← Equiv.symm_apply_eq]
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective k
    apply Fin.ext
    rcases x with a | b
    · have ha := a.isLt
      simp only [pendantEdgeEquiv, pendantVertexEquiv, Equiv.trans_apply, Equiv.symm_trans_apply,
        Equiv.sumCongr_apply, Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.refl_symm,
        Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_symm_apply_castAdd,
        Sum.map_inl, pendantList, Fin.val_castAdd, edgeListOfInput, finProdFinEquiv_symm_apply,
        Fin.coe_divNat]
      rw [pendantInput_dst s r t (by omega)]
      simp only [ha, ↓reduceIte]
    · have hb := b.isLt
      simp only [pendantEdgeEquiv, pendantVertexEquiv, Equiv.trans_apply, Equiv.symm_trans_apply,
        Equiv.sumCongr_apply, Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.refl_symm,
        finSumFinEquiv_apply_right, finSumFinEquiv_symm_apply_natAdd, Sum.map_inr, pendantList,
        Fin.val_natAdd, edgeListOfInput, finProdFinEquiv_symm_apply, finProdFinEquiv_apply_val,
        Fin.coe_divNat, Fin.coe_modNat]
      rw [pendantInput_dst s r t (by omega)]
      simp only [show ¬ (s.e * r + b.val < s.e * r) by omega, ↓reduceIte, Nat.add_sub_cancel_left,
        Nat.mod_add_div]

theorem coverWeight_pendantInput (s : CoverInput) (h : validCoverInput s = true) (r t : Nat) :
    coverWeight (edgeListOfInput (pendantInput s r t) (pendantInput_valid s h r t)) =
      coverWeight (pendantList (edgeListOfInput s h) r t) :=
  coverWeight_congr _ _ (pendantVertexEquiv s.v t) (pendantEdgeEquiv s.v s.e r t)
    (pendantInput_endpoints s h r t).1 (pendantInput_endpoints s h r t).2

theorem coverWeight_copies_one {v e : Nat} (D : EdgeList (Fin v) (Fin e)) :
    coverWeight (D.copies 1) = coverWeight D :=
  coverWeight_congr _ _ (Equiv.refl _) (Equiv.prodUnique (Fin e) (Fin 1)) (fun _ => rfl)
    (fun _ => rfl)

/-! ### Resolving sets of the query tables -/

theorem card_filter_map_equiv {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (e : V ≃ W) (P : Finset V → Prop) (Q : Finset W → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ S, P S ↔ Q (S.map e.toEmbedding)) :
    ((Finset.univ : Finset (Finset V)).filter P).card =
      ((Finset.univ : Finset (Finset W)).filter Q).card := by
  rw [← Finset.card_map (Equiv.finsetCongr e).toEmbedding]
  congr 1
  ext S'
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.finsetCongr_symm, Equiv.finsetCongr_apply, h, Finset.map_map]
  simp

attribute [local instance] Classical.propDecidable in
theorem resolvingSetCount_vertex_of_connected (A : List (List Bool))
    (hc : (adjacencyGraph A).Connected) :
    resolvingSetCount .vertex A =
      ((Finset.univ : Finset (Finset (Fin A.length))).filter
        (vertexSystem (adjacencyGraph A)).Resolving).card := by
  unfold resolvingSetCount resolvingSetTotal
  congr 1
  apply Finset.filter_congr
  intro S _
  rw [← infinityResolving_iff_extendedSystem]
  change (infinityVertexSystem (adjacencyGraph A)).Resolving S ↔ _
  rw [infinityVertexSystem_eq hc]

attribute [local instance] Classical.propDecidable in
theorem resolvingSetCount_edge_of_connected (A : List (List Bool))
    (hc : (adjacencyGraph A).Connected) :
    resolvingSetCount .edge A =
      ((Finset.univ : Finset (Finset (Fin A.length))).filter
        (edgeSystem (adjacencyGraph A)).Resolving).card := by
  unfold resolvingSetCount resolvingSetTotal
  congr 1
  apply Finset.filter_congr
  intro S _
  rw [← infinityResolving_iff_extendedSystem]
  change (infinityEdgeSystem (adjacencyGraph A)).Resolving S ↔ _
  rw [infinityEdgeSystem_eq hc]

attribute [local instance] Classical.propDecidable in
theorem resolvingSetCount_mixed_of_connected (A : List (List Bool))
    (hc : (adjacencyGraph A).Connected) :
    resolvingSetCount .mixed A =
      ((Finset.univ : Finset (Finset (Fin A.length))).filter
        (mixedSystem (adjacencyGraph A)).Resolving).card := by
  unfold resolvingSetCount resolvingSetTotal
  congr 1
  apply Finset.filter_congr
  intro S _
  rw [← infinityResolving_iff_extendedSystem]
  change (infinityMixedSystem (adjacencyGraph A)).Resolving S ↔ _
  rw [infinityMixedSystem_eq hc]

attribute [local instance] Classical.propDecidable in
/-- Resolving sets of the hub-gadget table. -/
theorem resolvingSetCount_gadgetTable {v e : Nat} (D : EdgeList (Fin v) (Fin e)) :
    resolvingSetCount .vertex (gadgetAdjacencyTable (queryParameters D 1 0)) =
      2 * 3 ^ landmarkBase v e 1 * coverWeight D := by
  rw [resolvingSetCount_vertex_of_connected _ (gadgetQuery_connected D 1 0),
    ← card_filter_map_equiv (gadgetQueryIso D 1 0).toEquiv _ _
      (fun S => vertex_resolving_iso (gadgetQueryIso D 1 0) S),
    card_resolving_gadget, coverWeight_copies_one, Nat.add_zero]

/-- The number of fork coordinates of a query with `v` vertices and `e` edges. -/
def forkCoordinateCount (v e : Nat) : Nat := 2 * v + 8 * e + 4

theorem card_forkCoordinate_query (v e : Nat) :
    Fintype.card (ForkCoordinate (Fin v) (Fin e × Fin 1) 0) = forkCoordinateCount v e := by
  rw [card_forkCoordinate]
  simp [forkCoordinateCount]

attribute [local instance] Classical.propDecidable in
/-- Edge resolving sets of the fork table. -/
theorem resolvingSetCount_forkTable_edge {v e : Nat} (D : EdgeList (Fin v) (Fin e)) :
    resolvingSetCount .edge (forkAdjacencyTable (forkQueryParameters D 1 0)) =
      2 ^ (forkCoordinateCount v e + e + 1) * 3 ^ forkCoordinateCount v e * coverWeight D := by
  rw [resolvingSetCount_edge_of_connected _ (forkQuery_connected D 1 0),
    card_filter_map_equiv (forkQueryIso D 1 0).toEquiv _ _
      (fun S => edge_resolving_iso (forkQueryIso D 1 0) S),
    card_edgeResolving_fork, coverWeight_copies_one, card_forkCoordinate_query]
  simp

attribute [local instance] Classical.propDecidable in
/-- Mixed resolving sets of the fork table. -/
theorem resolvingSetCount_forkTable_mixed {v e : Nat} (D : EdgeList (Fin v) (Fin e)) :
    resolvingSetCount .mixed (forkAdjacencyTable (forkQueryParameters D 1 0)) =
      2 ^ (forkCoordinateCount v e + e + 1) * coverWeight D := by
  rw [resolvingSetCount_mixed_of_connected _ (forkQuery_connected D 1 0),
    card_filter_map_equiv (forkQueryIso D 1 0).toEquiv (mixedSystem _).Resolving
      (mixedSystem _).Resolving (fun S => mixed_resolving_iso (forkQueryIso D 1 0) S),
    card_mixedResolving_fork, coverWeight_copies_one, card_forkCoordinate_query]
  simp

/-! ### Decoding -/

/-- The number of vertex covers of size `k`. -/
def coverCount {α ε : Type*} [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε]
    (H : EdgeList α ε) (k : Nat) : Nat :=
  ((Finset.univ : Finset (Finset α)).filter fun Y => H.IsVertexCover Y ∧ Y.card = k).card

/-- The value at point `t`: the cover weight, then only the vertex covers, then `/ 15^{tN}`. -/
def countValue (N e t const answer : Nat) : Rat :=
  ((answer / const / 4 ^ (pendantCopies N t * e) : Nat) : Rat) / (((15 ^ t) ^ N : Nat) : Rat)

theorem countValue_eq (s : CoverInput) (h : validCoverInput s = true) (t const : Nat)
    (hconst : 0 < const) :
    countValue s.v s.e t const (const * coverWeight (edgeListOfInput
        (pendantInput s (pendantCopies s.v t) t) (pendantInput_valid s h _ t))) =
      ∑ k ∈ Finset.range (s.v + 1), (coverCount (edgeListOfInput s h) k : Rat) *
        coverPoint t ^ k := by
  have hr : 3 ^ pendantCopies s.v t * (3 * 16 ^ t + 15 ^ t) ^ Fintype.card (Fin s.v) <
      4 ^ pendantCopies s.v t := by
    rw [Fintype.card_fin]
    exact pendantCopies_spec s.v t
  have hdiv := coverWeight_pendant_div (edgeListOfInput s h) (pendantCopies s.v t) t hr
  rw [sum_covers_by_size, Fintype.card_fin, Fintype.card_fin] at hdiv
  rw [countValue, Nat.mul_div_cancel_left _ hconst, coverWeight_pendantInput s h, hdiv]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ s.v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h15 : ((15 : Rat) ^ t) ≠ 0 := by positivity
  rw [coverPoint, coverCount]
  push_cast
  rw [div_pow, mul_div_assoc, mul_div_assoc]
  congr 1
  rw [show s.v = k + (s.v - k) by omega, pow_add, Nat.add_sub_cancel_left]
  field_simp

/-- The covers of size `N - n` count the permutations; the degenerate shapes need no profile. -/
theorem decodePermanent_coverCounts (A : List (List Bool)) :
    decodePermanent A (List.ofFn fun k : Fin ((trueCells A).length + 1) =>
      (coverCount (conflictEdgeList A) k : Rat)) = ZeroOnePermanent A := by
  unfold decodePermanent
  split_ifs with hlt hzero
  · exact (permanent_eq_zero_of_lt A hlt).symm
  · rw [List.length_eq_zero_iff.mp hzero]
    decide
  · have hk : (trueCells A).length - A.length < (List.ofFn fun k : Fin ((trueCells A).length + 1) =>
        (coverCount (conflictEdgeList A) k : Rat)).length := by
      simp only [List.length_ofFn]
      omega
    rw [List.getD_eq_getElem _ _ hk, List.getElem_ofFn]
    simp only [Rat.num_natCast, Int.toNat_natCast]
    unfold coverCount
    exact card_conflictCovers_eq_permanent A (by omega)

/-- The value at point `t` read from the answer row. -/
def countValueAt (const : Nat → Nat → Nat) (A : List (List Bool)) (answers : List (List Nat))
    (t : Nat) : Rat :=
  countValue (permanentCoverInput A).v (permanentCoverInput A).e t
    (const (pendantInput (permanentCoverInput A) (pendantCopies (permanentCoverInput A).v t) t).v
      (pendantInput (permanentCoverInput A) (pendantCopies (permanentCoverInput A).v t) t).e)
    ((answers.getD 0 []).getD t 0)

/-- Recover the cover counts by size and read the permanent. -/
def countDecode (const : Nat → Nat → Nat) (A : List (List Bool)) (answers : List (List Nat)) :
    Nat :=
  decodePermanent A (solveCoverCounts (permanentCoverInput A).v
    ((List.range ((permanentCoverInput A).v + 1)).map (countValueAt const A answers)))

/-! ### Queries -/

/-- One query per `t = 0, …, N`, on the pendant input. -/
def countRow (query : CoverInput → Nat → Nat → List (List Bool)) (s : CoverInput) :
    List (List (List Bool)) :=
  profileQueryRow (fun s _ => s.v + 1)
    (fun s _ t => query (pendantInput s (pendantCopies s.v t) t) 1 0) s 0

def countQueries (query : CoverInput → Nat → Nat → List (List Bool)) (A : List (List Bool)) :
    List (List (List (List Bool))) :=
  List.replicate 1 (countRow query (permanentCoverInput A))

theorem countDecode_correct (notion : PdimNotion) (query : CoverInput → Nat → Nat → List (List Bool))
    (const : Nat → Nat → Nat) (hpos : ∀ v e, 0 < const v e)
    (hanswer : ∀ (s : CoverInput) (h : validCoverInput s = true),
      resolvingSetCount notion (query s 1 0) = const s.v s.e * coverWeight (edgeListOfInput s h))
    (A : List (List Bool)) :
    countDecode const A ((countQueries query A).map (List.map (resolvingSetCount notion))) =
      ZeroOnePermanent A := by
  set s := permanentCoverInput A
  have hs : validCoverInput s = true := graphCoverInput_valid (trueCells A).length (cellConflictAdj A)
  have hvalues : (List.range (s.v + 1)).map (countValueAt const A
      ((countQueries query A).map (List.map (resolvingSetCount notion)))) =
      List.ofFn fun t : Fin (s.v + 1) =>
        ∑ k ∈ Finset.range (s.v + 1), (coverCount (edgeListOfInput s hs) k : Rat) *
          coverPoint t ^ k := by
    rw [map_range_eq_ofFn]
    congr 1
    funext t
    have ht : t.val < s.v + 1 := t.isLt
    simp only [countValueAt, countQueries, countRow, profileQueryRow, List.replicate_succ,
      List.replicate_zero,
      List.map_cons, List.map_nil, List.getD_cons_zero, List.map_map]
    rw [List.getD_map_range _ _ ht]
    simp only [Function.comp_apply]
    rw [hanswer _ (pendantInput_valid s hs _ t)]
    exact countValue_eq s hs t _ (hpos _ _)
  unfold countDecode
  rw [hvalues, solveCoverCounts_eq]
  exact decodePermanent_coverCounts A

theorem countQueries_connected (query : CoverInput → Nat → Nat → List (List Bool))
    (hconn : ∀ (s : CoverInput), validCoverInput s = true → (adjacencyGraph (query s 1 0)).Connected)
    (A : List (List Bool)) :
    ∀ row ∈ countQueries query A, ∀ G ∈ row, (adjacencyGraph G).Connected := by
  intro row hrow G hG
  rw [countQueries, List.mem_replicate] at hrow
  rw [hrow.2] at hG
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hG
  exact hconn _ (pendantInput_valid _
    (graphCoverInput_valid (trueCells A).length (cellConflictAdj A)) _ t)

/-! ### Polynomial time -/

@[fun_prop]
theorem polyTime_pendantInput :
    ComputableInPolyTime (fun p : CoverInput × (Nat × Nat) => pendantInput p.1 p.2.1 p.2.2)
      (encProd CoverInput.enc (encProd encUnary encUnary)) CoverInput.enc := by
  unfold pendantInput
  fun_prop

@[fun_prop]
theorem polyTime_pendantCopies :
    ComputableInPolyTime (fun p : Nat × Nat => pendantCopies p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  unfold pendantCopies
  fun_prop

theorem polyTime_countQueries {query : CoverInput → Nat → Nat → List (List Bool)}
    (hquery : ComputableInPolyTime (fun p : CoverInput × (Nat × Nat) => query p.1 p.2.1 p.2.2)
      (encProd CoverInput.enc (encProd encUnary encUnary)) adjacencyEncoding) :
    ComputableInPolyTime (countQueries query) encBoolTable (batchEncoding adjacencyEncoding) := by
  have hp : ComputableInPolyTime
      (fun p : CoverInput × (Nat × Nat) =>
        (pendantInput p.1 (pendantCopies p.1.v p.2.2) p.2.2, ((1 : Nat), (0 : Nat))))
      (encProd CoverInput.enc (encProd encUnary encUnary))
      (encProd CoverInput.enc (encProd encUnary encUnary)) := by
    fun_prop
  have hrow0 := polyTime_profileQueryRow (size := fun s _ => s.v + 1)
    (query := fun s _ t => query (pendantInput s (pendantCopies s.v t) t) 1 0) (by fun_prop)
    (hquery.comp hp)
  have hrow : ComputableInPolyTime (fun A => countRow query (permanentCoverInput A))
      encBoolTable (encList adjacencyEncoding) := by
    have h := hrow0.comp (polyTime_permanentCoverInput.prod (ComputableInPolyTime.const 0))
    exact h
  unfold countQueries
  exact ComputableInPolyTime.replicate (ComputableInPolyTime.const 1) hrow

abbrev countValueEncoding :=
  encProd (encProd (encProd encUnary encUnary) encUnary) (encProd encNat encNat)

@[fun_prop]
theorem polyTime_countValue :
    ComputableInPolyTime
      (fun p : ((Nat × Nat) × Nat) × (Nat × Nat) => countValue p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      countValueEncoding encRat := by
  have hans : ComputableInPolyTime (fun p : ((Nat × Nat) × Nat) × (Nat × Nat) => p.2.2)
      countValueEncoding encNat := by fun_prop
  have hc : ComputableInPolyTime (fun p : ((Nat × Nat) × Nat) × (Nat × Nat) => p.2.1)
      countValueEncoding encNat := by fun_prop
  have hq := ComputableInPolyTime.binary_div' hans hc
  have hexp : ComputableInPolyTime
      (fun p : ((Nat × Nat) × Nat) × (Nat × Nat) => pendantCopies p.1.1.1 p.1.2 * p.1.1.2)
      countValueEncoding encUnary := by fun_prop
  have hfour := ComputableInPolyTime.binary_pow'
    (ComputableInPolyTime.const (encIn := countValueEncoding) (encOut := encNat) 4) hexp
  have hnum := ComputableInPolyTime.binary_div' hq hfour
  have ht : ComputableInPolyTime (fun p : ((Nat × Nat) × Nat) × (Nat × Nat) => p.1.2)
      countValueEncoding encUnary := by fun_prop
  have hN : ComputableInPolyTime (fun p : ((Nat × Nat) × Nat) × (Nat × Nat) => p.1.1.1)
      countValueEncoding encUnary := by fun_prop
  have hbase := ComputableInPolyTime.binary_pow'
    (ComputableInPolyTime.const (encIn := countValueEncoding) (encOut := encNat) 15) ht
  have hden := ComputableInPolyTime.binary_pow' hbase hN
  have hnumQ := polyTime_ratNatCast.comp hnum
  have hdenQ := polyTime_ratNatCast.comp hden
  unfold countValue
  exact ComputableInPolyTime.rat_div' hnumQ hdenQ

abbrev countDecodeEncoding := encProd encBoolTable (encList (encList encNat))

theorem polyTime_countValueAt {const : Nat → Nat → Nat}
    (hconst : ComputableInPolyTime (fun p : Nat × Nat => const p.1 p.2)
      (encProd encUnary encUnary) encNat) :
    ComputableInPolyTime (fun q : (List (List Bool) × List (List Nat)) × Nat =>
      countValueAt const q.1.1 q.1.2 q.2) (encProd countDecodeEncoding encUnary) encRat := by
  have hS : ComputableInPolyTime (fun q : (List (List Bool) × List (List Nat)) × Nat =>
      permanentCoverInput q.1.1) (encProd countDecodeEncoding encUnary) CoverInput.enc := by
    have h := polyTime_permanentCoverInput.comp
      ((ComputableInPolyTime.fst encBoolTable (encList (encList encNat))).comp
        (ComputableInPolyTime.fst countDecodeEncoding encUnary))
    exact h
  have hpv : ComputableInPolyTime (fun q : (List (List Bool) × List (List Nat)) × Nat =>
      (pendantInput (permanentCoverInput q.1.1) (pendantCopies (permanentCoverInput q.1.1).v q.2) q.2).v)
      (encProd countDecodeEncoding encUnary) encUnary := by fun_prop
  have hpe : ComputableInPolyTime (fun q : (List (List Bool) × List (List Nat)) × Nat =>
      (pendantInput (permanentCoverInput q.1.1) (pendantCopies (permanentCoverInput q.1.1).v q.2) q.2).e)
      (encProd countDecodeEncoding encUnary) encUnary := by fun_prop
  have hc := hconst.comp (hpv.prod hpe)
  have hentry : ComputableInPolyTime (fun q : (List (List Bool) × List (List Nat)) × Nat =>
      ((q.1.2.getD 0 []).getD q.2 0)) (encProd countDecodeEncoding encUnary) encNat := by
    fun_prop
  have hsv : ComputableInPolyTime (fun q : (List (List Bool) × List (List Nat)) × Nat =>
      (permanentCoverInput q.1.1).v) (encProd countDecodeEncoding encUnary) encUnary := by fun_prop
  have hse : ComputableInPolyTime (fun q : (List (List Bool) × List (List Nat)) × Nat =>
      (permanentCoverInput q.1.1).e) (encProd countDecodeEncoding encUnary) encUnary := by fun_prop
  have ht : ComputableInPolyTime (fun q : (List (List Bool) × List (List Nat)) × Nat => q.2)
      (encProd countDecodeEncoding encUnary) encUnary := ComputableInPolyTime.snd _ _
  have h := polyTime_countValue.comp (((hsv.prod hse).prod ht).prod (hc.prod hentry))
  exact h

theorem polyTime_countRange :
    ComputableInPolyTime (fun p : List (List Bool) × List (List Nat) =>
      List.range ((permanentCoverInput p.1).v + 1)) countDecodeEncoding (encList encUnary) := by
  have hs := polyTime_permanentCoverInput.comp
    (ComputableInPolyTime.fst encBoolTable (encList (encList encNat)))
  have hv : ComputableInPolyTime (fun p : List (List Bool) × List (List Nat) =>
      (permanentCoverInput p.1).v + 1) countDecodeEncoding encUnary := by fun_prop
  exact ComputableInPolyTime.unary_range' hv

theorem polyTime_countValues {const : Nat → Nat → Nat}
    (hconst : ComputableInPolyTime (fun p : Nat × Nat => const p.1 p.2)
      (encProd encUnary encUnary) encNat) :
    ComputableInPolyTime (fun p : List (List Bool) × List (List Nat) =>
      (List.range ((permanentCoverInput p.1).v + 1)).map (countValueAt const p.1 p.2))
      countDecodeEncoding (encList encRat) := by
  apply ComputableInPolyTime.mapWithInput (encA := encUnary)
  · exact polyTime_countRange
  · exact polyTime_countValueAt hconst

theorem polyTime_countDecode {const : Nat → Nat → Nat}
    (hconst : ComputableInPolyTime (fun p : Nat × Nat => const p.1 p.2)
      (encProd encUnary encUnary) encNat) :
    ComputableInPolyTime (fun p : List (List Bool) × List (List Nat) => countDecode const p.1 p.2)
      (encProd encBoolTable (encList (encList encNat))) encNat := by
  have hA := ComputableInPolyTime.fst encBoolTable (encList (encList encNat))
  have hs := polyTime_permanentCoverInput.comp hA
  have hv : ComputableInPolyTime (fun p : List (List Bool) × List (List Nat) =>
      (permanentCoverInput p.1).v) countDecodeEncoding encUnary := by fun_prop
  have hsolve : ComputableInPolyTime (fun p : List (List Bool) × List (List Nat) =>
      solveCoverCounts (permanentCoverInput p.1).v
        ((List.range ((permanentCoverInput p.1).v + 1)).map (countValueAt const p.1 p.2)))
      countDecodeEncoding (encList encRat) := by
    have h := polyTime_solveCoverCounts.comp (hv.prod (polyTime_countValues hconst))
    exact h
  unfold countDecode
  apply polyTime_decodePermanent.comp (g := fun p : List (List Bool) × List (List Nat) =>
    (p.1, solveCoverCounts (permanentCoverInput p.1).v
      ((List.range ((permanentCoverInput p.1).v + 1)).map (countValueAt const p.1 p.2))))
  exact hA.prod hsolve

/-! ### The oracle programs -/

theorem countPermanent_polyTimeOracleProgram_of (notion : PdimNotion)
    (query : CoverInput → Nat → Nat → List (List Bool)) (const : Nat → Nat → Nat)
    (hquery : ComputableInPolyTime (fun p : CoverInput × (Nat × Nat) => query p.1 p.2.1 p.2.2)
      (encProd CoverInput.enc (encProd encUnary encUnary)) adjacencyEncoding)
    (hconst : ComputableInPolyTime (fun p : Nat × Nat => const p.1 p.2)
      (encProd encUnary encUnary) encNat)
    (hpos : ∀ v e, 0 < const v e)
    (hanswer : ∀ (s : CoverInput) (h : validCoverInput s = true),
      resolvingSetCount notion (query s 1 0) = const s.v s.e * coverWeight (edgeListOfInput s h))
    (hconn : ∀ (s : CoverInput), validCoverInput s = true →
      (adjacencyGraph (query s 1 0)).Connected) :
    PolyTimeOracleProgram encBoolTable encNat (AnswersConnectedGraphBits (resolvingSetCount notion))
      (· = ZeroOnePermanent) :=
  connected_polyTimeOracleProgram_of (resolvingSetCount_mem_SharpP notion)
    (polyTime_countQueries hquery) (polyTime_countDecode hconst)
    (countDecode_correct notion query const hpos hanswer) (countQueries_connected query hconn)

/-- The hub-gadget query and its constant. -/
def vertexCountQuery (s : CoverInput) (r j : Nat) : List (List Bool) :=
  gadgetAdjacencyTable (coverQueryParameters s r j)

def vertexCountConst (v e : Nat) : Nat := 2 * 3 ^ landmarkBase v e 1

/-- The fork query; the edge and mixed constants differ. -/
def forkCountQuery (s : CoverInput) (r j : Nat) : List (List Bool) :=
  forkAdjacencyTable (forkCoverQueryParameters s r j)

def edgeCountConst (v e : Nat) : Nat :=
  2 ^ (forkCoordinateCount v e + e + 1) * 3 ^ forkCoordinateCount v e

def mixedCountConst (v e : Nat) : Nat := 2 ^ (forkCoordinateCount v e + e + 1)

theorem countPermanent_polyTimeOracleProgram (notion : PdimNotion) :
    PolyTimeOracleProgram encBoolTable encNat (AnswersConnectedGraphBits (resolvingSetCount notion))
      (· = ZeroOnePermanent) := by
  cases notion with
  | vertex =>
    refine countPermanent_polyTimeOracleProgram_of .vertex vertexCountQuery vertexCountConst
      ?_ ?_ (fun _ _ => by unfold vertexCountConst; positivity) ?_ ?_
    · unfold vertexCountQuery
      exact polyTime_gadgetAdjacencyTable.comp polyTime_coverQueryParameters
    · unfold vertexCountConst landmarkBase
      fun_prop
    · intro s h
      rw [vertexCountQuery, coverQueryParameters_eq s h, resolvingSetCount_gadgetTable]
      rfl
    · intro s h
      rw [vertexCountQuery, coverQueryParameters_eq s h]
      exact gadgetQuery_connected _ 1 0
  | edge =>
    refine countPermanent_polyTimeOracleProgram_of .edge forkCountQuery edgeCountConst
      ?_ ?_ (fun _ _ => by unfold edgeCountConst; positivity) ?_ ?_
    · unfold forkCountQuery
      exact polyTime_forkAdjacencyTable.comp polyTime_forkCoverQueryParameters
    · unfold edgeCountConst forkCoordinateCount
      fun_prop
    · intro s h
      rw [forkCountQuery, forkCoverQueryParameters_eq s h, resolvingSetCount_forkTable_edge]
      rfl
    · intro s h
      rw [forkCountQuery, forkCoverQueryParameters_eq s h]
      exact forkQuery_connected _ 1 0
  | mixed =>
    refine countPermanent_polyTimeOracleProgram_of .mixed forkCountQuery mixedCountConst
      ?_ ?_ (fun _ _ => by unfold mixedCountConst; positivity) ?_ ?_
    · unfold forkCountQuery
      exact polyTime_forkAdjacencyTable.comp polyTime_forkCoverQueryParameters
    · unfold mixedCountConst forkCoordinateCount
      fun_prop
    · intro s h
      rw [forkCountQuery, forkCoverQueryParameters_eq s h, resolvingSetCount_forkTable_mixed]
      rfl
    · intro s h
      rw [forkCountQuery, forkCoverQueryParameters_eq s h]
      exact forkQuery_connected _ 1 0

theorem resolvingSetCount_sharpPHard (notion : PdimNotion) {α : Type} {enc : α ↪ List Bool}
    {f : α → Nat} (hf : f ∈ SharpP enc) :
    ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding (resolvingSetCount notion))
      f enc encNat :=
  computableInPolyTimeWithGraphOracle
    (sharpPHard_of_permanentOracleProgram hf (countPermanent_polyTimeOracleProgram notion))

/-- **Counting resolving sets is #P-complete**, for each notion, under CSLib's polynomial-time
bit-oracle reductions. -/
theorem resolvingSetCount_sharpPComplete (notion : PdimNotion) :
    resolvingSetCount notion ∈ SharpP adjacencyEncoding ∧
      ∀ (α : Type) (enc : α ↪ List Bool) (f : α → Nat), f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle (bitGraph adjacencyEncoding (resolvingSetCount notion))
          f enc encNat :=
  ⟨resolvingSetCount_mem_SharpP notion, fun _ _ _ hf => resolvingSetCount_sharpPHard notion hf⟩

end ProbMetricDimProof.Hardness
