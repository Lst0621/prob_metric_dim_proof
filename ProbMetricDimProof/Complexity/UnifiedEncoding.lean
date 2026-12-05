import ProbMetricDimProof.Complexity.UnifiedProfile
import ProbMetricDimProof.Complexity.ForkCoverReduction

set_option backward.isDefEq.respectTransparency false

/-! Polynomial-time adjacency queries for the shared resolving gadget. -/

namespace ProbMetricDimProof.Hardness.Unified

open Turing.MultiTapeTM ProbMetricDimProof.Counting ProbMetricDimProof.Graph SimpleGraph
open scoped CoverInput GadgetParameters RawForkCore RawForkCoordinate RawForkVertex

private abbrev rawAnchor (x : Nat) (copy side : Bool) : RawForkCoordinate :=
  ⟨if side then 1 else 0, rawForkChoice x copy, {}, 0⟩
private abbrev rawShield (x : Nat) (copy : Bool) : RawForkCoordinate :=
  ⟨2, rawForkChoice x copy, {}, 0⟩
private abbrev rawTest (g r : Nat) : RawForkCoordinate :=
  ⟨3, rawForkCentre g r, {}, 0⟩
private abbrev rawSpare (j : Nat) : RawForkCoordinate := ⟨4, {}, {}, j⟩

private def rawChoices (p : GadgetParameters) : List (Nat × Bool) :=
  (List.range p.v).product forkBools
private def rawTests (p : GadgetParameters) : List (Nat × Nat) :=
  (List.range p.e).product (List.range p.r)

private def rawCentres (p : GadgetParameters) : List RawForkCoordinate :=
  ((rawChoices p).product forkBools).map (fun x => rawAnchor x.1.1 x.1.2 x.2) ++
    (rawChoices p).map (fun x => rawShield x.1 x.2) ++
    (rawTests p).map (fun g => rawTest g.1 g.2) ++
    (List.range (p.m + 2)).map rawSpare

private def rawVertices (p : GadgetParameters) : List RawForkVertex :=
  {} :: ((rawCentres p).map rawForkLandmark ++
    (rawChoices p).map (fun x => rawForkCoreVertex (rawForkChoice x.1 x.2)) ++
    ((rawTests p).product forkBools).map (fun x => rawForkCoreVertex (rawForkArm x.1.1 x.1.2 x.2)) ++
    ((rawCentres p).product forkBools).map (fun x => rawForkLeaf x.1 x.2))

private def rawIncident (p : GadgetParameters) (g x : Nat) : Bool :=
  decide (x = p.src.getD g 0 ∨ x = p.dst.getD g 0)

private def rawSpoke (p : GadgetParameters) (u v : RawForkVertex) : Bool :=
  if u.kind = 0 ∧ v.kind = 1 then true
  else if u.kind = 1 ∧ v.kind = 2 then decide (u.coordinate = v.coordinate)
  else if u.kind = 1 ∧ u.coordinate.kind = 2 ∧ v.kind = 1 ∧ v.coordinate.kind ≤ 1 then
    decide (u.coordinate.core = v.coordinate.core)
  else if u.kind = 3 ∧ u.core.kind = 0 ∧ v.kind = 1 ∧ v.coordinate.kind ≤ 1 then
    decide (u.core = v.coordinate.core)
  else if u.kind = 3 ∧ u.core.kind = 1 ∧ v.kind = 1 ∧ v.coordinate.kind = 3 then
    decide (u.core.edge = v.coordinate.core.edge ∧ u.core.copy = v.coordinate.core.copy)
  else if u.kind = 3 ∧ u.core.kind = 1 ∧ v.kind = 1 ∧ v.coordinate.kind = 2 then
    rawIncident p u.core.edge v.coordinate.core.vertex
  else if u.kind = 3 ∧ u.core.kind = 1 ∧ u.core.flag ∧ v.kind = 3 ∧ v.core.kind = 0 then
    rawIncident p u.core.edge v.core.vertex
  else false

private def rawAdj (p : GadgetParameters) (u v : RawForkVertex) : Bool :=
  rawSpoke p u v || rawSpoke p v u

def adjacencyTable (p : GadgetParameters) : List (List Bool) :=
  (rawVertices p).map fun u => (rawVertices p).map fun v => rawAdj p u v

private theorem adjacencyTable_length (p : GadgetParameters) :
    (adjacencyTable p).length = (rawVertices p).length := List.length_map _

@[fun_prop] private theorem polyTime_rawAnchor :
    ComputableInPolyTime (fun p : (Nat × Bool) × Bool => rawAnchor p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBool) encBool) RawForkCoordinate.enc := by fun_prop
@[fun_prop] private theorem polyTime_rawShield :
    ComputableInPolyTime (fun p : Nat × Bool => rawShield p.1 p.2)
      (encProd encUnary encBool) RawForkCoordinate.enc := by fun_prop
@[fun_prop] private theorem polyTime_rawTest :
    ComputableInPolyTime (fun p : Nat × Nat => rawTest p.1 p.2)
      (encProd encUnary encUnary) RawForkCoordinate.enc := by fun_prop
@[fun_prop] private theorem polyTime_rawSpare :
    ComputableInPolyTime rawSpare encUnary RawForkCoordinate.enc := by fun_prop

@[fun_prop] private theorem polyTime_rawChoices :
    ComputableInPolyTime rawChoices GadgetParameters.enc (encList (encProd encUnary encBool)) := by
  unfold rawChoices
  fun_prop
@[fun_prop] private theorem polyTime_rawTests :
    ComputableInPolyTime rawTests GadgetParameters.enc (encList (encProd encUnary encUnary)) := by
  unfold rawTests
  fun_prop
@[fun_prop] private theorem polyTime_rawCentres :
    ComputableInPolyTime rawCentres GadgetParameters.enc (encList RawForkCoordinate.enc) := by
  unfold rawCentres
  fun_prop
set_option maxHeartbeats 1200000 in
@[fun_prop] private theorem polyTime_rawVertices :
    ComputableInPolyTime rawVertices GadgetParameters.enc (encList RawForkVertex.enc) := by
  unfold rawVertices
  fun_prop
@[fun_prop] private theorem polyTime_rawIncident :
    ComputableInPolyTime (fun p : GadgetParameters × (Nat × Nat) => rawIncident p.1 p.2.1 p.2.2)
      (encProd GadgetParameters.enc (encProd encUnary encUnary)) encBool := by
  unfold rawIncident
  fun_prop
@[fun_prop] private theorem polyTime_rawSpoke :
    ComputableInPolyTime (fun p : GadgetParameters × (RawForkVertex × RawForkVertex) =>
      rawSpoke p.1 p.2.1 p.2.2)
      (encProd GadgetParameters.enc (encProd RawForkVertex.enc RawForkVertex.enc)) encBool := by
  unfold rawSpoke
  fun_prop (config := { maxSteps := 4096 })
@[fun_prop] private theorem polyTime_rawAdj :
    ComputableInPolyTime (fun p : GadgetParameters × (RawForkVertex × RawForkVertex) =>
      rawAdj p.1 p.2.1 p.2.2)
      (encProd GadgetParameters.enc (encProd RawForkVertex.enc RawForkVertex.enc)) encBool := by
  unfold rawAdj
  fun_prop
@[fun_prop] theorem polyTime_adjacencyTable :
    ComputableInPolyTime adjacencyTable GadgetParameters.enc adjacencyEncoding := by
  unfold adjacencyTable adjacencyEncoding
  fun_prop

private abbrev typedChoices (p : GadgetParameters) := (List.finRange p.v).product forkBools
private abbrev typedTests (p : GadgetParameters) := (List.finRange p.e).product (List.finRange p.r)

private def typedCentres (p : GadgetParameters) : List (PairedCentre (Fin p.v) (Fin p.e × Fin p.r) p.m) :=
  (forkSumList ((typedChoices p).product forkBools)
    (forkSumList (typedChoices p) (forkSumList (typedTests p) (List.finRange (p.m + 2))))).map centreLayout

private def typedVertices (p : GadgetParameters) : List (PairedVertex (Fin p.v) (Fin p.e × Fin p.r) p.m) :=
  forkSumList ((forkOptionList (forkSumList (typedCentres p)
    (forkSumList (typedChoices p) ((typedTests p).product forkBools)))).map coreLayout)
    ((typedCentres p).product forkBools)

private theorem typedVertices_nodup (p : GadgetParameters) : (typedVertices p).Nodup := by
  have hX := (List.nodup_finRange p.v).product forkBools_nodup
  have hE := (List.nodup_finRange p.e).product (List.nodup_finRange p.r)
  have hC : (typedCentres p).Nodup :=
    (forkSumList_nodup (hX.product forkBools_nodup)
      (forkSumList_nodup hX (forkSumList_nodup hE (List.nodup_finRange _)))).map centreLayout.injective
  exact forkSumList_nodup ((forkOptionList_nodup (forkSumList_nodup hC
    (forkSumList_nodup hX (hE.product forkBools_nodup)))).map coreLayout.injective)
    (hC.product forkBools_nodup)

private theorem typedVertices_complete (p : GadgetParameters) : ∀ v, v ∈ typedVertices p := by
  have hX : ∀ x, x ∈ typedChoices p := forkProductList_complete (by simp) forkBools_complete
  have hE : ∀ g, g ∈ typedTests p := forkProductList_complete (by simp) (by simp)
  have hC : ∀ c, c ∈ typedCentres p := fun c => List.mem_map.mpr
    ⟨centreLayout.symm c, forkSumList_complete (forkProductList_complete hX forkBools_complete)
      (forkSumList_complete hX (forkSumList_complete hE (by simp))) _, centreLayout.apply_symm_apply c⟩
  have hCore : ∀ c, c ∈ (forkOptionList (forkSumList (typedCentres p)
      (forkSumList (typedChoices p) ((typedTests p).product forkBools)))).map (coreLayout (m := p.m)) :=
    fun c => List.mem_map.mpr ⟨coreLayout.symm c, forkOptionList_complete
      (forkSumList_complete hC (forkSumList_complete hX (forkProductList_complete hE forkBools_complete))) _,
        coreLayout.apply_symm_apply c⟩
  exact forkSumList_complete hCore (forkProductList_complete hC forkBools_complete)

private def eraseCentre {v e r m : Nat} : PairedCentre (Fin v) (Fin e × Fin r) m → RawForkCoordinate
  | .anchor (x, b) a => rawAnchor x.val b a
  | .shield (x, b) => rawShield x.val b
  | .test (g, r') => rawTest g.val r'.val
  | .spare j => rawSpare j.val

private def eraseVertex {v e r m : Nat} : PairedVertex (Fin v) (Fin e × Fin r) m → RawForkVertex
  | .inl .hub => {}
  | .inl (.centre c) => rawForkLandmark (eraseCentre c)
  | .inl (.choice (x, b)) => rawForkCoreVertex (rawForkChoice x.val b)
  | .inl (.probe (g, r') b) => rawForkCoreVertex (rawForkArm g.val r'.val b)
  | .inr (c, b) => rawForkLeaf (eraseCentre c) b

private theorem map_product {X Y Z W : Type*} (xs : List X) (ys : List Y) (f : X → Z) (g : Y → W) :
    (xs.product ys).map (Prod.map f g) = (xs.map f).product (ys.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs _ => simp [List.product, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]

private theorem map_eraseChoices (p : GadgetParameters) :
    (typedChoices p).map (Prod.map Fin.val id) = rawChoices p := by
  simp [typedChoices, rawChoices, map_product, List.map_coe_finRange_eq_range]

private theorem map_eraseTests (p : GadgetParameters) :
    (typedTests p).map (Prod.map Fin.val Fin.val) = rawTests p := by
  simp [typedTests, rawTests, map_product, List.map_coe_finRange_eq_range]

private theorem map_eraseCentres (p : GadgetParameters) : (typedCentres p).map eraseCentre = rawCentres p := by
  simp only [typedCentres, rawCentres, List.map_map, forkSumList, List.map_append,
    Function.comp_def, centreLayout, Equiv.coe_fn_mk, eraseCentre, List.append_assoc]
  rw [show ((typedChoices p).product forkBools).map (fun x => rawAnchor x.1.1.val x.1.2 x.2) =
      ((rawChoices p).product forkBools).map (fun x => rawAnchor x.1.1 x.1.2 x.2) by
    change List.map ((fun x : (Nat × Bool) × Bool => rawAnchor x.1.1 x.1.2 x.2) ∘
      Prod.map (Prod.map Fin.val id) id) _ = _
    rw [← List.map_map, map_product, map_eraseChoices, List.map_id_fun, id_eq]]
  rw [show (typedChoices p).map (fun x => rawShield x.1.val x.2) =
      (rawChoices p).map (fun x => rawShield x.1 x.2) by
    change List.map ((fun x : Nat × Bool => rawShield x.1 x.2) ∘ Prod.map Fin.val id) _ = _
    rw [← List.map_map, map_eraseChoices]]
  rw [show (typedTests p).map (fun x => rawTest x.1.val x.2.val) =
      (rawTests p).map (fun x => rawTest x.1 x.2) by
    change List.map ((fun x : Nat × Nat => rawTest x.1 x.2) ∘ Prod.map Fin.val Fin.val) _ = _
    rw [← List.map_map, map_eraseTests]]
  rw [fork_map_finRange]

private theorem map_eraseVertices (p : GadgetParameters) : (typedVertices p).map eraseVertex = rawVertices p := by
  simp only [typedVertices, rawVertices, forkSumList, forkOptionList, List.map_map, List.map_append,
    List.map_cons, Function.comp_def, coreLayout, Equiv.coe_fn_mk, eraseVertex, List.append_assoc]
  rw [show (typedCentres p).map (fun c => rawForkLandmark (eraseCentre c)) =
      (rawCentres p).map rawForkLandmark by
    rw [← map_eraseCentres, List.map_map]; rfl]
  rw [show (typedChoices p).map (fun x => rawForkCoreVertex (rawForkChoice x.1.val x.2)) =
      (rawChoices p).map (fun x => rawForkCoreVertex (rawForkChoice x.1 x.2)) by
    change List.map ((fun x : Nat × Bool => rawForkCoreVertex (rawForkChoice x.1 x.2)) ∘
      Prod.map Fin.val id) _ = _
    rw [← List.map_map, map_eraseChoices]]
  rw [show ((typedTests p).product forkBools).map (fun x => rawForkCoreVertex (rawForkArm x.1.1.val x.1.2.val x.2)) =
      ((rawTests p).product forkBools).map (fun x => rawForkCoreVertex (rawForkArm x.1.1 x.1.2 x.2)) by
    change List.map ((fun x : (Nat × Nat) × Bool => rawForkCoreVertex (rawForkArm x.1.1 x.1.2 x.2)) ∘
      Prod.map (Prod.map Fin.val Fin.val) id) _ = _
    rw [← List.map_map, map_product, map_eraseTests, List.map_id_fun, id_eq]]
  rw [show ((typedCentres p).product forkBools).map (fun x => rawForkLeaf (eraseCentre x.1) x.2) =
      ((rawCentres p).product forkBools).map (fun x => rawForkLeaf x.1 x.2) by
    change List.map ((fun x : RawForkCoordinate × Bool => rawForkLeaf x.1 x.2) ∘
      Prod.map eraseCentre id) _ = _
    rw [← List.map_map, map_product, map_eraseCentres, List.map_id_fun, id_eq]]
  simp only [List.cons_append, List.append_assoc]

def query (s : CoverInput) (r j : Nat) : List (List Bool) :=
  adjacencyTable (forkCoverQueryParameters s r j)

theorem polyTime_query : ComputableInPolyTime
    (fun p : CoverInput × (Nat × Nat) => query p.1 p.2.1 p.2.2)
      (encProd CoverInput.enc (encProd encUnary encUnary)) adjacencyEncoding :=
  polyTime_adjacencyTable.comp polyTime_forkCoverQueryParameters

set_option backward.isDefEq.respectTransparency true in
private theorem eraseCentre_inj {v e r m : Nat} (c d : PairedCentre (Fin v) (Fin e × Fin r) m) :
    eraseCentre c = eraseCentre d ↔ c = d := by
  rcases c with ⟨⟨x, b⟩, s⟩ | ⟨x, b⟩ | ⟨g, i⟩ | i <;>
    rcases d with ⟨⟨y, t⟩, h⟩ | ⟨y, t⟩ | ⟨g', j⟩ | j <;>
    (try cases s) <;> (try cases h) <;>
    simp only [eraseCentre, Bool.false_eq_true, ↓reduceIte,
      RawForkCoordinate.mk.injEq, RawForkCore.mk.injEq, Centre.anchor.injEq,
      Centre.shield.injEq, Centre.test.injEq, Centre.spare.injEq, Prod.mk.injEq,
      Fin.ext_iff, reduceCtorEq, and_true, true_and, and_false, false_and] <;> norm_num

private theorem rawIncident_correct {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat)
    (g : Fin e × Fin r) (x : Fin v × Bool) :
    rawIncident (forkQueryParameters D r j) g.1.val x.1.val = true ↔
      (Source.paired (D.copies r)).incident g x := by
  simp [rawIncident, forkQueryParameters, queryParameters, Source.paired, EdgeList.copies,
    List.getD, g.1.isLt, Fin.ext_iff]

set_option maxHeartbeats 800000 in
private theorem rawSpoke_correct {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat)
    (u w : PairedVertex (Fin v) (Fin e × Fin r) j) :
    rawSpoke (forkQueryParameters D r j) (eraseVertex u) (eraseVertex w) = true ↔
      spoke (Source.paired (D.copies r)) u w := by
  rcases u with (u | ⟨c, b⟩) <;> rcases w with (w | ⟨d, f⟩)
  · rcases u with (_ | c | ⟨x, b⟩ | ⟨⟨g, t⟩, b⟩) <;>
      rcases w with (_ | d | ⟨y, a⟩ | ⟨⟨g', t'⟩, a⟩) <;>
      (try rcases c with ⟨⟨x, b⟩, s⟩ | ⟨x, b⟩ | ⟨g, t⟩ | i) <;>
      (try rcases d with ⟨⟨y, a⟩, h⟩ | ⟨y, a⟩ | ⟨g', t'⟩ | i') <;>
      (try cases s) <;> (try cases h) <;> (try cases b) <;>
      simp [rawSpoke, eraseVertex, eraseCentre, spoke, coreSpoke, RawForkCore.mk.injEq,
        Fin.ext_iff]
    all_goals exact rawIncident_correct D r j (_, _) (_, _)
  · rcases u with (_ | c | ⟨x, b⟩ | ⟨⟨g, t⟩, b⟩) <;>
      simp [rawSpoke, eraseVertex, spoke, eraseCentre_inj]
  · rcases w with (_ | d | ⟨y, a⟩ | ⟨⟨g', t'⟩, a⟩) <;> simp [rawSpoke, eraseVertex, spoke]
  · simp [rawSpoke, eraseVertex, spoke]

private theorem rawAdj_correct {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat)
    (u w : PairedVertex (Fin v) (Fin e × Fin r) j) :
    rawAdj (forkQueryParameters D r j) (eraseVertex u) (eraseVertex w) = true ↔
      (graph (Source.paired (D.copies r))).Adj u w := by
  simp only [rawAdj, Bool.or_eq_true, rawSpoke_correct]
  rfl

private noncomputable def enumerationEquiv (p : GadgetParameters) :
    Fin (adjacencyTable p).length ≃ PairedVertex (Fin p.v) (Fin p.e × Fin p.r) p.m :=
  (finCongr (by
    rw [adjacencyTable_length]
    rw [← map_eraseVertices p, List.length_map])).trans
    (List.Nodup.getEquivOfForallMemList (typedVertices p) (typedVertices_nodup p)
      (typedVertices_complete p))

set_option maxHeartbeats 600000 in
private theorem erase_enumerationEquiv (p : GadgetParameters) (i : Fin (adjacencyTable p).length) :
    eraseVertex (enumerationEquiv p i) =
      (rawVertices p).get ⟨i.val, by simpa only [adjacencyTable_length] using i.isLt⟩ := by
  change eraseVertex ((typedVertices p).get ⟨i.val, _⟩) = _
  have hi : i.val < (rawVertices p).length := by simpa only [adjacencyTable_length] using i.isLt
  have ht : i.val < (typedVertices p).length := by
    rw [← map_eraseVertices p, List.length_map] at hi
    exact hi
  have hh := congrArg (fun xs : List RawForkVertex => xs[i.val]?) (map_eraseVertices p)
  simpa [List.getElem?_map, List.getElem?_eq_getElem, hi, ht, List.get_eq_getElem] using hh

private theorem adjacencyTable_entry (p : GadgetParameters) {i j : Nat}
    (hi : i < (rawVertices p).length) (hj : j < (rawVertices p).length) :
    ((adjacencyTable p).getD i []).getD j false =
      rawAdj p ((rawVertices p).get ⟨i, hi⟩) ((rawVertices p).get ⟨j, hj⟩) := by
  simp [adjacencyTable, List.getD, hi, hj, List.get_eq_getElem]

set_option maxHeartbeats 600000 in
noncomputable def queryIso {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat) :
    adjacencyGraph (adjacencyTable (forkQueryParameters D r j)) ≃g
      graph (m := j) (Source.paired (D.copies r)) where
  toEquiv := enumerationEquiv (forkQueryParameters D r j)
  map_rel_iff' := by
    intro i k
    let p := forkQueryParameters D r j
    let E := enumerationEquiv p
    have hi : i.val < (rawVertices p).length := by simpa only [adjacencyTable_length] using i.isLt
    have hk : k.val < (rawVertices p).length := by simpa only [adjacencyTable_length] using k.isLt
    change (graph (Source.paired (D.copies r))).Adj (E i) (E k) ↔
      adjacent (adjacencyTable p) i.val k.val = true
    simp only [adjacent, adjacencyTable_entry p hi hk, adjacencyTable_entry p hk hi,
      ← erase_enumerationEquiv p i, ← erase_enumerationEquiv p k,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rw [rawAdj_correct D r j, rawAdj_correct D r j]
    constructor
    · intro h
      refine ⟨?_, Or.inl h⟩
      intro heq
      exact h.ne (congrArg E (Fin.ext heq))
    · rintro ⟨_, h | h⟩
      · exact h
      · exact h.symm

theorem query_eq (s : CoverInput) (h : validCoverInput s = true) (r j : Nat) :
    query s r j = adjacencyTable (forkQueryParameters (edgeListOfInput s h) r j) := by
  unfold query
  rw [forkCoverQueryParameters_eq s h]

theorem query_connected (s : CoverInput) (h : validCoverInput s = true) (r j : Nat) :
    (adjacencyGraph (query s r j)).Connected := by
  rw [query_eq s h]
  exact (queryIso (edgeListOfInput s h) r j).connected_iff.mpr (connected _)

section SingleChoice

variable {v e r m : Nat}

private def pickCentre : Centre (Fin v) (Fin e × Fin r) m → PairedCentre (Fin v) (Fin e × Fin r) m
  | .anchor x b => .anchor (x, false) b
  | .shield x => .shield (x, false)
  | .test g => .test g
  | .spare j => .spare j

private def forgetCentre : PairedCentre (Fin v) (Fin e × Fin r) m → Centre (Fin v) (Fin e × Fin r) m
  | .anchor x b => .anchor x.1 b
  | .shield x => .shield x.1
  | .test g => .test g
  | .spare j => .spare j

private def pickChoice : Vertex (Fin v) (Fin e × Fin r) m → PairedVertex (Fin v) (Fin e × Fin r) m
  | .inl .hub => .inl .hub
  | .inl (.choice x) => .inl (.choice (x, false))
  | .inl (.centre c) => .inl (.centre (pickCentre c))
  | .inl (.probe g b) => .inl (.probe g b)
  | .inr (c, b) => .inr (pickCentre c, b)

private def forgetChoice : PairedVertex (Fin v) (Fin e × Fin r) m → Vertex (Fin v) (Fin e × Fin r) m
  | .inl .hub => .inl .hub
  | .inl (.choice x) => .inl (.choice x.1)
  | .inl (.centre c) => .inl (.centre (forgetCentre c))
  | .inl (.probe g b) => .inl (.probe g b)
  | .inr (c, b) => .inr (forgetCentre c, b)

private def keepCentre (c : RawForkCoordinate) : Bool :=
  if c.kind ≤ 2 then !c.core.flag else true

private def keepChoice (v : RawForkVertex) : Bool :=
  if v.kind = 1 ∨ v.kind = 2 then keepCentre v.coordinate
  else if v.kind = 3 ∧ v.core.kind = 0 then !v.core.flag else true

private theorem pick_forgetCentre (c : PairedCentre (Fin v) (Fin e × Fin r) m)
    (hc : keepCentre (eraseCentre c) = true) : pickCentre (forgetCentre c) = c := by
  rcases c with ⟨⟨x, a⟩, b⟩ | ⟨x, b⟩ | ⟨g, i⟩ | j
  · cases a <;> cases b <;> simp_all [keepCentre, eraseCentre, pickCentre, forgetCentre]
  · cases b <;> simp_all [keepCentre, eraseCentre, pickCentre, forgetCentre]
  · rfl
  · rfl

private theorem pick_forgetChoice (u : PairedVertex (Fin v) (Fin e × Fin r) m)
    (hu : keepChoice (eraseVertex u) = true) : pickChoice (forgetChoice u) = u := by
  rcases u with (u | ⟨c, b⟩)
  · rcases u with _ | c | ⟨x, b⟩ | ⟨g, i⟩
    · rfl
    · simp only [eraseVertex, keepChoice, true_or, ↓reduceIte] at hu
      simp [pickChoice, forgetChoice, pick_forgetCentre c hu]
    · cases b <;> simp_all [eraseVertex, keepChoice, pickChoice, forgetChoice]
    · rfl
  · simp only [eraseVertex, keepChoice] at hu
    have hc : keepCentre (eraseCentre c) = true := by simpa using hu
    simp [pickChoice, forgetChoice, pick_forgetCentre c hc]

private theorem forget_pickChoice (u : Vertex (Fin v) (Fin e × Fin r) m) :
    forgetChoice (pickChoice u) = u := by
  rcases u with (u | ⟨c, b⟩)
  · rcases u with _ | c | x | g <;> try rfl
    cases c <;> rfl
  · cases c <;> rfl

private theorem keep_pickChoice (u : Vertex (Fin v) (Fin e × Fin r) m) :
    keepChoice (eraseVertex (pickChoice u)) = true := by
  rcases u with (u | ⟨c, b⟩)
  · rcases u with _ | c | x | ⟨g, i⟩ <;>
      (try cases c) <;> simp [pickChoice, pickCentre, eraseVertex, eraseCentre, keepChoice, keepCentre]
  · cases c <;> simp [pickChoice, pickCentre, eraseVertex, eraseCentre, keepChoice, keepCentre]

private def singleRawVertices (p : GadgetParameters) : List RawForkVertex :=
  (rawVertices p).filter keepChoice

private def singleTypedVertices (p : GadgetParameters) : List (Vertex (Fin p.v) (Fin p.e × Fin p.r) p.m) :=
  ((typedVertices p).filter (fun u => keepChoice (eraseVertex u))).map forgetChoice

private theorem singleTyped_nodup (p : GadgetParameters) : (singleTypedVertices p).Nodup := by
  apply List.Nodup.map_on _ ((typedVertices_nodup p).filter _)
  intro u hu w hw h
  exact (pick_forgetChoice u (List.mem_filter.mp hu).2).symm.trans
    ((congrArg pickChoice h).trans (pick_forgetChoice w (List.mem_filter.mp hw).2))

private theorem singleTyped_complete (p : GadgetParameters) : ∀ u, u ∈ singleTypedVertices p := by
  intro u
  exact List.mem_map.mpr ⟨pickChoice u,
    List.mem_filter.mpr ⟨typedVertices_complete p _, keep_pickChoice u⟩, forget_pickChoice u⟩

private theorem singleTyped_erase (p : GadgetParameters) :
    (singleTypedVertices p).map (eraseVertex ∘ pickChoice) = singleRawVertices p := by
  unfold singleTypedVertices singleRawVertices
  rw [List.map_map, ← map_eraseVertices, List.filter_map]
  apply List.map_congr_left
  intro u hu
  simp only [Function.comp_apply]
  rw [pick_forgetChoice u (List.mem_filter.mp hu).2]

private def singleAdjacencyTable (p : GadgetParameters) : List (List Bool) :=
  (singleRawVertices p).map fun u => (singleRawVertices p).map fun w => rawAdj p u w

def singleQuery (s : CoverInput) (r j : Nat) : List (List Bool) :=
  singleAdjacencyTable (forkCoverQueryParameters s r j)

@[fun_prop] private theorem polyTime_keepChoice :
    ComputableInPolyTime keepChoice RawForkVertex.enc encBool := by
  unfold keepChoice keepCentre
  fun_prop

@[fun_prop] private theorem polyTime_singleRawVertices :
    ComputableInPolyTime singleRawVertices GadgetParameters.enc (encList RawForkVertex.enc) := by
  unfold singleRawVertices
  fun_prop

@[fun_prop] theorem polyTime_singleQuery : ComputableInPolyTime
    (fun p : CoverInput × (Nat × Nat) => singleQuery p.1 p.2.1 p.2.2)
      (encProd CoverInput.enc (encProd encUnary encUnary)) adjacencyEncoding := by
  have ht : ComputableInPolyTime singleAdjacencyTable GadgetParameters.enc adjacencyEncoding := by
    unfold singleAdjacencyTable adjacencyEncoding
    fun_prop
  exact ht.comp polyTime_forkCoverQueryParameters

private theorem pick_spoke (D : EdgeList (Fin v) (Fin e)) (u w : Vertex (Fin v) (Fin e × Fin r) m) :
    spoke (Source.paired (D.copies r)) (pickChoice u) (pickChoice w) ↔
      spoke (Source.ofEdgeList (D.copies r)) u w := by
  rcases u with (u | ⟨c, a⟩) <;> rcases w with (w | ⟨d, b⟩)
  · rcases u with _ | c | x | ⟨g, a⟩ <;> rcases w with _ | d | y | ⟨h, b'⟩ <;>
      (try cases c) <;> (try cases d) <;> (try cases a) <;>
      simp [pickChoice, pickCentre, spoke, coreSpoke, Source.paired, Source.ofEdgeList]
  · rcases u with _ | c | x | ⟨g, a⟩ <;> (try cases c) <;> cases d <;>
      simp [pickChoice, pickCentre, spoke]
  · cases w <;> simp [pickChoice, spoke]
  · simp [pickChoice, spoke]

private noncomputable def singleEnum (p : GadgetParameters) :
    Fin (singleAdjacencyTable p).length ≃ Vertex (Fin p.v) (Fin p.e × Fin p.r) p.m :=
  (finCongr (by
    unfold singleAdjacencyTable
    rw [List.length_map, ← singleTyped_erase p, List.length_map])).trans
    (List.Nodup.getEquivOfForallMemList (singleTypedVertices p) (singleTyped_nodup p)
      (singleTyped_complete p))

private theorem erase_singleEnum (p : GadgetParameters) (i : Fin (singleAdjacencyTable p).length) :
    eraseVertex (pickChoice (singleEnum p i)) = (singleRawVertices p).getD i.val {} := by
  change eraseVertex (pickChoice ((singleTypedVertices p).get ⟨i.val, _⟩)) = _
  have hi : i.val < (singleTypedVertices p).length := by
    have h := i.isLt
    simpa only [singleAdjacencyTable, List.length_map, ← singleTyped_erase p] using h
  have hr : i.val < (singleRawVertices p).length := by
    simpa only [singleAdjacencyTable, List.length_map] using i.isLt
  rw [List.getD_eq_getElem _ _ hr]
  have hh := congrArg (fun xs : List RawForkVertex => xs[i.val]?) (singleTyped_erase p)
  simpa only [List.getElem?_map, List.getElem?_eq_getElem,
    hi, hr, Option.map_some, Option.some.injEq, Function.comp_apply, List.get_eq_getElem] using hh

set_option maxHeartbeats 600000 in
private theorem singleAdjacencyTable_entry (p : GadgetParameters) (i k : Fin (singleAdjacencyTable p).length) :
    ((singleAdjacencyTable p).getD i.val []).getD k.val false =
      rawAdj p (eraseVertex (pickChoice (singleEnum p i))) (eraseVertex (pickChoice (singleEnum p k))) := by
  have hi : i.val < (singleRawVertices p).length := by simpa only [singleAdjacencyTable, List.length_map] using i.isLt
  have hk : k.val < (singleRawVertices p).length := by simpa only [singleAdjacencyTable, List.length_map] using k.isLt
  rw [erase_singleEnum, erase_singleEnum]
  simp [singleAdjacencyTable, List.getD, hi, hk]

noncomputable def singleQueryIso (s : CoverInput) (h : validCoverInput s = true) (r j : Nat) :
    adjacencyGraph (singleQuery s r j) ≃g graph (m := j) (Source.ofEdgeList ((edgeListOfInput s h).copies r)) := by
  unfold singleQuery
  rw [forkCoverQueryParameters_eq s h]
  let D := edgeListOfInput s h
  let p := forkQueryParameters D r j
  refine ⟨singleEnum p, ?_⟩
  intro i k
  change (graph (Source.ofEdgeList (D.copies r))).Adj (singleEnum p i) (singleEnum p k) ↔
    adjacent (singleAdjacencyTable p) i.val k.val = true
  have hadj (u w : Vertex (Fin s.v) (Fin s.e × Fin r) j) :
      rawAdj p (eraseVertex (pickChoice u)) (eraseVertex (pickChoice w)) = true ↔
        (graph (Source.ofEdgeList (D.copies r))).Adj u w := by
    dsimp only [p]
    simp only [rawAdj, Bool.or_eq_true, rawSpoke_correct D r j, pick_spoke D]
    rfl
  simp only [adjacent, singleAdjacencyTable_entry, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  rw [hadj, hadj]
  constructor
  · intro ha
    exact ⟨fun h => ha.ne (congrArg (singleEnum p) (Fin.ext h)), Or.inl ha⟩
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm

theorem singleQuery_connected (s : CoverInput) (h : validCoverInput s = true) (r j : Nat) :
    (adjacencyGraph (singleQuery s r j)).Connected :=
  (singleQueryIso s h r j).connected_iff.mpr (connected _)

end SingleChoice

end ProbMetricDimProof.Hardness.Unified
