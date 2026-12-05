import ProbMetricDimProof.Complexity.CanonicalCode
import ProbMetricDimProof.Complexity.GraphMembership

/-!
# Adjacency-table construction for gadget queries

All counters and source endpoints are unary. Query graphs use the order hub,
landmark pairs, vertex pairs, and repeated-edge pairs. The construction emits
ordinary Boolean adjacency tables, as required by `scaledAdjacencyPdim`.
-/

namespace ProbMetricDimProof.Hardness

open Turing.MultiTapeTM
open ProbMetricDimProof.Counting

structure GadgetParameters where
  v : Nat
  e : Nat
  r : Nat
  m : Nat
  src : List Nat
  dst : List Nat

namespace GadgetParameters

enc_structure enc : GadgetParameters where
  v : encUnary,
  e : encUnary,
  r : encUnary,
  m : encUnary,
  src : (encList encUnary),
  dst : (encList encUnary)

end GadgetParameters

open scoped GadgetParameters

/-- Tags 0, 1, 2, 3 mean hub, landmark, choice, and repeated edge. -/
abbrev RawGadgetVertex := (Nat × Nat) × Bool
abbrev rawGadgetVertexEncoding := encProd (encProd encUnary encUnary) encBool

def decodeGadgetVertex (p : GadgetParameters) (i : Nat) : RawGadgetVertex :=
  if i = 0 then ((0, 0), false) else
    let a := (i - 1) / 2
    let b := (i - 1) % 2 == 1
    if a < p.m then ((1, a), b)
    else if a < p.m + p.v then ((2, a - p.m), b)
    else ((3, a - p.m - p.v), b)

def rawCodeIndex (v : Nat) (x : RawGadgetVertex) : Nat :=
  if x.1.1 = 2 then 2 * x.1.2 + x.2.toNat else 2 * v + x.1.2

def rawGadgetAdj (p : GadgetParameters) (x y : RawGadgetVertex) : Bool :=
  if x.1.1 = 0 then decide (y.1.1 ≠ 0)
  else if y.1.1 = 0 then true
  else if x.1.1 = 1 then
    if y.1.1 = 1 then decide (x.1.2 ≠ y.1.2)
    else decide (x.1.2 ≠ 0 ∧ x.1.2 ≠ rawCodeIndex p.v y + 1)
  else if y.1.1 = 1 then
    decide (y.1.2 ≠ 0 ∧ y.1.2 ≠ rawCodeIndex p.v x + 1)
  else if x.1.1 = 3 ∧ y.1.1 = 2 then
    decide ((if x.2 then p.dst else p.src).getD (x.1.2 / p.r) 0 = y.1.2)
  else if x.1.1 = 2 ∧ y.1.1 = 3 then
    decide ((if y.2 then p.dst else p.src).getD (y.1.2 / p.r) 0 = x.1.2)
  else false

def gadgetOrder (p : GadgetParameters) : Nat := 2 * (p.m + p.v + p.e * p.r) + 1

def gadgetAdjacencyTable (p : GadgetParameters) : List (List Bool) :=
  (List.range (gadgetOrder p)).map fun i =>
    (List.range (gadgetOrder p)).map fun j =>
      rawGadgetAdj p (decodeGadgetVertex p i) (decodeGadgetVertex p j)

@[simp]
theorem length_gadgetAdjacencyTable (p : GadgetParameters) :
    (gadgetAdjacencyTable p).length = gadgetOrder p := by
  simp [gadgetAdjacencyTable]

def gadgetVertexIndex {v e r m : Nat} : GadgetVertex (Fin v) (Fin e × Fin r) m → Nat
  | none => 0
  | some (.inl i, b) => 1 + 2 * i.val + b.toNat
  | some (.inr (.inl a), b) => 1 + 2 * (m + a.val) + b.toNat
  | some (.inr (.inr (g, t)), b) => 1 + 2 * (m + v + g.val * r + t.val) + b.toNat

def rawGadgetVertex {v e r m : Nat} :
    GadgetVertex (Fin v) (Fin e × Fin r) m → RawGadgetVertex
  | none => ((0, 0), false)
  | some (.inl i, b) => ((1, i.val), b)
  | some (.inr (.inl a), b) => ((2, a.val), b)
  | some (.inr (.inr (g, t)), b) => ((3, g.val * r + t.val), b)

theorem decodeGadgetVertex_pair (p : GadgetParameters) (a : Nat) (b : Bool) :
    decodeGadgetVertex p (1 + 2 * a + b.toNat) =
      if a < p.m then ((1, a), b)
      else if a < p.m + p.v then ((2, a - p.m), b)
      else ((3, a - p.m - p.v), b) := by
  have hdiv : (1 + 2 * a + b.toNat - 1) / 2 = a := by
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have hmod : ((1 + 2 * a + b.toNat - 1) % 2 == 1) = b := by
    cases b <;> simp_all
  simp [decodeGadgetVertex, hdiv, hmod]

theorem decodeGadgetVertex_index (p : GadgetParameters)
    (x : GadgetVertex (Fin p.v) (Fin p.e × Fin p.r) p.m) :
    decodeGadgetVertex p (gadgetVertexIndex x) = rawGadgetVertex x := by
  rcases x with _ | ⟨(i | a | ⟨g, t⟩), b⟩
  · simp [gadgetVertexIndex, decodeGadgetVertex, rawGadgetVertex]
  · simp [gadgetVertexIndex, decodeGadgetVertex_pair, rawGadgetVertex, i.isLt]
  · have h₁ : ¬ p.m + a.val < p.m := by omega
    have h₂ : p.m + a.val < p.m + p.v := by omega
    simp [gadgetVertexIndex, decodeGadgetVertex_pair, rawGadgetVertex, h₁, h₂]
  · have h₁ : ¬ p.m + p.v + g.val * p.r + t.val < p.m := by omega
    have h₂ : ¬ p.m + p.v + g.val * p.r + t.val < p.m + p.v := by omega
    simp [gadgetVertexIndex, decodeGadgetVertex_pair, rawGadgetVertex, h₁, h₂]
    omega

def queryParameters {v e : Nat} (D : EdgeList (Fin v) (Fin e)) (r j : Nat) :
    GadgetParameters where
  v := v
  e := e
  r := r
  m := landmarkBase v e r + j
  src := List.ofFn fun g => (D.src g).val
  dst := List.ofFn fun g => (D.dst g).val

@[simp]
theorem flatEdgeIndex_div {e r : Nat} (g : Fin e) (t : Fin r) :
    (g.val * r + t.val) / r = g.val := by
  rw [Nat.mul_comm, Nat.mul_add_div (by have := t.isLt; omega),
    Nat.div_eq_of_lt t.isLt, Nat.add_zero]

/-- The raw Boolean adjacency test implements the proved abstract gadget. -/
theorem rawGadgetAdj_correct {v e : Nat} (D : EdgeList (Fin v) (Fin e))
    (r j : Nat) (x y : GadgetVertex (Fin v) (Fin e × Fin r) (landmarkBase v e r + j)) :
    rawGadgetAdj (queryParameters D r j) (rawGadgetVertex x) (rawGadgetVertex y) = true ↔
      (gadgetGraph (D.copies r) (canonicalQueryCode v e r j)).Adj x y := by
  rcases x with _ | ⟨(i | a | ⟨g, t⟩), b⟩ <;>
    rcases y with _ | ⟨(i' | a' | ⟨g', t'⟩), b'⟩ <;>
    (try cases b) <;> (try cases b') <;>
    simp [rawGadgetAdj, rawGadgetVertex, rawCodeIndex, queryParameters,
      gadgetAdj, canonicalQueryCode, LandmarkCode.mem_ofIndex, codeKey, queryCodeIndex,
      EdgeList.endpoint, EdgeList.copies, Fin.ext_iff, Nat.add_assoc]

theorem flatEdgeIndex_inj {e r : Nat} (g h : Fin e) (t u : Fin r) :
    g.val * r + t.val = h.val * r + u.val ↔ g = h ∧ t = u := by
  constructor
  · intro heq
    have hg := congrArg (fun n => n / r) heq
    simp only [flatEdgeIndex_div] at hg
    have ht : t.val = u.val := by rw [hg] at heq; omega
    exact ⟨Fin.ext hg, Fin.ext ht⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem rawGadgetVertex_injective {v e r m : Nat} :
    Function.Injective (rawGadgetVertex (v := v) (e := e) (r := r) (m := m)) := by
  intro x y h
  rcases x with _ | ⟨(i | a | ⟨g, t⟩), b⟩ <;>
    rcases y with _ | ⟨(i' | a' | ⟨g', t'⟩), b'⟩ <;>
    simp_all [rawGadgetVertex, flatEdgeIndex_inj, Fin.ext_iff]

theorem gadgetVertexIndex_lt (p : GadgetParameters)
    (x : GadgetVertex (Fin p.v) (Fin p.e × Fin p.r) p.m) :
    gadgetVertexIndex x < gadgetOrder p := by
  rcases x with _ | ⟨(i | a | ⟨g, t⟩), b⟩
  · simp [gadgetVertexIndex, gadgetOrder]
  · cases b <;> simp only [gadgetVertexIndex, gadgetOrder, Bool.toNat_false,
      Bool.toNat_true] <;> omega
  · cases b <;> simp only [gadgetVertexIndex, gadgetOrder, Bool.toNat_false,
      Bool.toNat_true] <;> omega
  · have hg := queryCodeIndex_lt (Sum.inr (g, t) :
        (Fin p.v × Bool) ⊕ (Fin p.e × Fin p.r))
    dsimp only [queryCodeIndex] at hg
    cases b <;> simp only [gadgetVertexIndex, gadgetOrder, Bool.toNat_false,
      Bool.toNat_true] <;> omega

def gadgetVertexFin (p : GadgetParameters)
    (x : GadgetVertex (Fin p.v) (Fin p.e × Fin p.r) p.m) :
    Fin (gadgetAdjacencyTable p).length :=
  ⟨gadgetVertexIndex x, by rw [length_gadgetAdjacencyTable]; exact gadgetVertexIndex_lt p x⟩

theorem gadgetVertexFin_injective (p : GadgetParameters) :
    Function.Injective (gadgetVertexFin p) := by
  intro x y h
  have hi := congrArg Fin.val h
  apply rawGadgetVertex_injective
  rw [← decodeGadgetVertex_index p x, ← decodeGadgetVertex_index p y]
  exact congrArg (decodeGadgetVertex p) hi

/-- Relabeling uses the explicit forward indices; the inverse is needed only in proofs. -/
noncomputable def gadgetVertexEquiv (p : GadgetParameters) :
    GadgetVertex (Fin p.v) (Fin p.e × Fin p.r) p.m ≃
      Fin (gadgetAdjacencyTable p).length :=
  Equiv.ofBijective (gadgetVertexFin p)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨gadgetVertexFin_injective p, by
        simp [gadgetOrder, Nat.add_assoc, Nat.mul_comm]⟩)

@[simp]
theorem gadgetVertexEquiv_apply_val (p : GadgetParameters)
    (x : GadgetVertex (Fin p.v) (Fin p.e × Fin p.r) p.m) :
    (gadgetVertexEquiv p x).val = gadgetVertexIndex x := rfl

theorem gadgetAdjacencyTable_entry (p : GadgetParameters) {i j : Nat}
    (hi : i < gadgetOrder p) (hj : j < gadgetOrder p) :
    ((gadgetAdjacencyTable p).getD i []).getD j false =
      rawGadgetAdj p (decodeGadgetVertex p i) (decodeGadgetVertex p j) := by
  simp [gadgetAdjacencyTable, hi, hj]

@[fun_prop]
theorem polyTime_decodeGadgetVertex :
    ComputableInPolyTime (fun p : GadgetParameters × Nat => decodeGadgetVertex p.1 p.2)
      (encProd GadgetParameters.enc encUnary) rawGadgetVertexEncoding := by
  unfold decodeGadgetVertex rawGadgetVertexEncoding
  fun_prop

@[fun_prop]
theorem polyTime_rawCodeIndex :
    ComputableInPolyTime (fun p : Nat × RawGadgetVertex => rawCodeIndex p.1 p.2)
      (encProd encUnary rawGadgetVertexEncoding) encUnary := by
  unfold rawCodeIndex rawGadgetVertexEncoding
  fun_prop

@[fun_prop]
theorem polyTime_rawGadgetAdj :
    ComputableInPolyTime (fun p : GadgetParameters × (RawGadgetVertex × RawGadgetVertex) =>
      rawGadgetAdj p.1 p.2.1 p.2.2)
      (encProd GadgetParameters.enc
        (encProd rawGadgetVertexEncoding rawGadgetVertexEncoding)) encBool := by
  unfold rawGadgetAdj rawGadgetVertexEncoding
  fun_prop (config := { maxSteps := 1024 })

@[fun_prop]
theorem polyTime_landmarkBase :
    ComputableInPolyTime (fun p : (Nat × Nat) × Nat => landmarkBase p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encUnary) encUnary := by
  unfold landmarkBase
  fun_prop

@[fun_prop]
theorem polyTime_gadgetOrder :
    ComputableInPolyTime gadgetOrder GadgetParameters.enc encUnary := by
  unfold gadgetOrder
  fun_prop

/-- Uniform polynomial-time construction of the full dense Boolean adjacency query. -/
theorem polyTime_gadgetAdjacencyTable :
    ComputableInPolyTime gadgetAdjacencyTable GadgetParameters.enc adjacencyEncoding := by
  unfold gadgetAdjacencyTable adjacencyEncoding
  fun_prop (config := { maxSteps := 1024 })

end ProbMetricDimProof.Hardness
