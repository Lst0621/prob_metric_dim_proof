import ProbMetricDimProof.Complexity.ForkGadget
import ProbMetricDimProof.Complexity.GadgetEncoding
import Mathlib.Data.List.NodupEquivFin

set_option backward.isDefEq.respectTransparency true

/-! Explicit finite enumerations used by the polynomial-time fork graph encoder. -/

namespace ProbMetricDimProof.Hardness

open Turing.MultiTapeTM

@[ext] structure RawForkCore where
  kind : Nat := 0
  vertex : Nat := 0
  edge : Nat := 0
  copy : Nat := 0
  flag : Bool := false
  deriving DecidableEq

@[ext] structure RawForkColour where
  attachment : Bool := false
  edge : Nat := 0
  copy : Nat := 0
  arm : Bool := false
  choice : Bool := false
  deriving DecidableEq

@[ext] structure RawForkCoordinate where
  kind : Nat := 0
  core : RawForkCore := {}
  colour : RawForkColour := {}
  spare : Nat := 0
  deriving DecidableEq

@[ext] structure RawForkVertex where
  kind : Nat := 0
  coordinate : RawForkCoordinate := {}
  core : RawForkCore := {}
  flag : Bool := false
  deriving DecidableEq

namespace RawForkCore
enc_structure enc : RawForkCore where
  kind : encUnary, vertex : encUnary, edge : encUnary, copy : encUnary, flag : encBool
end RawForkCore
namespace RawForkColour
enc_structure enc : RawForkColour where
  attachment : encBool, edge : encUnary, copy : encUnary, arm : encBool, choice : encBool
end RawForkColour
namespace RawForkCoordinate
enc_structure enc : RawForkCoordinate where
  kind : encUnary, core : RawForkCore.enc, colour : RawForkColour.enc, spare : encUnary
end RawForkCoordinate
namespace RawForkVertex
enc_structure enc : RawForkVertex where
  kind : encUnary, coordinate : RawForkCoordinate.enc, core : RawForkCore.enc, flag : encBool
end RawForkVertex

abbrev rawForkChoice (a : Nat) (b : Bool) : RawForkCore := ⟨0, a, 0, 0, b⟩
abbrev rawForkArm (g t : Nat) (b : Bool) : RawForkCore := ⟨1, 0, g, t, b⟩
abbrev rawForkCentre (g t : Nat) : RawForkCore := ⟨2, 0, g, t, false⟩
abbrev rawForkCriticalColour (g t : Nat) : RawForkColour := ⟨false, g, t, false, false⟩
abbrev rawForkAttachColour (g t : Nat) (b c : Bool) : RawForkColour := ⟨true, g, t, b, c⟩
abbrev rawForkPrivate (v : RawForkCore) : RawForkCoordinate := ⟨1, v, {}, 0⟩
abbrev rawForkColoured (c : RawForkColour) : RawForkCoordinate := ⟨2, {}, c, 0⟩
abbrev rawForkSpare (j : Nat) : RawForkCoordinate := ⟨3, {}, {}, j⟩
abbrev rawForkLandmark (i : RawForkCoordinate) : RawForkVertex := ⟨1, i, {}, false⟩
abbrev rawForkLeaf (i : RawForkCoordinate) (b : Bool) : RawForkVertex := ⟨2, i, {}, b⟩
abbrev rawForkCoreVertex (v : RawForkCore) : RawForkVertex := ⟨3, {}, v, false⟩

def forkSumList {A B : Type*} (xs : List A) (ys : List B) : List (A ⊕ B) :=
  xs.map Sum.inl ++ ys.map Sum.inr
def forkOptionList {A : Type*} (xs : List A) : List (Option A) := none :: xs.map some

theorem forkSumList_nodup {A B : Type*} {xs : List A} {ys : List B}
    (hx : xs.Nodup) (hy : ys.Nodup) : (forkSumList xs ys).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hx.map Sum.inl_injective, hy.map Sum.inr_injective, ?_⟩
  rintro x hx y hy hxy
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
  cases hxy

theorem forkOptionList_nodup {A : Type*} {xs : List A} (hx : xs.Nodup) :
    (forkOptionList xs).Nodup := by
  apply List.nodup_cons.mpr
  exact ⟨by simp, hx.map (Option.some_injective _)⟩

theorem forkSumList_complete {A B : Type*} {xs : List A} {ys : List B}
    (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys) : ∀ z, z ∈ forkSumList xs ys := by
  rintro (a | b) <;> simp [forkSumList, hx, hy]

theorem forkOptionList_complete {A : Type*} {xs : List A} (hx : ∀ x, x ∈ xs) :
    ∀ z, z ∈ forkOptionList xs := by
  rintro (_ | a) <;> simp [forkOptionList, hx]

theorem forkProductList_complete {A B : Type*} {xs : List A} {ys : List B}
    (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys) : ∀ p : A × B, p ∈ xs.product ys := by
  intro p
  exact List.mem_product.mpr ⟨hx p.1, hy p.2⟩

theorem fork_length_product {A B : Type*} (xs : List A) (ys : List B) :
    (xs.product ys).length = xs.length * ys.length := List.length_product xs ys

abbrev forkBools : List Bool := [false, true]
theorem forkBools_nodup : forkBools.Nodup := by decide +kernel
theorem forkBools_complete : ∀ b, b ∈ forkBools := by intro b; cases b <;> simp

def forkCoreList {A E : Type*} (as : List A) (es : List E) : List (ForkCore A E) :=
  forkSumList (as.product forkBools) (forkSumList (es.product forkBools) es)
def forkColourList {E : Type*} (es : List E) : List (ForkColour E) :=
  forkSumList es (es.product (forkBools.product forkBools))
def forkCoordinateList {A E : Type*} {m : Nat}
    (as : List A) (es : List E) (ss : List (Fin (m + 3))) : List (ForkCoordinate A E m) :=
  forkOptionList (forkSumList (forkCoreList as es) (forkSumList (forkColourList es) ss))
def forkVertexList {A E : Type*} {m : Nat}
    (as : List A) (es : List E) (ss : List (Fin (m + 3))) : List (ForkVertex A E m) :=
  forkOptionList (forkSumList ((forkCoordinateList as es ss).product (forkOptionList forkBools))
    (forkCoreList as es))

theorem forkVertexList_nodup {A E : Type*} {m : Nat}
    {as : List A} {es : List E} {ss : List (Fin (m + 3))}
    (ha : as.Nodup) (he : es.Nodup) (hs : ss.Nodup) : (forkVertexList as es ss).Nodup := by
  have hc : (forkCoreList as es).Nodup :=
    forkSumList_nodup (ha.product forkBools_nodup) (forkSumList_nodup (he.product forkBools_nodup) he)
  have hcol : (forkColourList es).Nodup :=
    forkSumList_nodup he (he.product (forkBools_nodup.product forkBools_nodup))
  have hcoord : (forkCoordinateList as es ss).Nodup :=
    forkOptionList_nodup (forkSumList_nodup hc (forkSumList_nodup hcol hs))
  exact forkOptionList_nodup (forkSumList_nodup
    (hcoord.product (forkOptionList_nodup forkBools_nodup)) hc)

theorem forkVertexList_complete {A E : Type*} {m : Nat}
    {as : List A} {es : List E} {ss : List (Fin (m + 3))}
    (ha : ∀ a, a ∈ as) (he : ∀ e, e ∈ es) (hs : ∀ s, s ∈ ss) :
    ∀ v, v ∈ forkVertexList as es ss := by
  have hc := forkSumList_complete (forkProductList_complete ha forkBools_complete)
    (forkSumList_complete (forkProductList_complete he forkBools_complete) he)
  have hcol := forkSumList_complete he
    (forkProductList_complete he (forkProductList_complete forkBools_complete forkBools_complete))
  exact forkOptionList_complete (forkSumList_complete
    (forkProductList_complete (forkOptionList_complete (forkSumList_complete hc (forkSumList_complete hcol hs)))
      (forkOptionList_complete forkBools_complete)) hc)

def forkTypedVertices (p : GadgetParameters) : List (ForkVertex (Fin p.v) (Fin p.e × Fin p.r) p.m) :=
  forkVertexList (List.finRange p.v) ((List.finRange p.e).product (List.finRange p.r))
    (List.finRange (p.m + 3))

theorem forkTypedVertices_nodup (p : GadgetParameters) : (forkTypedVertices p).Nodup :=
  forkVertexList_nodup (List.nodup_finRange _) ((List.nodup_finRange _).product (List.nodup_finRange _))
    (List.nodup_finRange _)

theorem forkTypedVertices_complete (p : GadgetParameters) : ∀ v, v ∈ forkTypedVertices p :=
  forkVertexList_complete (by simp) (by simp) (by simp)

def eraseForkCore {v e r : Nat} : ForkCore (Fin v) (Fin e × Fin r) → RawForkCore
  | .inl (a, b) => rawForkChoice a.val b
  | .inr (.inl ((g, t), b)) => rawForkArm g.val t.val b
  | .inr (.inr (g, t)) => rawForkCentre g.val t.val

def eraseForkColour {e r : Nat} : ForkColour (Fin e × Fin r) → RawForkColour
  | .inl (g, t) => rawForkCriticalColour g.val t.val
  | .inr ((g, t), b, c) => rawForkAttachColour g.val t.val b c

def eraseForkCoordinate {v e r m : Nat} : ForkCoordinate (Fin v) (Fin e × Fin r) m → RawForkCoordinate
  | none => {}
  | some (.inl u) => rawForkPrivate (eraseForkCore u)
  | some (.inr (.inl c)) => rawForkColoured (eraseForkColour c)
  | some (.inr (.inr j)) => rawForkSpare j.val

def eraseForkVertex {v e r m : Nat} : ForkVertex (Fin v) (Fin e × Fin r) m → RawForkVertex
  | none => {}
  | some (.inl (i, none)) => rawForkLandmark (eraseForkCoordinate i)
  | some (.inl (i, some b)) => rawForkLeaf (eraseForkCoordinate i) b
  | some (.inr u) => rawForkCoreVertex (eraseForkCore u)

def rawForkCores (p : GadgetParameters) : List RawForkCore :=
  ((List.range p.v).product forkBools).map (fun a => rawForkChoice a.1 a.2) ++
  (((List.range p.e).product (List.range p.r)).product forkBools).map
    (fun a => rawForkArm a.1.1 a.1.2 a.2) ++
  ((List.range p.e).product (List.range p.r)).map (fun a => rawForkCentre a.1 a.2)

def rawForkColours (p : GadgetParameters) : List RawForkColour :=
  ((List.range p.e).product (List.range p.r)).map (fun a => rawForkCriticalColour a.1 a.2) ++
  (((List.range p.e).product (List.range p.r)).product (forkBools.product forkBools)).map
    (fun a => rawForkAttachColour a.1.1 a.1.2 a.2.1 a.2.2)

def rawForkCoordinates (p : GadgetParameters) : List RawForkCoordinate :=
  {} :: ((rawForkCores p).map rawForkPrivate ++ (rawForkColours p).map rawForkColoured ++
    (List.range (p.m + 3)).map rawForkSpare)

def rawForkVertices (p : GadgetParameters) : List RawForkVertex :=
  {} :: ((rawForkCoordinates p).flatMap (fun i =>
    [rawForkLandmark i, rawForkLeaf i false, rawForkLeaf i true]) ++
    (rawForkCores p).map rawForkCoreVertex)

theorem eraseForkCore_injective {v e r : Nat} :
    Function.Injective (eraseForkCore (v := v) (e := e) (r := r)) := by
  intro u w h
  rcases u with ⟨a, b⟩ | ⟨⟨g, t⟩, b⟩ | ⟨g, t⟩ <;>
    rcases w with ⟨a', c⟩ | ⟨⟨g', t'⟩, c⟩ | ⟨g', t'⟩ <;>
    simp_all [eraseForkCore, RawForkCore.mk.injEq, Fin.ext_iff]

@[simp] theorem eraseForkCore_inj {v e r : Nat} (u w : ForkCore (Fin v) (Fin e × Fin r)) :
    eraseForkCore u = eraseForkCore w ↔ u = w := eraseForkCore_injective.eq_iff

theorem eraseForkColour_injective {e r : Nat} :
    Function.Injective (eraseForkColour (e := e) (r := r)) := by
  intro u w h
  rcases u with ⟨g, t⟩ | ⟨⟨g, t⟩, b, c⟩ <;>
    rcases w with ⟨g', t'⟩ | ⟨⟨g', t'⟩, b', c'⟩ <;>
    simp_all [eraseForkColour, RawForkColour.mk.injEq, Fin.ext_iff]

@[simp] theorem eraseForkColour_inj {e r : Nat} (u w : ForkColour (Fin e × Fin r)) :
    eraseForkColour u = eraseForkColour w ↔ u = w := eraseForkColour_injective.eq_iff

theorem eraseForkCoordinate_injective {v e r m : Nat} :
    Function.Injective (eraseForkCoordinate (v := v) (e := e) (r := r) (m := m)) := by
  intro u w h
  rcases u with _ | (u | (u | j)) <;> rcases w with _ | (w | (w | k)) <;>
    simp_all only [eraseForkCoordinate, RawForkCoordinate.mk.injEq,
      eraseForkCore_inj, eraseForkColour_inj, Option.some.injEq,
      Sum.inr.injEq, Fin.ext_iff, true_and, and_true, and_self, reduceCtorEq] <;> omega

@[simp] theorem eraseForkCoordinate_inj {v e r m : Nat}
    (u w : ForkCoordinate (Fin v) (Fin e × Fin r) m) :
    eraseForkCoordinate u = eraseForkCoordinate w ↔ u = w := eraseForkCoordinate_injective.eq_iff

theorem eraseForkVertex_injective {v e r m : Nat} :
    Function.Injective (eraseForkVertex (v := v) (e := e) (r := r) (m := m)) := by
  intro u w h
  rcases u with _ | (⟨i, _ | b⟩ | u) <;> rcases w with _ | (⟨j, _ | c⟩ | w) <;>
    simp_all [eraseForkVertex, RawForkVertex.mk.injEq]

@[simp] theorem fork_map_finRange {A : Type*} (n : Nat) (f : Nat → A) :
    (List.finRange n).map (fun i => f i.val) = (List.range n).map f := by
  change (List.finRange n).map (f ∘ (fun i : Fin n => i.val)) = _
  rw [← List.map_map, List.map_coe_finRange_eq_range]

@[simp] theorem fork_flatMap_finRange {A : Type*} (n : Nat) (f : Nat → List A) :
    (List.finRange n).flatMap (fun i => f i.val) = (List.range n).flatMap f := by
  change ((List.finRange n).map (fun i => f i.val)).flatten = ((List.range n).map f).flatten
  rw [fork_map_finRange]

theorem fork_flatMap_finRanges {A : Type*} (e r : Nat) (f : Nat → Nat → List A) :
    (List.finRange e).flatMap (fun g => (List.finRange r).flatMap (fun t => f g.val t.val)) =
      (List.range e).flatMap (fun g => (List.range r).flatMap (f g)) := by
  calc
    _ = (List.finRange e).flatMap (fun g => (List.range r).flatMap (f g.val)) := by
      congr 1
      funext g
      exact fork_flatMap_finRange r (f g.val)
    _ = _ := fork_flatMap_finRange e (fun g => (List.range r).flatMap (f g))

theorem fork_map_finRanges {A : Type*} (e r : Nat) (f : Nat → Nat → A) :
    (List.finRange e).flatMap (fun g => (List.finRange r).map (fun t => f g.val t.val)) =
      (List.range e).flatMap (fun g => (List.range r).map (f g)) := by
  calc
    _ = (List.finRange e).flatMap (fun g => (List.range r).map (f g.val)) := by
      congr 1
      funext g
      exact fork_map_finRange r (f g.val)
    _ = _ := fork_flatMap_finRange e (fun g => (List.range r).map (f g))

theorem map_eraseForkCores (p : GadgetParameters) :
    (forkCoreList (List.finRange p.v) ((List.finRange p.e).product (List.finRange p.r))).map
      eraseForkCore = rawForkCores p := by
  simp only [forkCoreList, forkSumList, rawForkCores, List.product, List.map_flatMap,
    List.map_map, List.map_append, eraseForkCore, List.append_assoc, Function.comp_def,
    List.flatMap_assoc, List.flatMap_map, forkBools, List.map_cons, List.map_nil]
  rw [fork_flatMap_finRange p.v (fun a => [rawForkChoice a false, rawForkChoice a true]),
    fork_flatMap_finRanges p.e p.r (fun g t => [rawForkArm g t false, rawForkArm g t true])]
  rw [fork_map_finRanges p.e p.r rawForkCentre]

theorem map_eraseForkColours (p : GadgetParameters) :
    (forkColourList ((List.finRange p.e).product (List.finRange p.r))).map eraseForkColour =
      rawForkColours p := by
  simp only [forkColourList, forkSumList, rawForkColours, List.product, List.map_flatMap,
    List.map_map, List.map_append, eraseForkColour, Function.comp_def,
    List.flatMap_assoc, List.flatMap_map, forkBools, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [fork_flatMap_finRanges p.e p.r (fun g t =>
    [rawForkAttachColour g t false false, rawForkAttachColour g t false true] ++
      [rawForkAttachColour g t true false, rawForkAttachColour g t true true])]
  rw [fork_map_finRanges p.e p.r rawForkCriticalColour]

theorem map_eraseForkCoordinates (p : GadgetParameters) :
    (forkCoordinateList (List.finRange p.v) ((List.finRange p.e).product (List.finRange p.r))
      (List.finRange (p.m + 3))).map eraseForkCoordinate = rawForkCoordinates p := by
  simp [forkCoordinateList, forkOptionList, forkSumList, rawForkCoordinates,
    List.map_map, eraseForkCoordinate, ← map_eraseForkCores p, ← map_eraseForkColours p,
    List.append_assoc, Function.comp_def]

theorem map_eraseForkVertices (p : GadgetParameters) :
    (forkTypedVertices p).map eraseForkVertex = rawForkVertices p := by
  simp [forkTypedVertices, forkVertexList, forkOptionList, forkSumList,
    rawForkVertices, List.product, List.map_flatMap, List.map_map, eraseForkVertex,
    ← map_eraseForkCoordinates p, ← map_eraseForkCores p, Function.comp_def, List.flatMap_map]

end ProbMetricDimProof.Hardness
