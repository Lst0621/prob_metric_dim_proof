import ProbMetricDimProof.Complexity.ForkEnumeration
import ProbMetricDimProof.Complexity.EdgeMixedMembership

set_option backward.isDefEq.respectTransparency false

/-! Polynomial-time construction of Boolean adjacency inputs for the fork gadget. -/

namespace ProbMetricDimProof.Hardness

open Turing.MultiTapeTM
open ProbMetricDimProof.Counting
open scoped GadgetParameters RawForkCore RawForkColour RawForkCoordinate RawForkVertex

def rawForkEndpoint (p : GadgetParameters) (g : Nat) (b : Bool) : Nat :=
  (if b then p.dst else p.src).getD g 0

def rawForkIncident (p : GadgetParameters) (c : RawForkColour) (v : RawForkCore) : Bool :=
  if c.attachment then
    decide (v.kind = 1 ∧ v.edge = c.edge ∧ v.copy = c.copy ∧ v.flag = c.arm) ||
      decide (v.kind = 0 ∧ v.vertex = rawForkEndpoint p c.edge c.arm ∧ v.flag = c.choice)
  else decide (v.edge = c.edge ∧ v.copy = c.copy ∧ (v.kind = 1 ∨ v.kind = 2))

def rawForkMissing (p : GadgetParameters) (i : RawForkCoordinate) (v : RawForkCore) : Bool :=
  if i.kind = 0 then true
  else if i.kind = 1 then decide (v = i.core)
  else if i.kind = 2 then rawForkIncident p i.colour v
  else false

def rawForkCoreSpoke (p : GadgetParameters) (u v : RawForkCore) : Bool :=
  if u.kind = 1 ∧ v.kind = 2 then decide (u.edge = v.edge ∧ u.copy = v.copy)
  else if u.kind = 1 ∧ v.kind = 0 then decide (rawForkEndpoint p u.edge u.flag = v.vertex)
  else false

def rawForkSpoke (p : GadgetParameters) (u v : RawForkVertex) : Bool :=
  if u.kind = 0 ∧ v.kind = 1 then true
  else if u.kind = 1 ∧ v.kind = 2 then decide (u.coordinate = v.coordinate)
  else if u.kind = 1 ∧ v.kind = 3 then !(rawForkMissing p u.coordinate v.core)
  else if u.kind = 3 ∧ v.kind = 3 then rawForkCoreSpoke p u.core v.core
  else false

def rawForkAdj (p : GadgetParameters) (u v : RawForkVertex) : Bool :=
  rawForkSpoke p u v || rawForkSpoke p v u

def forkAdjacencyTable (p : GadgetParameters) : List (List Bool) :=
  (rawForkVertices p).map fun u => (rawForkVertices p).map fun v => rawForkAdj p u v

def forkEncodedOrder (p : GadgetParameters) : Nat :=
  3 * (2 * p.v + 8 * (p.e * p.r) + p.m + 4) + 2 * p.v + 3 * (p.e * p.r) + 1

theorem length_rawForkVertices (p : GadgetParameters) : (rawForkVertices p).length = forkEncodedOrder p := by
  have hflat (xs : List RawForkCoordinate) :
      (xs.flatMap (fun i => [rawForkLandmark i, rawForkLeaf i false, rawForkLeaf i true])).length =
        3 * xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [ih, Nat.mul_add]
  simp only [rawForkVertices, List.length_cons, List.length_append, List.length_map, hflat]
  simp [rawForkCoordinates, rawForkCores, rawForkColours, forkBools,
    fork_length_product, forkEncodedOrder]
  ring

@[simp] theorem length_forkAdjacencyTable (p : GadgetParameters) :
    (forkAdjacencyTable p).length = forkEncodedOrder p := by
  simp [forkAdjacencyTable, length_rawForkVertices]

@[fun_prop] theorem polyTime_forkListProduct {A B : Type}
    (ea : A ↪ List Bool) (eb : B ↪ List Bool) :
    ComputableInPolyTime (fun p : List A × List B => p.1.product p.2)
      (encPair (encList ea) (encList eb)) (encList (encPair ea eb)) := by
  unfold List.product
  fun_prop

@[fun_prop] theorem polyTime_rawForkChoice :
    ComputableInPolyTime (fun p : Nat × Bool => rawForkChoice p.1 p.2)
      (encPair encUnary encBool) RawForkCore.enc := by fun_prop

@[fun_prop] theorem polyTime_rawForkArm :
    ComputableInPolyTime (fun p : (Nat × Nat) × Bool => rawForkArm p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBool) RawForkCore.enc := by fun_prop

@[fun_prop] theorem polyTime_rawForkCentre :
    ComputableInPolyTime (fun p : Nat × Nat => rawForkCentre p.1 p.2)
      (encPair encUnary encUnary) RawForkCore.enc := by fun_prop

@[fun_prop] theorem polyTime_rawForkCriticalColour :
    ComputableInPolyTime (fun p : Nat × Nat => rawForkCriticalColour p.1 p.2)
      (encPair encUnary encUnary) RawForkColour.enc := by fun_prop

@[fun_prop] theorem polyTime_rawForkAttachColour :
    ComputableInPolyTime (fun p : (Nat × Nat) × (Bool × Bool) => rawForkAttachColour p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encBool encBool)) RawForkColour.enc := by fun_prop

@[fun_prop] theorem polyTime_rawForkLandmark :
    ComputableInPolyTime rawForkLandmark RawForkCoordinate.enc RawForkVertex.enc := by fun_prop

@[fun_prop] theorem polyTime_rawForkLeaf :
    ComputableInPolyTime (fun p : RawForkCoordinate × Bool => rawForkLeaf p.1 p.2)
      (encPair RawForkCoordinate.enc encBool) RawForkVertex.enc := by fun_prop

@[fun_prop] theorem polyTime_rawForkCoreVertex :
    ComputableInPolyTime rawForkCoreVertex RawForkCore.enc RawForkVertex.enc := by fun_prop

@[fun_prop] theorem polyTime_rawForkLandmarkLeaves :
    ComputableInPolyTime (fun i : RawForkCoordinate =>
      [rawForkLandmark i, rawForkLeaf i false, rawForkLeaf i true])
      RawForkCoordinate.enc (encList RawForkVertex.enc) := by fun_prop

@[fun_prop] theorem polyTime_rawForkCores :
    ComputableInPolyTime rawForkCores GadgetParameters.enc (encList RawForkCore.enc) := by
  unfold rawForkCores
  fun_prop

@[fun_prop] theorem polyTime_rawForkColours :
    ComputableInPolyTime rawForkColours GadgetParameters.enc (encList RawForkColour.enc) := by
  unfold rawForkColours
  fun_prop

@[fun_prop] theorem polyTime_rawForkCoordinates :
    ComputableInPolyTime rawForkCoordinates GadgetParameters.enc (encList RawForkCoordinate.enc) := by
  unfold rawForkCoordinates
  fun_prop

@[fun_prop] theorem polyTime_rawForkVertices :
    ComputableInPolyTime rawForkVertices GadgetParameters.enc (encList RawForkVertex.enc) := by
  have hleaves : ComputableInPolyTime (fun p =>
      (rawForkCoordinates p).flatMap (fun i =>
        [rawForkLandmark i, rawForkLeaf i false, rawForkLeaf i true]))
      GadgetParameters.enc (encList RawForkVertex.enc) :=
    ComputableInPolyTime.flatMapWithInput polyTime_rawForkCoordinates
      (polyTime_rawForkLandmarkLeaves.comp (g := fun p : GadgetParameters × RawForkCoordinate => p.2)
        (by fun_prop))
  have hcores : ComputableInPolyTime (fun p => (rawForkCores p).map rawForkCoreVertex)
      GadgetParameters.enc (encList RawForkVertex.enc) := by fun_prop
  unfold rawForkVertices
  exact ComputableInPolyTime.cons' (ComputableInPolyTime.const (show RawForkVertex from {}))
    (ComputableInPolyTime.listAppend' hleaves hcores)

@[fun_prop] theorem polyTime_rawForkEndpoint :
    ComputableInPolyTime (fun z : (GadgetParameters × Nat) × Bool => rawForkEndpoint z.1.1 z.1.2 z.2)
      (encPair (encPair GadgetParameters.enc encUnary) encBool) encUnary := by
  unfold rawForkEndpoint
  fun_prop

@[fun_prop] theorem polyTime_rawForkEndpoint' {X : Type} {enc : X ↪ List Bool}
    {p : X → GadgetParameters} {g : X → Nat} {b : X → Bool}
    (hp : ComputableInPolyTime p enc GadgetParameters.enc)
    (hg : ComputableInPolyTime g enc encUnary) (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => rawForkEndpoint (p x) (g x) (b x)) enc encUnary :=
  polyTime_rawForkEndpoint.comp (g := fun x => ((p x, g x), b x)) ((hp.prod hg).prod hb)

@[fun_prop] theorem polyTime_rawForkIncident :
    ComputableInPolyTime
      (fun z : GadgetParameters × (RawForkColour × RawForkCore) => rawForkIncident z.1 z.2.1 z.2.2)
      (encPair GadgetParameters.enc (encPair RawForkColour.enc RawForkCore.enc)) encBool := by
  unfold rawForkIncident
  fun_prop (config := { maxSteps := 4096 })

@[fun_prop] theorem polyTime_rawForkMissing :
    ComputableInPolyTime
      (fun z : GadgetParameters × (RawForkCoordinate × RawForkCore) => rawForkMissing z.1 z.2.1 z.2.2)
      (encPair GadgetParameters.enc (encPair RawForkCoordinate.enc RawForkCore.enc)) encBool := by
  unfold rawForkMissing
  fun_prop

@[fun_prop] theorem polyTime_rawForkCoreSpoke :
    ComputableInPolyTime
      (fun z : GadgetParameters × (RawForkCore × RawForkCore) => rawForkCoreSpoke z.1 z.2.1 z.2.2)
      (encPair GadgetParameters.enc (encPair RawForkCore.enc RawForkCore.enc)) encBool := by
  unfold rawForkCoreSpoke
  fun_prop (config := { maxSteps := 4096 })

@[fun_prop] theorem polyTime_rawForkSpoke :
    ComputableInPolyTime
      (fun z : GadgetParameters × (RawForkVertex × RawForkVertex) => rawForkSpoke z.1 z.2.1 z.2.2)
      (encPair GadgetParameters.enc (encPair RawForkVertex.enc RawForkVertex.enc)) encBool := by
  unfold rawForkSpoke
  fun_prop

@[fun_prop] theorem polyTime_rawForkAdj :
    ComputableInPolyTime
      (fun z : GadgetParameters × (RawForkVertex × RawForkVertex) => rawForkAdj z.1 z.2.1 z.2.2)
      (encPair GadgetParameters.enc (encPair RawForkVertex.enc RawForkVertex.enc)) encBool := by
  unfold rawForkAdj
  fun_prop

@[fun_prop] theorem polyTime_forkAdjacencyTable :
    ComputableInPolyTime forkAdjacencyTable GadgetParameters.enc adjacencyEncoding := by
  unfold forkAdjacencyTable adjacencyEncoding
  fun_prop

end ProbMetricDimProof.Hardness
