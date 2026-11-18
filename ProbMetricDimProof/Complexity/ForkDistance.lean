import ProbMetricDimProof.Complexity.ForkGadget

set_option backward.isDefEq.respectTransparency true

/-! Exact distances and critical-edge observations of the fork gadget. -/

namespace ProbMetricDimProof.Hardness

open ProbMetricDimProof.Graph SimpleGraph
attribute [local instance] Classical.propDecidable

variable {α ε : Type*} {m : Nat} (D : EdgeList α ε)

@[simp] theorem fork_landmark_core_adj (i : ForkCoordinate α ε m) (v : ForkCore α ε) :
    (forkGraph D m).Adj (forkLandmark i) (forkCoreVertex v) ↔ ¬ forkMissing D i v := by
  simp [forkGraph, forkSpoke, forkLandmark, forkCoreVertex]

@[simp] theorem fork_core_adj (u v : ForkCore α ε) :
    (forkGraph D m).Adj (forkCoreVertex u) (forkCoreVertex v) ↔
      forkCoreSpoke D u v ∨ forkCoreSpoke D v u := Iff.rfl

@[simp] theorem fork_connector_core_not_adj (v : ForkCore α ε) :
    ¬ (forkGraph D m).Adj forkConnector (forkCoreVertex v) := by
  simp [forkGraph, forkSpoke, forkConnector, forkCoreVertex]

@[simp] theorem fork_landmarks_not_adj (i j : ForkCoordinate α ε m) :
    ¬ (forkGraph D m).Adj (forkLandmark i) (forkLandmark j) := by
  simp [forkGraph, forkSpoke, forkLandmark]

private theorem dist_two {V : Type*} (G : SimpleGraph V) (hc : G.Connected)
    {u v w : V} (hne : u ≠ v) (hna : ¬ G.Adj u v) (hu : G.Adj u w) (hv : G.Adj v w) :
    G.dist u v = 2 := by
  have he : G.edist u v = 2 := edist_eq_two_iff.mpr ⟨hne, hna, ⟨w, hu, hv⟩⟩
  have hh := (hc u v).coe_dist_eq_edist.trans he
  exact_mod_cast hh

theorem fork_core_dist (u v : ForkCore α ε) :
    (forkGraph D m).dist (forkCoreVertex u) (forkCoreVertex v) =
      if u = v then 0 else if (forkGraph D m).Adj (forkCoreVertex u) (forkCoreVertex v)
        then 1 else 2 := by
  split_ifs with huv ha
  · subst v
    exact dist_self
  · exact dist_eq_one_iff_adj.mpr ha
  · let j : Fin (m + 3) := ⟨0, by omega⟩
    exact dist_two _ (forkGraph_connected D m) (by simpa [forkCoreVertex] using huv) ha
      (fork_spare_core D j u).symm (fork_spare_core D j v).symm

theorem fork_connector_core_dist (v : ForkCore α ε) :
    (forkGraph D m).dist forkConnector (forkCoreVertex v) = 2 := by
  let j : Fin (m + 3) := ⟨0, by omega⟩
  exact dist_two _ (forkGraph_connected D m) (by simp [forkConnector, forkCoreVertex])
    (fork_connector_core_not_adj D v) (fork_connector_landmark D _)
    (fork_spare_core D j v).symm

theorem fork_landmark_dist (i j : ForkCoordinate α ε m) :
    (forkGraph D m).dist (forkLandmark i) (forkLandmark j) = if i = j then 0 else 2 := by
  split_ifs with h
  · subst j
    exact dist_self
  · exact dist_two _ (forkGraph_connected D m) (by simpa [forkLandmark] using h)
      (fork_landmarks_not_adj D i j) (fork_connector_landmark D i).symm
      (fork_connector_landmark D j).symm

theorem fork_zero_core_dist (v : ForkCore α ε) :
    (forkGraph D m).dist (forkLandmark none) (forkCoreVertex v) = 3 := by
  let G := forkGraph D m
  change G.dist (forkLandmark none) (forkCoreVertex v) = 3
  have hc := forkGraph_connected D m
  have hn0 : G.dist (forkLandmark none) (forkCoreVertex v) ≠ 0 := by
    intro h
    have heq := hc.dist_eq_zero_iff.mp h
    simp [forkLandmark, forkCoreVertex] at heq
  have hn1 : G.dist (forkLandmark none) (forkCoreVertex v) ≠ 1 := by
    intro h
    have ha := dist_eq_one_iff_adj.mp h
    simp [G, forkMissing] at ha
  have hn2 : G.dist (forkLandmark none) (forkCoreVertex v) ≠ 2 := by
    intro h
    have he : G.edist (forkLandmark none) (forkCoreVertex v) = 2 := by
      rw [← (hc _ _).coe_dist_eq_edist, h]
      rfl
    obtain ⟨w, h₀, h₁⟩ := (edist_eq_two_iff.mp he).2.2
    rcases w with _ | (⟨i, b⟩ | w)
    · exact fork_connector_core_not_adj D v h₁.symm
    · cases b with
      | none => exact fork_landmarks_not_adj D none i h₀
      | some b =>
        have heq := (fork_leaf_adj_iff D i b (forkCoreVertex v)).mp h₁.symm
        simp [forkCoreVertex, forkLandmark] at heq
    · have ha : ¬ G.Adj (forkLandmark none) (forkCoreVertex w) := by
        simp [G, forkMissing]
      exact ha h₀
  let j : Fin (m + 3) := ⟨0, by omega⟩
  have hle : G.dist (forkLandmark none) (forkCoreVertex v) ≤ 3 := by
    have hh := G.dist_le (Walk.cons (fork_connector_landmark D none).symm
      (Walk.cons (fork_connector_landmark D (some (.inr (.inr j)) ))
        (Walk.cons (fork_spare_core D j v) .nil)))
    simpa using hh
  omega

abbrev ForkCoreEdge (ε : Type*) := (ε × Bool) ⊕ (ε × Bool × Bool)

def forkCoreEdgeEnds (e : ForkCoreEdge ε) : ForkCore α ε × ForkCore α ε :=
  match e with
  | .inl (g, b) => (forkCentre g, forkArm g b)
  | .inr (g, b, t) => (forkArm g b, forkChoice (D.endpoint g b) t)

def forkCoreEdgeColour : ForkCoreEdge ε → ForkColour ε
  | .inl (g, _) => .inl g
  | .inr p => .inr p

theorem forkCoreEdge_adj (e : ForkCoreEdge ε) :
    (forkGraph D m).Adj (forkCoreVertex (forkCoreEdgeEnds D e).1)
      (forkCoreVertex (forkCoreEdgeEnds D e).2) := by
  rcases e with ⟨g, b⟩ | ⟨g, b, t⟩ <;>
    simp [forkCoreEdgeEnds, fork_core_adj, forkCoreSpoke, forkCentre, forkArm, forkChoice]

def forkCoreEdgeObject (e : ForkCoreEdge ε) : (forkGraph D m).edgeSet :=
  edgeOfAdj _ (forkCoreEdge_adj D e)

theorem fork_arm_choice_missing (g : ε) (b t : Bool) (i : ForkCoordinate α ε m) :
    (forkMissing D i (forkArm g b) ∧ forkMissing D i (forkChoice (D.endpoint g b) t)) ↔
      i = none ∨ i = some (.inr (.inl (.inr (g, b, t)))) := by
  rcases i with _ | (v | ((h | ⟨h, c, d⟩) | j))
  · simp [forkMissing]
  · rcases v with ⟨a, c⟩ | ⟨h, c⟩ | h <;>
      simp [forkMissing, forkArm, forkChoice]
  · simp [forkMissing, forkColourIncident, forkCentre, forkArm, forkChoice]
  · simp only [forkMissing, forkColourIncident, forkArm, forkChoice, Sum.inr.injEq,
      Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, false_or, Option.some.injEq,
      Option.some_ne_none, false_or]
    aesop
  · simp [forkMissing]

theorem fork_coreEdge_missing (e : ForkCoreEdge ε) (i : ForkCoordinate α ε m) :
    (forkMissing D i (forkCoreEdgeEnds D e).1 ∧
      forkMissing D i (forkCoreEdgeEnds D e).2) ↔
      i = none ∨ i = some (.inr (.inl (forkCoreEdgeColour e))) := by
  rcases e with ⟨g, b⟩ | ⟨g, b, t⟩
  · exact fork_centre_arm_missing D g b i
  · exact fork_arm_choice_missing D g b t i

theorem fork_landmark_core_pos (i : ForkCoordinate α ε m) (v : ForkCore α ε) :
    0 < (forkGraph D m).dist (forkLandmark i) (forkCoreVertex v) :=
  (forkGraph_connected D m).pos_dist_of_ne (by simp [forkLandmark, forkCoreVertex])

theorem fork_coreEdge_landmark_one (e : ForkCoreEdge ε) (i : ForkCoordinate α ε m) :
    edgeDist (forkGraph D m) (forkLandmark i) (forkCoreEdgeObject D e) = 1 ↔
      i ≠ none ∧ i ≠ some (.inr (.inl (forkCoreEdgeColour e))) := by
  have hp := fork_landmark_core_pos D i (forkCoreEdgeEnds D e).1
  have hq := fork_landmark_core_pos D i (forkCoreEdgeEnds D e).2
  have ha : (forkGraph D m).dist (forkLandmark i)
      (forkCoreVertex (forkCoreEdgeEnds D e).1) = 1 ↔
        ¬ forkMissing D i (forkCoreEdgeEnds D e).1 := by
    rw [dist_eq_one_iff_adj, fork_landmark_core_adj]
  have hb : (forkGraph D m).dist (forkLandmark i)
      (forkCoreVertex (forkCoreEdgeEnds D e).2) = 1 ↔
        ¬ forkMissing D i (forkCoreEdgeEnds D e).2 := by
    rw [dist_eq_one_iff_adj, fork_landmark_core_adj]
  rw [forkCoreEdgeObject, edgeDist_edgeOfAdj]
  have hmissing := fork_coreEdge_missing D e i
  constructor
  · intro h
    have hn : ¬ (forkMissing D i (forkCoreEdgeEnds D e).1 ∧
        forkMissing D i (forkCoreEdgeEnds D e).2) := by
      rintro ⟨hu, hv⟩
      have hnu := not_congr ha |>.mpr (not_not.mpr hu)
      have hnv := not_congr hb |>.mpr (not_not.mpr hv)
      omega
    exact not_or.mp (fun hi => hn (hmissing.mpr hi))
  · rintro ⟨hi, hc⟩
    have hn : ¬ (forkMissing D i (forkCoreEdgeEnds D e).1 ∧
        forkMissing D i (forkCoreEdgeEnds D e).2) :=
      fun hh => (not_or.mpr ⟨hi, hc⟩) (hmissing.mp hh)
    rcases not_and_or.mp hn with hu | hv
    · have hu1 := ha.mpr hu
      omega
    · have hv1 := hb.mpr hv
      omega

theorem fork_coreEdge_zero_dist (e : ForkCoreEdge ε) :
    edgeDist (forkGraph D m) (forkLandmark none) (forkCoreEdgeObject D e) = 3 := by
  rw [forkCoreEdgeObject, edgeDist_edgeOfAdj, fork_zero_core_dist, fork_zero_core_dist]
  rfl

theorem fork_critical_landmark_dist (g : ε) (b : Bool) (i : ForkCoordinate α ε m) :
    edgeDist (forkGraph D m) (forkLandmark i) (forkCoreEdgeObject D (.inl (g, b))) =
      if i = none then 3 else if i = some (.inr (.inl (.inl g))) then 2 else 1 := by
  split_ifs with h0 hg
  · subst i
    exact fork_coreEdge_zero_dist D _
  · subst i
    have hp := fork_landmark_core_pos (m := m) D (some (.inr (.inl (.inl g)))) (forkCentre g)
    have hq := fork_landmark_core_pos (m := m) D (some (.inr (.inl (.inl g)))) (forkArm g b)
    have hnp : (forkGraph D m).dist (forkLandmark (some (.inr (.inl (.inl g)))))
        (forkCoreVertex (forkCentre g)) ≠ 1 := by
      intro hh
      have ha := (fork_landmark_core_adj D _ _).mp (dist_eq_one_iff_adj.mp hh)
      simp [forkMissing, forkColourIncident] at ha
    have hnq : (forkGraph D m).dist (forkLandmark (some (.inr (.inl (.inl g)))))
        (forkCoreVertex (forkArm g b)) ≠ 1 := by
      intro hh
      have ha := (fork_landmark_core_adj D _ _).mp (dist_eq_one_iff_adj.mp hh)
      cases b <;> simp [forkMissing, forkColourIncident] at ha
    have hla : (forkGraph D m).Adj (forkLandmark (some (.inr (.inl (.inl g)))))
        (forkCoreVertex (forkChoice (D.endpoint g b) false)) := by
      simp [fork_landmark_core_adj, forkMissing, forkColourIncident, forkChoice, forkArm, forkCentre]
    have haa : (forkGraph D m).Adj (forkCoreVertex (forkChoice (D.endpoint g b) false))
        (forkCoreVertex (forkArm g b)) := by
      simp [fork_core_adj, forkCoreSpoke, forkChoice, forkArm]
    have hle := (forkGraph D m).dist_le (Walk.cons hla (Walk.cons haa .nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle
    rw [forkCoreEdgeObject, edgeDist_edgeOfAdj]
    change min ((forkGraph D m).dist _ (forkCoreVertex (forkCentre g)))
      ((forkGraph D m).dist _ (forkCoreVertex (forkArm g b))) = 2
    omega
  · exact (fork_coreEdge_landmark_one D (.inl (g, b)) i).mpr ⟨h0, hg⟩

theorem fork_critical_choice_dist (g : ε) (b t : Bool) (a : α) :
    edgeDist (forkGraph D m) (forkCoreVertex (forkChoice a t))
      (forkCoreEdgeObject D (.inl (g, b))) = if D.endpoint g b = a then 1 else 2 := by
  rw [forkCoreEdgeObject, edgeDist_edgeOfAdj]
  change min ((forkGraph D m).dist (forkCoreVertex (forkChoice a t)) (forkCoreVertex (forkCentre g)))
    ((forkGraph D m).dist (forkCoreVertex (forkChoice a t)) (forkCoreVertex (forkArm g b))) = _
  simp [fork_core_dist, fork_core_adj, forkCoreSpoke, forkChoice, forkArm, forkCentre]
  split_ifs <;> omega

theorem fork_critical_arm_dist (g h : ε) (b t : Bool) :
    edgeDist (forkGraph D m) (forkCoreVertex (forkArm h t))
      (forkCoreEdgeObject D (.inl (g, b))) = if h = g then if t = b then 0 else 1 else 2 := by
  rw [forkCoreEdgeObject, edgeDist_edgeOfAdj]
  change min ((forkGraph D m).dist (forkCoreVertex (forkArm h t)) (forkCoreVertex (forkCentre g)))
    ((forkGraph D m).dist (forkCoreVertex (forkArm h t)) (forkCoreVertex (forkArm g b))) = _
  simp [fork_core_dist, fork_core_adj, forkCoreSpoke, forkArm, forkCentre]
  split_ifs <;> simp_all

theorem fork_critical_centre_dist (g h : ε) (b : Bool) :
    edgeDist (forkGraph D m) (forkCoreVertex (forkCentre h))
      (forkCoreEdgeObject D (.inl (g, b))) = if h = g then 0 else 2 := by
  rw [forkCoreEdgeObject, edgeDist_edgeOfAdj]
  change min ((forkGraph D m).dist (forkCoreVertex (forkCentre h)) (forkCoreVertex (forkCentre g)))
    ((forkGraph D m).dist (forkCoreVertex (forkCentre h)) (forkCoreVertex (forkArm g b))) = _
  simp [fork_core_dist, fork_core_adj, forkCoreSpoke, forkArm, forkCentre]
  split_ifs <;> simp_all

section Finite

variable [Fintype α] [Fintype ε]

theorem fork_leaf_dist (i : ForkCoordinate α ε m) (b : Bool) (v : ForkVertex α ε m)
    (h : v ≠ forkLeaf i b) :
    (forkGraph D m).dist (forkLeaf i b) v = (forkGraph D m).dist (forkLandmark i) v + 1 := by
  have hh := leaf_dist_eq_parent_add_one _ (forkGraph_connected D m)
    (fork_leaf_degree D i b) (fork_landmark_leaf D i b).symm h
  simpa only [dist_comm] using hh

theorem fork_leaf_coreEdge_dist (i : ForkCoordinate α ε m) (b : Bool) (e : ForkCoreEdge ε) :
    edgeDist (forkGraph D m) (forkLeaf i b) (forkCoreEdgeObject D e) =
      edgeDist (forkGraph D m) (forkLandmark i) (forkCoreEdgeObject D e) + 1 := by
  rw [forkCoreEdgeObject, edgeDist_edgeOfAdj, edgeDist_edgeOfAdj,
    fork_leaf_dist D i b _ (by simp [forkLeaf, forkCoreVertex]),
    fork_leaf_dist D i b _ (by simp [forkLeaf, forkCoreVertex])]
  omega

end Finite

end ProbMetricDimProof.Hardness
