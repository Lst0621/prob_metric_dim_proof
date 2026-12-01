import ProbMetricDimProof.Complexity.UnifiedSignature
import ProbMetricDimProof.Graph.CoTwoEdges

/-! Exact edge and mixed resolving families of the shared gadget. -/

namespace ProbMetricDimProof.Hardness.Unified

open ProbMetricDimProof.Graph SimpleGraph

attribute [local instance] Classical.propDecidable

variable {α ε : Type*} {m : Nat} (D : Source α ε)

private theorem probeCentre_eq_probeEdge (g : ε) (b : Bool) :
    coreEdge (m := m) D (.probeCentre g b) =
      probeEdge D g b (centre (.test g)) (probe_centre_adj D g false) :=
  Subtype.ext Sym2.eq_swap

private theorem probeShield_eq_probeEdge (g : ε) (b : Bool) (x : α) (hx : D.incident g x) :
    coreEdge (m := m) D (.probeShield g b x hx) =
      probeEdge D g b (centre (.shield x)) ((probe_shield_adj D g false x).mpr hx) :=
  Subtype.ext Sym2.eq_swap

private theorem coreObj_agree_of_erased (S : Finset (Vertex α ε m)) (hp : HitsProbes D S)
    (l l' : CoreObject D m) (h : eraseProbeFlag D l = eraseProbeFlag D l')
    (he : ∀ w ∈ S, (mixedSystem (graph D)).dist w (coreObj D l) =
      (mixedSystem (graph D)).dist w (coreObj D l')) : coreObj D l = coreObj D l' := by
  rcases l with (v | e) <;> rcases l' with (v' | e')
  · cases v <;> cases v' <;> simp [eraseProbeFlag] at h <;> try (subst_vars; rfl)
    case probe.probe g b g' b' =>
      subst g'
      obtain ⟨w, hw, hw'⟩ := hp g
      have he' := he w hw
      simp only [coreObj, mixed_dist_vertex] at he'
      have hn := (probe_vertex_dist_ne_iff D g w).mpr hw'
      cases b <;> cases b' <;> try rfl
      · exact (hn he'.symm).elim
      · exact (hn he').elim
  · cases v <;> cases e' <;> simp [eraseProbeFlag] at h
  · cases e <;> cases v' <;> simp [eraseProbeFlag] at h
  · cases e <;> cases e' <;> simp [eraseProbeFlag] at h <;> try (subst_vars; rfl)
    all_goals try (obtain ⟨rfl, rfl⟩ := h; rfl)
    case probeCentre.probeCentre g b g' b' =>
      subst g'
      obtain ⟨w, hw, hw'⟩ := hp g
      have he' := he w hw
      simp only [coreObj, mixed_dist_edge, probeCentre_eq_probeEdge] at he'
      have hn := (probe_edge_dist_ne_iff D g (centre (.test g)) w (probe_centre_adj D g false)).mpr hw'
      cases b <;> cases b' <;> try rfl
      · exact (hn he'.symm).elim
      · exact (hn he').elim
    case probeShield.probeShield g b x hx g' b' x' hx' =>
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨w, hw, hw'⟩ := hp g
      have he' := he w hw
      simp only [coreObj, mixed_dist_edge, probeShield_eq_probeEdge] at he'
      have hn := (probe_edge_dist_ne_iff D g (centre (.shield x)) w
        ((probe_shield_adj D g false x).mpr hx)).mpr hw'
      cases b <;> cases b' <;> try rfl
      · exact (hn he'.symm).elim
      · exact (hn he').elim

section Finite

variable [Fintype α] [Fintype ε]

omit [Fintype α] [Fintype ε] in
private theorem select_leaf (S : Finset (Vertex α ε m)) (hS : HitsLeafPairs S)
    (c : Centre α ε m) : ∃ b, leaf c b ∈ S := by
  rcases hS c with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

theorem leaf_coreObj_dist (c : Centre α ε m) (b : Bool) (l : CoreObject D m) :
    (mixedSystem (graph D)).dist (leaf c b) (coreObj D l) =
      (mixedSystem (graph D)).dist (centre c) (coreObj D l) + 1 := by
  rw [coreObj_dist, coreObj_dist, leaf_dist D c b _ (by simp), leaf_dist D c b _ (by simp)]
  omega

private theorem coreObj_agree (S : Finset (Vertex α ε m)) (hl : HitsLeafPairs S)
    (hp : HitsProbes D S) (l l' : CoreObject D m)
    (he : ∀ w ∈ S, (mixedSystem (graph D)).dist w (coreObj D l) =
      (mixedSystem (graph D)).dist w (coreObj D l')) : coreObj D l = coreObj D l' := by
  have hh (c : Centre α ε m) : (mixedSystem (graph D)).dist (centre c) (coreObj D l) =
      (mixedSystem (graph D)).dist (centre c) (coreObj D l') := by
    obtain ⟨b, hb⟩ := select_leaf S hl c
    have h := he (leaf c b) hb
    rw [leaf_coreObj_dist, leaf_coreObj_dist] at h
    omega
  exact coreObj_agree_of_erased D S hp l l'
    (eraseProbeFlag_eq_of_signature D l l' (sameSignature_of_dist_eq D l l' hh)) he

omit [Fintype α] [Fintype ε] in
private theorem pendant_of_leaf_mem (c : Centre α ε m) (b : Bool) (e : (graph (m := m) D).edgeSet)
    (h : leaf c b ∈ e.val) : e = pendant D c b := by
  obtain ⟨v, hv, rfl⟩ := edge_endpoints_from_mem (graph D) e h
  obtain rfl := (leaf_adj_iff D c b v).mp hv
  exact Subtype.ext Sym2.eq_swap

omit [Fintype α] [Fintype ε] in
private theorem pendant_self_dist (c : Centre α ε m) (b : Bool) :
    edgeDist (graph D) (leaf c b) (pendant D c b) = 0 := by
  simp [pendant, edgeDist_edgeOfAdj]

private theorem pendant_dist (c : Centre α ε m) (b : Bool) (w : Vertex α ε m)
    (h : w ≠ leaf c b) : edgeDist (graph D) w (pendant D c b) = (graph D).dist w (centre c) :=
  leaf_edgeDist_eq_parent _ (connected D) (leaf_degree D c b) (leaf_centre_adj D c b) h

private theorem leaf_edge_dist (c : Centre α ε m) (b : Bool) (e : (graph (m := m) D).edgeSet)
    (h : leaf c b ∉ e.val) : edgeDist (graph D) (leaf c b) e = edgeDist (graph D) (centre c) e + 1 := by
  obtain ⟨u, v, huv, rfl⟩ := exists_edge_endpoints (graph D) e
  have hu : u ≠ leaf c b := fun he => h (by simp [edgeOfAdj, he])
  have hv : v ≠ leaf c b := fun he => h (by simp [edgeOfAdj, he])
  rw [edgeDist_edgeOfAdj, edgeDist_edgeOfAdj, leaf_dist D c b u hu, leaf_dist D c b v hv]
  omega

omit [Fintype α] [Fintype ε] in
private theorem closer_centre (c : Centre α ε m) (v : Core α ε m)
    (hv : (graph D).Adj (centre c) (.inl v)) :
    ∃ d : Centre α ε m, d ≠ c ∧ (graph D).dist (centre d) (.inl v) < (graph D).dist (centre d) (centre c) := by
  have step (d : Centre α ε m) (hd : d ≠ c) (had : (graph D).Adj (centre d) (.inl v))
      (hcd : ¬(graph D).Adj (centre d) (centre c)) :
      (graph D).dist (centre d) (.inl v) < (graph D).dist (centre d) (centre c) := by
    rw [dist_eq_one_iff_adj.mpr had]
    have hp := (connected D).pos_dist_of_ne (u := centre d) (v := centre c) (by simpa using hd)
    have hn : (graph D).dist (centre d) (centre c) ≠ 1 := fun h => hcd (dist_eq_one_iff_adj.mp h)
    omega
  cases v with
  | hub =>
    obtain ⟨i, hi⟩ := exists_other_spare c
    exact ⟨.spare i, hi, step (.spare i) hi (hub_centre_adj D _).symm
      (by cases c <;> simp [graph, spoke, coreSpoke])⟩
  | centre d =>
    have hd : d ≠ c := fun h => hv.ne (by simp [h])
    exact ⟨d, hd, by
      rw [show (Sum.inl (Core.centre d) : Vertex α ε m) = centre d from rfl, SimpleGraph.dist_self]
      exact (connected D).pos_dist_of_ne (by simpa using hd)⟩
  | choice x =>
    cases c with
    | anchor y b =>
      have he : x = y := by simpa [graph, spoke, coreSpoke] using hv
      subst y
      have hne : (Centre.anchor x (!b) : Centre α ε m) ≠ .anchor x b := by cases b <;> simp
      exact ⟨.anchor x (!b), hne, step _ hne (choice_anchor_adj D x (!b)).symm
        (by simp [graph, spoke, coreSpoke])⟩
    | shield | test | spare => simp [graph, spoke, coreSpoke] at hv
  | probe g b =>
    cases c with
    | test h =>
      have ha := (probe_shield_adj (m := m) D g b (D.src g)).mpr (D.src_incident g)
      exact ⟨.shield (D.src g), by simp,
        step _ (by simp) ha.symm (by simp [graph, spoke, coreSpoke])⟩
    | shield x =>
      exact ⟨.test g, by simp, step _ (by simp) (probe_centre_adj D g b).symm
        (by simp [graph, spoke, coreSpoke])⟩
    | anchor | spare => simp [graph, spoke, coreSpoke] at hv

private theorem pendant_agree (S : Finset (Vertex α ε m)) (hL : HitsLeafPairs S)
    (c : Centre α ε m) (b : Bool) (e : (graph (m := m) D).edgeSet)
    (h : ∀ w ∈ S, edgeDist (graph D) w (pendant D c b) = edgeDist (graph D) w e) :
    e = pendant D c b := by
  obtain ⟨a, ha⟩ := select_leaf S hL c
  by_cases hab : a = b
  · subst a
    apply pendant_of_leaf_mem D c b e
    rw [← edgeDist_eq_zero_iff _ (connected D), ← h _ ha, pendant_self_dist]
  have hne : leaf c a ≠ leaf c b := by simpa using hab
  have hd : edgeDist (graph D) (leaf c a) e = 1 := by
    rw [← h _ ha, pendant_dist D c b _ hne, dist_eq_one_iff_adj.mpr (leaf_centre_adj D c a)]
  have hno : leaf c a ∉ e.val := by
    intro hm
    have hz := (edgeDist_eq_zero_iff _ (connected D) _ _).mpr hm
    omega
  have hmc : centre c ∈ e.val := by
    rw [← edgeDist_eq_zero_iff _ (connected D)]
    rw [leaf_edge_dist D c a e hno] at hd
    omega
  obtain ⟨v, hv, rfl⟩ := edge_endpoints_from_mem (graph D) e hmc
  rcases v with (v | ⟨d, b'⟩)
  · obtain ⟨d, hdc, hclose⟩ := closer_centre D c v hv
    obtain ⟨f, hf⟩ := select_leaf S hL d
    have hne' : leaf d f ≠ leaf c b := by simp [hdc]
    have hh := h (leaf d f) hf
    rw [pendant_dist D c b _ hne', edgeDist_edgeOfAdj,
      leaf_dist D d f (centre c) (by simp), leaf_dist D d f (.inl v) (by simp)] at hh
    omega
  · have he := (leaf_adj_iff D d b' (centre c)).mp hv.symm
    have hcd : c = d := by simpa using he
    subst d
    have hb' : a ≠ b' := fun he => hno (by simp [edgeOfAdj, he])
    have hbb' : b = b' := by cases a <;> cases b <;> cases b' <;> simp_all
    subst b'
    rfl

theorem edge_resolving_iff (S : Finset (Vertex α ε m)) :
    (edgeSystem (graph D)).Resolving S ↔ HitsLeafPairs S ∧ HitsProbes D S := by
  classical
  constructor
  · intro h
    exact ⟨edge_hits_leaf_pairs D S h, edge_hits_probes D S h⟩
  · rintro ⟨hL, hP⟩ e e' hne
    by_contra hn
    have he : ∀ w ∈ S, edgeDist (graph D) w e = edgeDist (graph D) w e' := by
      intro w hw
      by_contra hd
      exact hn ⟨w, hw, hd⟩
    rcases edge_cases D e with ⟨c, b, rfl⟩ | ⟨l, rfl⟩
    · exact hne (pendant_agree D S hL c b e' he).symm
    rcases edge_cases D e' with ⟨c, b, rfl⟩ | ⟨l', rfl⟩
    · exact hne (pendant_agree D S hL c b _ (fun w hw => (he w hw).symm))
    · exact hne (ResolverSystem.MixedObj.edge.inj (coreObj_agree D S hL hP (.inr l) (.inr l') he))

omit [Fintype α] [Fintype ε] in
private theorem leaf_mixed_zero (c : Centre α ε m) (b : Bool) (x : MixedObject (graph (m := m) D))
    (h : (mixedSystem (graph D)).dist (leaf c b) x = 0) :
    x = .vertex (leaf c b) ∨ x = .edge (pendant D c b) := by
  cases x with
  | vertex v => exact Or.inl (congrArg _ ((connected D).dist_eq_zero_iff.mp h).symm)
  | edge e => exact Or.inr (congrArg _ (pendant_of_leaf_mem D c b e
      ((edgeDist_eq_zero_iff _ (connected D) _ _).mp h)))

private theorem leaf_ne_pendant_twin_dist (c : Centre α ε m) (b : Bool) :
    (mixedSystem (graph D)).dist (leaf c (!b)) (.vertex (leaf c b)) ≠
      (mixedSystem (graph D)).dist (leaf c (!b)) (.edge (pendant D c b)) := by
  have hne : leaf c (!b) ≠ leaf c b := by cases b <;> simp
  simp only [mixed_dist_vertex, mixed_dist_edge, pendant_dist D c b _ hne,
    dist_distinct_leaves D c c (!b) b hne, SimpleGraph.dist_self, zero_add,
    dist_eq_one_iff_adj.mpr (leaf_centre_adj D c (!b))]
  omega

private theorem agree_leaf (S : Finset (Vertex α ε m)) (hl : ContainsLeaves S)
    (c : Centre α ε m) (b : Bool) (y : MixedObject (graph (m := m) D))
    (he : ∀ w ∈ S, (mixedSystem (graph D)).dist w (.vertex (leaf c b)) =
      (mixedSystem (graph D)).dist w y) : y = .vertex (leaf c b) := by
  have hz := (he _ (hl c b)).symm
  simp only [mixed_dist_vertex, SimpleGraph.dist_self] at hz
  rcases leaf_mixed_zero D c b y hz with h | rfl
  · exact h
  · exact (leaf_ne_pendant_twin_dist D c b (he _ (hl c (!b)))).elim

private theorem agree_pendant (S : Finset (Vertex α ε m)) (hl : ContainsLeaves S)
    (c : Centre α ε m) (b : Bool) (y : MixedObject (graph (m := m) D))
    (he : ∀ w ∈ S, (mixedSystem (graph D)).dist w (.edge (pendant D c b)) =
      (mixedSystem (graph D)).dist w y) : y = .edge (pendant D c b) := by
  have hz := (he _ (hl c b)).symm
  simp only [mixed_dist_edge, pendant_self_dist] at hz
  rcases leaf_mixed_zero D c b y hz with rfl | h
  · exact (leaf_ne_pendant_twin_dist D c b (he _ (hl c (!b))).symm).elim
  · exact h

omit [Fintype α] [Fintype ε] in
private theorem mixed_cases (x : MixedObject (graph (m := m) D)) :
    (∃ c b, x = .vertex (leaf c b)) ∨ (∃ c b, x = .edge (pendant D c b)) ∨ ∃ l, x = coreObj D l := by
  cases x with
  | vertex v =>
    rcases v with (v | ⟨c, b⟩)
    · exact Or.inr (Or.inr ⟨.inl v, rfl⟩)
    · exact Or.inl ⟨c, b, rfl⟩
  | edge e =>
    rcases edge_cases D e with ⟨c, b, rfl⟩ | ⟨l, rfl⟩
    · exact Or.inr (Or.inl ⟨c, b, rfl⟩)
    · exact Or.inr (Or.inr ⟨.inr l, rfl⟩)

theorem mixed_resolving_iff (S : Finset (Vertex α ε m)) :
    (mixedSystem (graph D)).Resolving S ↔ ContainsLeaves S ∧ HitsProbes D S := by
  classical
  constructor
  · intro h
    exact ⟨mixed_contains_leaves D S h, mixed_hits_probes D S h⟩
  · rintro ⟨hL, hP⟩ x y hne
    by_contra hn
    have he : ∀ w ∈ S, (mixedSystem (graph D)).dist w x = (mixedSystem (graph D)).dist w y := by
      intro w hw
      by_contra hd
      exact hn ⟨w, hw, hd⟩
    rcases mixed_cases D x with ⟨c, b, rfl⟩ | ⟨c, b, rfl⟩ | ⟨l, rfl⟩
    · exact hne (agree_leaf D S hL c b y he).symm
    · exact hne (agree_pendant D S hL c b y he).symm
    rcases mixed_cases D y with ⟨c, b, rfl⟩ | ⟨c, b, rfl⟩ | ⟨l', rfl⟩
    · exact hne (agree_leaf D S hL c b _ (fun w hw => (he w hw).symm))
    · exact hne (agree_pendant D S hL c b _ (fun w hw => (he w hw).symm))
    · exact hne (coreObj_agree D S (fun c => Or.inl (hL c false)) hP l l' he)

end Finite

end ProbMetricDimProof.Hardness.Unified
