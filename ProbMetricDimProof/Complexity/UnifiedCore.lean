import ProbMetricDimProof.Complexity.UnifiedVertexResolving

/-! Centre signatures for the non-pendant part of the shared gadget. -/

namespace ProbMetricDimProof.Hardness.Unified

open ProbMetricDimProof.Graph SimpleGraph

attribute [local instance] Classical.propDecidable

variable {α ε : Type*} {m : Nat} (D : Source α ε)

/-- Every edge is pendant or has one of the six core forms. -/
inductive CoreEdge (D : Source α ε) (m : Nat) where
  | hub (c : Centre α ε m)
  | shieldAnchor (x : α) (b : Bool)
  | choiceAnchor (x : α) (b : Bool)
  | probeCentre (g : ε) (b : Bool)
  | probeShield (g : ε) (b : Bool) (x : α) (hx : D.incident g x)
  | probeChoice (g : ε) (x : α) (hx : D.incident g x)

def coreEnds : CoreEdge D m → Core α ε m × Core α ε m
  | .hub c => (.hub, .centre c)
  | .shieldAnchor x b => (.centre (.shield x), .centre (.anchor x b))
  | .choiceAnchor x b => (.choice x, .centre (.anchor x b))
  | .probeCentre g b => (.probe g b, .centre (.test g))
  | .probeShield g b x _ => (.probe g b, .centre (.shield x))
  | .probeChoice g x _ => (.probe g true, .choice x)

theorem coreEnds_spoke (e : CoreEdge D m) :
    coreSpoke D (coreEnds D e).1 (coreEnds D e).2 := by
  cases e <;> simp_all [coreEnds, coreSpoke]

def coreEdge (e : CoreEdge D m) : (graph (m := m) D).edgeSet :=
  edgeOfAdj _ (u := .inl (coreEnds D e).1) (v := .inl (coreEnds D e).2)
    (Or.inl (coreEnds_spoke D e))

def pendant (c : Centre α ε m) (b : Bool) : (graph (m := m) D).edgeSet :=
  edgeOfAdj _ (leaf_centre_adj D c b).symm

private theorem coreSpoke_label (u v : Core α ε m) (h : coreSpoke D u v) :
    ∃ e : CoreEdge D m, coreEnds D e = (u, v) := by
  cases u <;> cases v <;> simp only [coreSpoke] at h
  case hub.centre c => exact ⟨.hub c, rfl⟩
  case centre.centre c d =>
    cases c <;> cases d <;> simp only at h
    subst_vars
    exact ⟨.shieldAnchor _ _, rfl⟩
  case choice.centre x c =>
    cases c <;> simp only at h
    subst_vars
    exact ⟨.choiceAnchor _ _, rfl⟩
  case probe.centre g b c =>
    cases c <;> simp only at h
    · exact ⟨.probeShield g b _ h, rfl⟩
    · subst_vars
      exact ⟨.probeCentre _ _, rfl⟩
  case probe.choice g b x =>
    cases b <;> simp only at h
    exact ⟨.probeChoice g x h, rfl⟩

private theorem spoke_label {u v : Vertex α ε m} (h : spoke D u v) :
    (∃ c b, s(u, v) = (pendant D c b).val) ∨ ∃ e, s(u, v) = (coreEdge D e).val := by
  rcases u with (u | ⟨c, b⟩) <;> rcases v with (v | ⟨d, a⟩) <;> simp only [spoke] at h
  · obtain ⟨e, he⟩ := coreSpoke_label D u v h
    refine Or.inr ⟨e, ?_⟩
    change s(Sum.inl u, Sum.inl v) = s(Sum.inl (coreEnds D e).1, Sum.inl (coreEnds D e).2)
    rw [he]
  · cases u <;> simp only at h
    subst_vars
    exact Or.inl ⟨_, _, rfl⟩

theorem edge_cases (e : (graph (m := m) D).edgeSet) :
    (∃ c b, e = pendant D c b) ∨ ∃ l, e = coreEdge D l := by
  obtain ⟨u, v, h, rfl⟩ := exists_edge_endpoints (graph D) e
  change spoke D u v ∨ spoke D v u at h
  rcases h with h | h
  · rcases spoke_label D h with ⟨c, b, hh⟩ | ⟨l, hh⟩
    · exact Or.inl ⟨c, b, Subtype.ext hh⟩
    · exact Or.inr ⟨l, Subtype.ext hh⟩
  · rcases spoke_label D h with ⟨c, b, hh⟩ | ⟨l, hh⟩
    · exact Or.inl ⟨c, b, Subtype.ext (Sym2.eq_swap.trans hh)⟩
    · exact Or.inr ⟨l, Subtype.ext (Sym2.eq_swap.trans hh)⟩

abbrev CoreObject (D : Source α ε) (m : Nat) := Core α ε m ⊕ CoreEdge D m

def coreObj : CoreObject D m → MixedObject (graph (m := m) D)
  | .inl v => .vertex (.inl v)
  | .inr e => .edge (coreEdge D e)

def ends : CoreObject D m → Core α ε m × Core α ε m
  | .inl v => (v, v)
  | .inr e => coreEnds D e

theorem coreObj_dist (w : Vertex α ε m) (l : CoreObject D m) :
    (mixedSystem (graph D)).dist w (coreObj D l) =
      min ((graph D).dist w (.inl (ends D l).1)) ((graph D).dist w (.inl (ends D l).2)) := by
  cases l <;> simp [coreObj, ends, coreEdge]

def zeroAt (l : CoreObject D m) (c : Centre α ε m) : Prop :=
  .centre c = (ends D l).1 ∨ .centre c = (ends D l).2

def nearAt (l : CoreObject D m) (c : Centre α ε m) : Prop :=
  zeroAt D l c ∨ (graph D).Adj (centre c) (.inl (ends D l).1) ∨
    (graph D).Adj (centre c) (.inl (ends D l).2)

theorem zeroAt_iff_dist (l : CoreObject D m) (c : Centre α ε m) :
    zeroAt D l c ↔ (mixedSystem (graph D)).dist (centre c) (coreObj D l) = 0 := by
  rw [coreObj_dist, Nat.min_eq_zero_iff]
  simp [zeroAt, (connected D).dist_eq_zero_iff]

theorem nearAt_iff_dist (l : CoreObject D m) (c : Centre α ε m) :
    nearAt D l c ↔ (mixedSystem (graph D)).dist (centre c) (coreObj D l) ≤ 1 := by
  rw [coreObj_dist, min_le_iff]
  simp only [Nat.le_one_iff_eq_zero_or_eq_one, dist_eq_one_iff_adj,
    (connected D).dist_eq_zero_iff, nearAt, zeroAt, Sum.inl.injEq]
  tauto

def SameSignature (l l' : CoreObject D m) : Prop :=
  (∀ c, zeroAt D l c ↔ zeroAt D l' c) ∧ (∀ c, nearAt D l c ↔ nearAt D l' c)

theorem sameSignature_of_dist_eq (l l' : CoreObject D m)
    (h : ∀ c, (mixedSystem (graph D)).dist (centre c) (coreObj D l) =
      (mixedSystem (graph D)).dist (centre c) (coreObj D l')) : SameSignature D l l' := by
  exact ⟨fun c => by rw [zeroAt_iff_dist, zeroAt_iff_dist, h c],
    fun c => by rw [nearAt_iff_dist, nearAt_iff_dist, h c]⟩

def hasHub : CoreObject D m → Prop
  | .inl .hub | .inr (.hub _) => True
  | _ => False

def testTag : CoreObject D m → Option ε
  | .inl (.centre (.test g)) | .inl (.probe g _) | .inr (.probeCentre g _) |
      .inr (.probeShield g _ _ _) | .inr (.probeChoice g _ _) => some g
  | _ => none

private def spare0 : Centre α ε m := .spare ⟨0, by omega⟩
private def spare1 : Centre α ε m := .spare ⟨1, by omega⟩

private theorem spare0_ne_spare1 : (spare0 : Centre α ε m) ≠ spare1 := by
  simp [spare0, spare1]

theorem hasHub_iff (l : CoreObject D m) :
    hasHub D l ↔ nearAt D l spare0 ∧ nearAt D l spare1 := by
  rcases l with (v | e)
  · cases v with
    | centre c =>
      cases c <;> simp [hasHub, nearAt, zeroAt, ends, graph, spoke, coreSpoke, spare0, spare1]
      intro h0 h1
      exact (spare0_ne_spare1 (α := α) (ε := ε) (m := m))
        (congrArg Centre.spare (h0.trans h1.symm))
    | hub | choice | probe => simp [hasHub, nearAt, zeroAt, ends, graph, spoke, coreSpoke, spare0, spare1]
  · cases e <;> simp [hasHub, nearAt, zeroAt, ends, coreEnds, graph, spoke, coreSpoke, spare0, spare1]

theorem nearAt_test_iff (l : CoreObject D m) (g : ε) :
    nearAt D l (.test g) ↔ hasHub D l ∨ testTag D l = some g := by
  rcases l with (v | e)
  · cases v with
    | centre c => cases c <;> simp [hasHub, testTag, nearAt, zeroAt, ends, graph, spoke, coreSpoke, eq_comm]
    | hub | choice | probe => simp [hasHub, testTag, nearAt, zeroAt, ends, graph, spoke, coreSpoke]
  · cases e <;> simp [hasHub, testTag, nearAt, zeroAt, ends, coreEnds, graph, spoke, coreSpoke, eq_comm]

theorem sameSignature_hasHub {l l' : CoreObject D m} (h : SameSignature D l l') :
    hasHub D l ↔ hasHub D l' := by rw [hasHub_iff, hasHub_iff, h.2 spare0, h.2 spare1]

theorem sameSignature_testTag {l l' : CoreObject D m} (h : SameSignature D l l')
    (hn : ¬ hasHub D l) : testTag D l = testTag D l' := by
  have hn' := (sameSignature_hasHub D h).not.mp hn
  have ht (g : ε) : testTag D l = some g ↔ testTag D l' = some g := by
    have hh := h.2 (.test g)
    rw [nearAt_test_iff, nearAt_test_iff] at hh
    simpa [hn, hn'] using hh
  cases he : testTag D l with
  | none =>
    cases he' : testTag D l' with
    | none => rfl
    | some g => have hh := (ht g).mpr he'; simp [he] at hh
  | some g => exact ((ht g).mp he).symm

end ProbMetricDimProof.Hardness.Unified
