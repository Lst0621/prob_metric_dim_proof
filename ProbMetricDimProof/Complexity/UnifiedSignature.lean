import ProbMetricDimProof.Complexity.UnifiedCore

/-! A centre signature identifies the core object up to the flag of a test. -/

namespace ProbMetricDimProof.Hardness.Unified

attribute [local instance] Classical.propDecidable

variable {α ε : Type*} {m : Nat} (D : Source α ε)

/-- Replace a test flag by `false` in each of the three ambiguous forms. -/
def eraseProbeFlag : CoreObject D m → CoreObject D m
  | .inl (.probe g _) => .inl (.probe g false)
  | .inr (.probeCentre g _) => .inr (.probeCentre g false)
  | .inr (.probeShield g _ x hx) => .inr (.probeShield g false x hx)
  | l => l

private theorem hub_cases (l : CoreObject D m) (hl : hasHub D l) :
    l = .inl .hub ∨ ∃ c, l = .inr (.hub c) := by
  rcases l with (v | e)
  · cases v <;> simp_all [hasHub]
  · cases e <;> simp_all [hasHub]

private theorem sameSignature_hub (l l' : CoreObject D m) (h : SameSignature D l l')
    (hh : hasHub D l) : l = l' := by
  rcases hub_cases D l hh with rfl | ⟨c, rfl⟩ <;>
    rcases hub_cases D l' ((sameSignature_hasHub D h).mp hh) with rfl | ⟨d, rfl⟩
  · rfl
  · have hz := h.1 d
    simp [zeroAt, ends, coreEnds] at hz
  · have hz := h.1 c
    simp [zeroAt, ends, coreEnds] at hz
  · have hz := h.1 c
    simp [zeroAt, ends, coreEnds] at hz
    subst d
    rfl

private inductive TestObject (D : Source α ε) (g : ε) where
  | centre
  | probe (b : Bool)
  | centreEdge (b : Bool)
  | shieldEdge (b : Bool) (x : α) (hx : D.incident g x)
  | choiceEdge (x : α) (hx : D.incident g x)

private def ofTest {g : ε} : TestObject D g → CoreObject D m
  | .centre => .inl (.centre (.test g))
  | .probe b => .inl (.probe g b)
  | .centreEdge b => .inr (.probeCentre g b)
  | .shieldEdge b x hx => .inr (.probeShield g b x hx)
  | .choiceEdge x hx => .inr (.probeChoice g x hx)

private theorem test_cases (l : CoreObject D m) (g : ε) (hl : testTag D l = some g) :
    ∃ t : TestObject D g, l = ofTest D t := by
  rcases l with (v | e)
  · cases v with
    | centre c =>
      cases c <;> simp only [testTag, Option.some.injEq, reduceCtorEq] at hl
      subst_vars
      exact ⟨.centre, rfl⟩
    | probe g' b =>
      simp only [testTag, Option.some.injEq] at hl
      subst g'
      exact ⟨.probe b, rfl⟩
    | hub | choice => simp [testTag] at hl
  · cases e <;> simp only [testTag, Option.some.injEq, reduceCtorEq] at hl <;> subst_vars
    · exact ⟨.centreEdge _, rfl⟩
    · exact ⟨.shieldEdge _ _ ‹_›, rfl⟩
    · exact ⟨.choiceEdge _ ‹_›, rfl⟩

private theorem sameSignature_test {g : ε} (t t' : TestObject D g)
    (h : SameSignature D (ofTest (m := m) D t) (ofTest D t')) :
    eraseProbeFlag (m := m) D (ofTest D t) = eraseProbeFlag D (ofTest D t') := by
  cases t <;> cases t' <;> try rfl
  all_goals try (exfalso; simpa [ofTest, zeroAt, ends, coreEnds] using h.1 (.test g))
  case centre.centreEdge b =>
    have hn := h.2 (.shield (D.src g))
    simp [ofTest, nearAt, zeroAt, ends, coreEnds, graph, spoke, coreSpoke, D.src_incident] at hn
  case centreEdge.centre b =>
    have hn := h.2 (.shield (D.src g))
    simp [ofTest, nearAt, zeroAt, ends, coreEnds, graph, spoke, coreSpoke, D.src_incident] at hn
  case probe.shieldEdge b b' x hx =>
    have hz := h.1 (.shield x)
    simp [ofTest, zeroAt, ends, coreEnds] at hz
  case shieldEdge.probe b x hx b' =>
    have hz := h.1 (.shield x)
    simp [ofTest, zeroAt, ends, coreEnds] at hz
  case choiceEdge.shieldEdge x hx b y hy =>
    have hz := h.1 (.shield y)
    simp [ofTest, zeroAt, ends, coreEnds] at hz
  case shieldEdge.choiceEdge b x hx y hy =>
    have hz := h.1 (.shield x)
    simp [ofTest, zeroAt, ends, coreEnds] at hz
  case probe.choiceEdge b x hx =>
    have hn := h.2 (.anchor x false)
    simp [ofTest, nearAt, zeroAt, ends, coreEnds, graph, spoke, coreSpoke] at hn
  case choiceEdge.probe x hx b =>
    have hn := h.2 (.anchor x false)
    simp [ofTest, nearAt, zeroAt, ends, coreEnds, graph, spoke, coreSpoke] at hn
  case shieldEdge.shieldEdge b x hx b' y hy =>
    have hz := h.1 (.shield x)
    simp [ofTest, zeroAt, ends, coreEnds] at hz
    subst y
    rfl
  case choiceEdge.choiceEdge x hx y hy =>
    have hn := h.2 (.anchor x false)
    simp [ofTest, nearAt, zeroAt, ends, coreEnds, graph, spoke, coreSpoke] at hn
    subst y
    rfl

private inductive PlainObject (α ε : Type*) (m : Nat) where
  | centre (c : Centre α ε m)
  | choice (x : α)
  | shieldAnchor (x : α) (b : Bool)
  | choiceAnchor (x : α) (b : Bool)

private def ofPlain : PlainObject α ε m → CoreObject D m
  | .centre c => .inl (.centre c)
  | .choice x => .inl (.choice x)
  | .shieldAnchor x b => .inr (.shieldAnchor x b)
  | .choiceAnchor x b => .inr (.choiceAnchor x b)

private theorem plain_cases (l : CoreObject D m) (hH : ¬ hasHub D l) (hT : testTag D l = none) :
    ∃ p, l = ofPlain D p := by
  rcases l with (v | e)
  · cases v with
    | centre c => exact ⟨.centre c, rfl⟩
    | choice x => exact ⟨.choice x, rfl⟩
    | hub => exact (hH trivial).elim
    | probe => simp [testTag] at hT
  · cases e <;> simp only [hasHub, testTag, not_true_eq_false, reduceCtorEq] at hH hT
    · exact ⟨.shieldAnchor _ _, rfl⟩
    · exact ⟨.choiceAnchor _ _, rfl⟩

private theorem sameSignature_plain (p p' : PlainObject α ε m)
    (h : SameSignature D (ofPlain D p) (ofPlain D p')) : ofPlain D p = ofPlain D p' := by
  cases p <;> cases p'
  case centre.centre c d =>
    have hz := h.1 c
    simp [ofPlain, zeroAt, ends] at hz
    subst d
    rfl
  case centre.choice c x =>
    have hz := h.1 c
    simp [ofPlain, zeroAt, ends] at hz
  case choice.centre x c =>
    have hz := h.1 c
    simp [ofPlain, zeroAt, ends] at hz
  case choice.choice x y =>
    have hn := h.2 (.anchor x false)
    simp [ofPlain, nearAt, zeroAt, ends, graph, spoke, coreSpoke] at hn
    subst y
    rfl
  case centre.shieldAnchor c x b =>
    have hz := h.1 (.shield x)
    simp [ofPlain, zeroAt, ends, coreEnds] at hz
    subst c
    have hz := h.1 (.anchor x b)
    simp [ofPlain, zeroAt, ends, coreEnds] at hz
  case shieldAnchor.centre x b c =>
    have hz := h.1 (.shield x)
    simp [ofPlain, zeroAt, ends, coreEnds] at hz
    subst c
    have hz := h.1 (.anchor x b)
    simp [ofPlain, zeroAt, ends, coreEnds] at hz
  case centre.choiceAnchor c x b =>
    have hz := h.1 (.anchor x b)
    simp [ofPlain, zeroAt, ends, coreEnds] at hz
    subst c
    have hn := h.2 (.anchor x (!b))
    cases b <;> simp [ofPlain, nearAt, zeroAt, ends, coreEnds, graph, spoke, coreSpoke] at hn
  case choiceAnchor.centre x b c =>
    have hz := h.1 (.anchor x b)
    simp [ofPlain, zeroAt, ends, coreEnds] at hz
    subst c
    have hn := h.2 (.anchor x (!b))
    cases b <;> simp [ofPlain, nearAt, zeroAt, ends, coreEnds, graph, spoke, coreSpoke] at hn
  case choice.shieldAnchor x y b =>
    have hz := h.1 (.shield y)
    simp [ofPlain, zeroAt, ends, coreEnds] at hz
  case shieldAnchor.choice x b y =>
    have hz := h.1 (.shield x)
    simp [ofPlain, zeroAt, ends, coreEnds] at hz
  case choice.choiceAnchor x y b =>
    have hz := h.1 (.anchor y b)
    simp [ofPlain, zeroAt, ends, coreEnds] at hz
  case choiceAnchor.choice x b y =>
    have hz := h.1 (.anchor x b)
    simp [ofPlain, zeroAt, ends, coreEnds] at hz
  case shieldAnchor.shieldAnchor x b y b' =>
    have hz := h.1 (.anchor x b)
    simp [ofPlain, zeroAt, ends, coreEnds] at hz
    obtain ⟨rfl, rfl⟩ := hz
    rfl
  case shieldAnchor.choiceAnchor x b y b' =>
    have hz := h.1 (.shield x)
    simp [ofPlain, zeroAt, ends, coreEnds] at hz
  case choiceAnchor.shieldAnchor x b y b' =>
    have hz := h.1 (.shield y)
    simp [ofPlain, zeroAt, ends, coreEnds] at hz
  case choiceAnchor.choiceAnchor x b y b' =>
    have hz := h.1 (.anchor x b)
    simp [ofPlain, zeroAt, ends, coreEnds] at hz
    obtain ⟨rfl, rfl⟩ := hz
    rfl

theorem eraseProbeFlag_eq_of_signature (l l' : CoreObject D m) (h : SameSignature D l l') :
    eraseProbeFlag D l = eraseProbeFlag D l' := by
  by_cases hh : hasHub D l
  · rw [sameSignature_hub D l l' h hh]
  have htag := sameSignature_testTag D h hh
  cases ht : testTag D l with
  | none =>
    obtain ⟨p, rfl⟩ := plain_cases D l hh ht
    obtain ⟨p', rfl⟩ := plain_cases D l' ((sameSignature_hasHub D h).not.mp hh) (htag.symm.trans ht)
    rw [sameSignature_plain D p p' h]
  | some g =>
    obtain ⟨t, rfl⟩ := test_cases D l g ht
    obtain ⟨t', rfl⟩ := test_cases D l' g (htag.symm.trans ht)
    exact sameSignature_test D t t' h

end ProbMetricDimProof.Hardness.Unified
