import ProbMetricDimProof.Complexity.GadgetPDim

/-!
# Constructive landmark codes

Every coded object gets the pair `{0, index + 1}`. With `2v + er` coded objects,
`landmarkBase v e r = 2v + er + 2` landmark pairs suffice, so query graphs need no search
through two-element subsets or classical choice of codes.
-/

namespace ProbMetricDimProof.Hardness

/-- Enough landmark pairs for a code `{0, index + 1}` on every choice and repeated-edge vertex. -/
def landmarkBase (v e r : Nat) : Nat := 2 * v + e * r + 2

namespace LandmarkCode

def ofIndex {α ε : Type*} {m : Nat} (hm : 0 < m)
    (idx : (α × Bool) ⊕ ε → Nat) (hinj : Function.Injective idx)
    (hlt : ∀ k, idx k + 1 < m) : LandmarkCode α ε m where
  code k := {⟨0, hm⟩, ⟨idx k + 1, hlt k⟩}
  injective := by
    intro a b hab
    dsimp only at hab
    apply hinj
    have hmem : (⟨idx a + 1, hlt a⟩ : Fin m) ∈
        ({⟨0, hm⟩, ⟨idx b + 1, hlt b⟩} : Finset (Fin m)) := by
      rw [← hab]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq] at hmem
    omega
  two_le_card := by
    intro k
    rw [Finset.card_pair (by simp : (⟨0, hm⟩ : Fin m) ≠ ⟨idx k + 1, hlt k⟩)]

@[simp]
theorem mem_ofIndex {α ε : Type*} {m : Nat} (hm : 0 < m)
    (idx : (α × Bool) ⊕ ε → Nat) (hinj : Function.Injective idx)
    (hlt : ∀ k, idx k + 1 < m) (k : (α × Bool) ⊕ ε) (i : Fin m) :
    i ∈ (ofIndex hm idx hinj hlt).code k ↔ i.val = 0 ∨ i.val = idx k + 1 := by
  simp [ofIndex, Fin.ext_iff]

end LandmarkCode

/-- Consecutive indices for the choice vertices and the repeated edges. -/
def queryCodeIndex (v e r : Nat) :
    (Fin v × Bool) ⊕ (Fin e × Fin r) → Nat
  | .inl (a, b) => 2 * a.val + b.toNat
  | .inr (g, t) => 2 * v + g.val * r + t.val

theorem queryCodeIndex_lt {v e r : Nat}
    (k : (Fin v × Bool) ⊕ (Fin e × Fin r)) :
    queryCodeIndex v e r k < 2 * v + e * r := by
  rcases k with ⟨a, b⟩ | ⟨g, t⟩
  · cases b <;> simp only [queryCodeIndex, Bool.toNat_false, Bool.toNat_true] <;> omega
  · have hg := Nat.mul_le_mul_right r (Nat.succ_le_of_lt g.isLt)
    simp only [queryCodeIndex]
    nlinarith [t.isLt]

theorem queryCodeIndex_injective (v e r : Nat) :
    Function.Injective (queryCodeIndex v e r) := by
  intro a b hab
  rcases a with ⟨a, x⟩ | ⟨g, t⟩ <;> rcases b with ⟨b, y⟩ | ⟨h, u⟩
  · cases x <;> cases y <;>
      simp only [queryCodeIndex, Bool.toNat_false, Bool.toNat_true] at hab
    all_goals first
      | omega
      | exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
  · cases x <;> simp only [queryCodeIndex, Bool.toNat_false, Bool.toNat_true] at hab <;> omega
  · cases y <;> simp only [queryCodeIndex, Bool.toNat_false, Bool.toNat_true] at hab <;> omega
  · have heq : g.val * r + t.val = h.val * r + u.val := by
      dsimp only [queryCodeIndex] at hab
      omega
    have ht : t.val < r := t.isLt
    have hu : u.val < r := u.isLt
    have hg : g.val = h.val := by
      have hh := congrArg (fun n => n / r) heq
      simpa [Nat.mul_comm, Nat.mul_add_div (show 0 < r by omega),
        Nat.div_eq_of_lt ht, Nat.div_eq_of_lt hu] using hh
    have htu : t.val = u.val := by rw [hg] at heq; omega
    exact congrArg Sum.inr (Prod.ext (Fin.ext hg) (Fin.ext htu))

/-- A canonical valid code for every query at the explicit polynomial base. -/
def canonicalQueryCode (v e r j : Nat) :
    LandmarkCode (Fin v) (Fin e × Fin r) (landmarkBase v e r + j) :=
  LandmarkCode.ofIndex (by unfold landmarkBase; omega) (queryCodeIndex v e r)
    (queryCodeIndex_injective v e r) (by
      intro k
      have hk := queryCodeIndex_lt k
      unfold landmarkBase
      omega)

end ProbMetricDimProof.Hardness
