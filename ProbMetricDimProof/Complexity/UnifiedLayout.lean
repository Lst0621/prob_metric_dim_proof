import ProbMetricDimProof.Complexity.UnifiedGadget

/-! Finite layouts for enumerating the shared gadget and counting its vertices. -/

namespace ProbMetricDimProof.Hardness.Unified

variable {α ε : Type*} {m : Nat}

def centreLayout : ((α × Bool) ⊕ (α ⊕ (ε ⊕ Fin (m + 2)))) ≃ Centre α ε m where
  toFun
    | .inl (x, b) => .anchor x b
    | .inr (.inl x) => .shield x
    | .inr (.inr (.inl g)) => .test g
    | .inr (.inr (.inr j)) => .spare j
  invFun
    | .anchor x b => .inl (x, b)
    | .shield x => .inr (.inl x)
    | .test g => .inr (.inr (.inl g))
    | .spare j => .inr (.inr (.inr j))
  left_inv := by rintro (⟨x, b⟩ | (x | (g | j))) <;> rfl
  right_inv := by intro c; cases c <;> rfl

def coreLayout : Option (Centre α ε m ⊕ (α ⊕ (ε × Bool))) ≃ Core α ε m where
  toFun
    | none => .hub
    | some (.inl c) => .centre c
    | some (.inr (.inl x)) => .choice x
    | some (.inr (.inr (g, b))) => .probe g b
  invFun
    | .hub => none
    | .centre c => some (.inl c)
    | .choice x => some (.inr (.inl x))
    | .probe g b => some (.inr (.inr (g, b)))
  left_inv := by rintro (_ | (c | (x | ⟨g, b⟩))) <;> rfl
  right_inv := by intro c; cases c <;> rfl

variable [Fintype α] [Fintype ε]

theorem card_centre : Fintype.card (Centre α ε m) =
    3 * Fintype.card α + Fintype.card ε + m + 2 := by
  rw [← Fintype.card_congr (centreLayout (α := α) (ε := ε) (m := m))]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

theorem card_vertex : Fintype.card (Vertex α ε m) =
    3 * Fintype.card (Centre α ε m) + Fintype.card α + 2 * Fintype.card ε + 1 := by
  rw [Fintype.card_sum, ← Fintype.card_congr (coreLayout (α := α) (ε := ε) (m := m))]
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  omega

end ProbMetricDimProof.Hardness.Unified
