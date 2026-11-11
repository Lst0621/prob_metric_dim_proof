import ProbMetricDimProof.Graph.DisjointUnion

/-! # Scaled disjoint-union bounds for sampling without replacement -/

namespace ProbMetricDimProof

open scoped BigOperators
open Polynomial
attribute [local instance] Classical.propDecidable

theorem disjointUnion_withoutValue_congr {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Finset V → Prop} [DecidablePred A] [DecidablePred B] (h : ∀ S, A S ↔ B S) :
    disjointUnion_withoutValue V A = disjointUnion_withoutValue V B :=
  le_antisymm (disjointUnion_withoutValue_antitone (fun S hS => (h S).mpr hS))
    (disjointUnion_withoutValue_antitone (fun S hS => (h S).mp hS))

theorem disjointUnion_withoutValue_left_scaling
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : Finset V → Prop) (hfull : A Finset.univ) :
    disjointUnion_withoutValue (V ⊕ W) (fun S => A S.toLeft) =
      ((Fintype.card V + Fintype.card W + 1 : Nat) : Rat) / (Fintype.card V + 1 : Nat) *
        disjointUnion_withoutValue V A := by
  have hfull' : (fun S : Finset (V ⊕ W) => A S.toLeft) Finset.univ := by simpa using hfull
  have heq : ((1 : Polynomial Int) + X)^Fintype.card W * nonResolvingPolynomial V A =
      nonResolvingPolynomial (V ⊕ W) (fun S => A S.toLeft) := by
    exact (mul_comm _ _).trans (disjointUnion_nonResolvingPolynomial_left (W := W) A).symm
  have hP : ∀ k, Fintype.card V + 1 ≤ k → (nonResolvingPolynomial V A).coeff k = 0 :=
    fun k hk => coeff_nonResolvingPolynomial_eq_zero_of_card_le A hfull (by omega)
  have hQ : ∀ k, Fintype.card V + 1 + Fintype.card W ≤ k →
      (((1 : Polynomial Int) + X)^Fintype.card W * nonResolvingPolynomial V A).coeff k = 0 := by
    intro k hk
    rw [heq]
    apply coeff_nonResolvingPolynomial_eq_zero_of_card_le _ hfull'
    simp only [Fintype.card_sum]
    omega
  rw [disjointUnion_withoutValue_eq_functional _ hfull', Fintype.card_sum,
    show Fintype.card V + Fintype.card W + 1 = Fintype.card V + 1 + Fintype.card W by omega,
    ← heq, couponPolynomialFunctional_mul_one_add_X_pow (by omega) _ hP hQ,
    ← disjointUnion_withoutValue_eq_functional A hfull]

theorem disjointUnion_withoutValue_right_scaling
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (B : Finset W → Prop) (hfull : B Finset.univ) :
    disjointUnion_withoutValue (V ⊕ W) (fun S => B S.toRight) =
      ((Fintype.card V + Fintype.card W + 1 : Nat) : Rat) / (Fintype.card W + 1 : Nat) *
        disjointUnion_withoutValue W B := by
  have hfull' : (fun S : Finset (V ⊕ W) => B S.toRight) Finset.univ := by simpa using hfull
  have heq : ((1 : Polynomial Int) + X)^Fintype.card V * nonResolvingPolynomial W B =
      nonResolvingPolynomial (V ⊕ W) (fun S => B S.toRight) :=
    (disjointUnion_nonResolvingPolynomial_right B).symm
  have hP : ∀ k, Fintype.card W + 1 ≤ k → (nonResolvingPolynomial W B).coeff k = 0 :=
    fun k hk => coeff_nonResolvingPolynomial_eq_zero_of_card_le B hfull (by omega)
  have hQ : ∀ k, Fintype.card W + 1 + Fintype.card V ≤ k →
      (((1 : Polynomial Int) + X)^Fintype.card V * nonResolvingPolynomial W B).coeff k = 0 := by
    intro k hk
    rw [heq]
    apply coeff_nonResolvingPolynomial_eq_zero_of_card_le _ hfull'
    simp only [Fintype.card_sum]
    omega
  rw [disjointUnion_withoutValue_eq_functional _ hfull', Fintype.card_sum,
    show Fintype.card V + Fintype.card W + 1 = Fintype.card W + 1 + Fintype.card V by omega,
    ← heq, couponPolynomialFunctional_mul_one_add_X_pow (by omega) _ hP hQ,
    ← disjointUnion_withoutValue_eq_functional B hfull]

theorem disjointUnion_withoutValue_bounds
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : Finset V → Prop) (B : Finset W → Prop) (hfullA : A Finset.univ) (hfullB : B Finset.univ) :
    let n := Fintype.card V + Fintype.card W
    let a := ((n + 1 : Nat) : Rat) / (Fintype.card V + 1 : Nat) * disjointUnion_withoutValue V A
    let b := ((n + 1 : Nat) : Rat) / (Fintype.card W + 1 : Nat) * disjointUnion_withoutValue W B
    max a b ≤ disjointUnion_withoutValue (V ⊕ W) (fun S => A S.toLeft ∧ B S.toRight) ∧
      disjointUnion_withoutValue (V ⊕ W) (fun S => A S.toLeft ∧ B S.toRight) ≤ a + b := by
  have hl := disjointUnion_withoutValue_left_scaling (W := W) A hfullA
  have hr := disjointUnion_withoutValue_right_scaling (V := V) B hfullB
  constructor
  · apply max_le
    · rw [← hl]
      exact disjointUnion_withoutValue_antitone (fun S hS => hS.1)
    · rw [← hr]
      exact disjointUnion_withoutValue_antitone (fun S hS => hS.2)
  · rw [← hl, ← hr]
    exact disjointUnion_withoutValue_conjunction_le _ _

namespace Graph

open SimpleGraph
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

noncomputable def UnionNotion.withoutValue (q : UnionNotion) (G : SimpleGraph V) : Rat :=
  disjointUnion_withoutValue V (q.system G).Resolving

/-- The without-replacement bounds stated at the end of Section 5, with
slowing factors `(n+1)/(n_i+1)`. -/
theorem UnionNotion.disjointUnion_without_bounds (G : SimpleGraph V) (H : SimpleGraph W)
    (q : UnionNotion) (htriv : q.NoTrivial G ∨ q.NoTrivial H) :
    let n := Fintype.card V + Fintype.card W
    let a := ((n + 1 : Nat) : Rat) / (Fintype.card V + 1 : Nat) * q.withoutValue G
    let b := ((n + 1 : Nat) : Rat) / (Fintype.card W + 1 : Nat) * q.withoutValue H
    max a b ≤ q.withoutValue (G ⊕g H) ∧ q.withoutValue (G ⊕g H) ≤ a + b := by
  unfold UnionNotion.withoutValue
  have hcongr : disjointUnion_withoutValue (V ⊕ W) (q.system (G ⊕g H)).Resolving =
      disjointUnion_withoutValue (V ⊕ W) (fun S => (q.system G).Resolving S.toLeft ∧
        (q.system H).Resolving S.toRight) :=
    disjointUnion_withoutValue_congr (V := V ⊕ W)
      (A := (q.system (G ⊕g H)).Resolving)
      (B := fun S => (q.system G).Resolving S.toLeft ∧ (q.system H).Resolving S.toRight)
      (fun S => q.disjointUnion_resolving_iff G H htriv S)
  have hb := disjointUnion_withoutValue_bounds (V := V) (W := W)
    (q.system G).Resolving (q.system H).Resolving (q.full_resolving G) (q.full_resolving H)
  dsimp only at hb ⊢
  exact ⟨hb.1.trans_eq hcongr.symm, hcongr.le.trans hb.2⟩

/-- The without-replacement scalar is the expectation on the uniform permutation space. -/
theorem UnionNotion.integral_withoutReplacementTime (G : SimpleGraph V) (q : UnionNotion)
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)] :
    (∫ π, (withoutReplacementTime (q.system G).Resolving (q.full_resolving G) π : Real)
      ∂(uniformFinitePMF (Equiv.Perm V)).toMeasure) = (q.withoutValue G : Real) :=
  ProbMetricDimProof.integral_withoutReplacementTime _ (q.system G).resolving_upwardClosed
    (q.full_resolving G)

end Graph
end ProbMetricDimProof
