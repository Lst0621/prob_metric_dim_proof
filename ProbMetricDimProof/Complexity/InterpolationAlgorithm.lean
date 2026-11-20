import ProbMetricDimProof.Complexity.RationalArithmetic
import ProbMetricDimProof.Complexity.VertexCover
import Mathlib.LinearAlgebra.Lagrange

/-!
# A polynomial-time interpolation decoder

Recover the degree-`e` coefficient from `e + 1` evaluations at `2, 4, ..., 2^(e+1)`.
The implementation uses binary rational arithmetic, and its correctness applies
even if the actual polynomial degree is smaller than `e`.
-/

namespace ProbMetricDimProof.Hardness

open Turing.MultiTapeTM Polynomial
open scoped BigOperators

def interpolationNode (r : Nat) : Rat := ((2 ^ (r + 1) : Nat) : Rat)

theorem interpolationNode_injective : Function.Injective interpolationNode := by
  intro i j hij
  unfold interpolationNode at hij
  have hp : (2 : Nat) ^ (i + 1) = 2 ^ (j + 1) := by
    exact_mod_cast hij
  have := Nat.pow_right_injective (by decide : 1 < (2 : Nat)) hp
  omega

/-- Lagrange's formula for the top coefficient, evaluated using concrete lists. -/
def recoverTopCoefficient (e : Nat) (values : List Rat) : Rat :=
  rationalSum ((List.range (e + 1)).map fun r => values.getD r 0 /
    rationalProduct (((List.range (e + 1)).filter fun s => s != r).map fun s =>
      interpolationNode r - interpolationNode s))

theorem recoverTopCoefficient_eq (e : Nat) (P : Rat[X]) (hP : P.natDegree ≤ e) :
    recoverTopCoefficient e
        ((List.range (e + 1)).map fun r => P.eval (interpolationNode r)) = P.coeff e := by
  have hdeg : P.degree < (Finset.range (e + 1)).card := by
    apply lt_of_le_of_lt degree_le_natDegree
    simp only [Finset.card_range]
    exact_mod_cast Nat.lt_succ_of_le hP
  have hlag := Lagrange.coeff_eq_sum
    (s := Finset.range (e + 1)) (v := interpolationNode)
    interpolationNode_injective.injOn hdeg
  simp only [Finset.card_range, Nat.add_sub_cancel] at hlag
  rw [recoverTopCoefficient, rationalSum_eq_sum]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rw [hlag]
  apply Finset.sum_congr rfl
  intro r hr
  rw [List.getD_map_range _ _ (Finset.mem_range.mp hr), rationalProduct_eq_prod]
  congr 1
  rw [← List.prod_toFinset _ (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range]
  congr 1
  ext s
  simp [Finset.mem_erase, and_comm]

@[fun_prop]
theorem polyTime_interpolationNode :
    ComputableInPolyTime interpolationNode encUnary encRat := by
  unfold interpolationNode
  fun_prop

@[fun_prop]
theorem polyTime_recoverTopCoefficient :
    ComputableInPolyTime (fun p : Nat × List Rat => recoverTopCoefficient p.1 p.2)
      (encPair encUnary (encList encRat)) encRat := by
  unfold recoverTopCoefficient
  fun_prop

variable {α ε : Type*} [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε]

/-- The total number of solutions of the cover constraint. -/
def coverConstraintCount (D : EdgeList α ε) : Nat :=
  ((Finset.univ : Finset (Finset (α ⊕ ε))).filter (coverConstraint D)).card

/-- The decoder recovers the vertex-cover count from the repeated-edge constraint counts. -/
theorem recoverTopCoefficient_coverConstraint (D : EdgeList α ε) :
    recoverTopCoefficient (Fintype.card ε)
        (List.ofFn fun r : Fin (Fintype.card ε + 1) =>
          (coverConstraintCount (D.copies (r.val + 1)) : Rat)) =
      (D.vertexCoverCount : Rat) := by
  let P : Rat[X] := (coverPolynomial D).map (Int.castRingHom Rat)
  have hP : P.natDegree ≤ Fintype.card ε :=
    Polynomial.natDegree_map_le.trans (natDegree_coverPolynomial D)
  have heval (r : Nat) :
      P.eval (interpolationNode r) =
        (coverConstraintCount (D.copies (r + 1)) : Rat) := by
    have h := congrArg (fun z : Int => (z : Rat)) (eval_coverPolynomial D (r + 1))
    have hmap := Polynomial.eval₂_at_apply (p := coverPolynomial D)
      (Int.castRingHom Rat) ((2 : Int) ^ (r + 1))
    have he : P.eval (interpolationNode r) =
        (((coverPolynomial D).eval ((2 : Int) ^ (r + 1)) : Int) : Rat) := by
      simpa [P, Polynomial.eval_map, interpolationNode] using hmap
    exact he.trans (by simpa [coverConstraintCount] using h)
  have hvalues : (List.ofFn fun r : Fin (Fintype.card ε + 1) =>
        (coverConstraintCount (D.copies (r.val + 1)) : Rat)) =
      (List.range (Fintype.card ε + 1)).map (fun r => P.eval (interpolationNode r)) := by
    rw [map_range_eq_ofFn]
    congr 1
    funext r
    exact (heval r.val).symm
  rw [hvalues, recoverTopCoefficient_eq _ P hP]
  simp [P, Polynomial.coeff_map, coeff_coverPolynomial_top]

/-- Any decoder recovering the constraint count in each row suffices for interpolation. -/
theorem recoverTopCoefficient_eq_of_coverRows (D : EdgeList α ε) {e : Nat}
    (he : Fintype.card ε = e) {rowValue : Nat → Rat}
    (h : ∀ r : Fin (e + 1),
      rowValue r.val = (coverConstraintCount (D.copies (r.val + 1)) : Rat)) :
    recoverTopCoefficient e ((List.range (e + 1)).map rowValue) = (D.vertexCoverCount : Rat) := by
  subst e
  rw [map_range_eq_ofFn, funext h, recoverTopCoefficient_coverConstraint]

end ProbMetricDimProof.Hardness
