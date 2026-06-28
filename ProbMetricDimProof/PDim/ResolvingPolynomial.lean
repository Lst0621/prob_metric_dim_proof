import ProbMetricDimProof.PDim.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Resolving polynomials

For a finite vertex type `V` and a resolving family `A`, the resolving
polynomial is the ordinary generating function for resolving subsets:

`R_A(X) = sum_{A S} X ^ |S|`.
-/

namespace ProbMetricDimProof

open Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of resolving `k`-subsets for an abstract resolving family. -/
noncomputable def resolvingCount (V : Type*) [Fintype V] [DecidableEq V]
    (A : Finset V -> Prop) [DecidablePred A] (k : Nat) : Nat :=
  (((Finset.univ : Finset V).powersetCard k).filter A).card

/-- The resolving polynomial of an abstract resolving family. -/
noncomputable def resolvingPolynomial (V : Type*) [Fintype V] [DecidableEq V]
    (A : Finset V -> Prop) [DecidablePred A] : Polynomial Int :=
  Finset.sum (((Finset.univ : Finset V).powerset).filter A) fun S =>
    (X : Polynomial Int) ^ S.card

/-- Coefficients of the resolving polynomial count resolving subsets. -/
theorem coeff_resolvingPolynomial
    (A : Finset V -> Prop) [DecidablePred A] (k : Nat) :
    (resolvingPolynomial V A).coeff k = (resolvingCount V A k : Int) := by
  classical
  unfold resolvingPolynomial resolvingCount
  rw [Polynomial.finsetSum_coeff]
  calc
    (Finset.sum (((Finset.univ : Finset V).powerset).filter A) fun S =>
        ((X : Polynomial Int) ^ S.card).coeff k)
        =
        (Finset.sum ((((Finset.univ : Finset V).powerset).filter A).filter fun S =>
          S.card = k) fun _S => (1 : Int)) := by
          simp [Polynomial.coeff_X_pow, eq_comm]
    _ =
        (Finset.sum (((Finset.univ : Finset V).powerset).filter fun S =>
          A S ∧ S.card = k) fun _S => (1 : Int)) := by
          congr 1
          ext S
          simp
    _ = ((((Finset.univ : Finset V).powerset).filter fun S =>
          A S ∧ S.card = k).card : Int) := by
          simp
    _ = (((((Finset.univ : Finset V).powersetCard k).filter A).card : Nat) : Int) := by
          congr 1
          congr 1
          ext S
          simp [Finset.mem_powersetCard, and_comm]

theorem resolvingCount_congr
    {A B : Finset V -> Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ S, A S ↔ B S) (k : Nat) :
    resolvingCount V A k = resolvingCount V B k := by
  unfold resolvingCount
  congr 1
  ext S
  simp [h S]

theorem resolvingPolynomial_congr
    {A B : Finset V -> Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ S, A S ↔ B S) :
    resolvingPolynomial V A = resolvingPolynomial V B := by
  unfold resolvingPolynomial
  congr 1
  ext S
  simp [h S]

/-- Resolving polynomials are invariant under relabeling the finite vertex
type. -/
theorem resolvingPolynomial_equiv
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W)
    (A : Finset V -> Prop) [DecidablePred A]
    (B : Finset W -> Prop) [DecidablePred B]
    (h : ∀ S : Finset V, A S ↔ B (S.map e.toEmbedding)) :
    resolvingPolynomial V A = resolvingPolynomial W B := by
  classical
  unfold resolvingPolynomial
  refine Finset.sum_bij'
    (fun S _hS => S.map e.toEmbedding)
    (fun T _hT => T.map e.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter]
    rcases Finset.mem_filter.mp hS with ⟨_hpow, hA⟩
    constructor
    · simp
    · exact (h S).mp hA
  · intro T hT
    rw [Finset.mem_filter]
    rcases Finset.mem_filter.mp hT with ⟨_hpow, hB⟩
    constructor
    · simp
    · have hpre : B ((T.map e.symm.toEmbedding).map e.toEmbedding) := by
        have hmap : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by
          ext x
          simp
        simpa [hmap] using hB
      exact (h (T.map e.symm.toEmbedding)).mpr hpre
  · intro S _hS
    ext x
    simp
  · intro T _hT
    ext x
    simp
  · intro S _hS
    simp

end ProbMetricDimProof
