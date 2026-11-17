import ProbMetricDimProof.Complexity.ProfileAlgorithm

/-!
# Binary rational sums and products

Use a common denominator and CSLib's binary integer list arithmetic. This
supplies explicit polynomial-time implementations for the finite sums and
products in the hardness decoder, including their intermediate bit costs.
-/

namespace ProbMetricDimProof

open Turing.MultiTapeTM

def rationalDenominator (l : List Rat) : Int :=
  (l.map fun q => (q.den : Int)).prod

def rationalSum (l : List Rat) : Rat :=
  Rat.divInt ((l.map fun q => q.num * (rationalDenominator l / (q.den : Int))).sum)
    (rationalDenominator l)

def rationalProduct (l : List Rat) : Rat :=
  Rat.divInt (l.map Rat.num).prod (rationalDenominator l)

theorem rationalDenominator_ne_zero (l : List Rat) : rationalDenominator l ≠ 0 := by
  apply List.prod_ne_zero
  intro hz
  obtain ⟨q, _, hq⟩ := List.mem_map.mp hz
  exact (Int.natCast_ne_zero.mpr q.den_nz) hq

theorem rationalSum_eq_sum (l : List Rat) : rationalSum l = l.sum := by
  let D := rationalDenominator l
  have hD : (D : Rat) ≠ 0 := by exact_mod_cast rationalDenominator_ne_zero l
  have hterm (q : Rat) (hq : q ∈ l) :
      ((q.num * (D / (q.den : Int)) : Int) : Rat) / (D : Rat) = q := by
    have hdvd : (q.den : Int) ∣ D :=
      List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hmul : ((D / (q.den : Int) : Int) : Rat) * (q.den : Rat) = (D : Rat) := by
      exact_mod_cast Int.ediv_mul_cancel hdvd
    have hden : (q.den : Rat) ≠ 0 := by exact_mod_cast q.den_nz
    have hnum : (q.num : Rat) = q * (q.den : Rat) :=
      (div_eq_iff hden).mp (Rat.num_div_den q)
    rw [div_eq_iff hD, Int.cast_mul, hnum]
    rw [mul_assoc, mul_comm (q.den : Rat), hmul]
  calc
    rationalSum l = (l.map fun q =>
        ((q.num * (D / (q.den : Int)) : Int) : Rat) / (D : Rat)).sum := by
      simp only [rationalSum, Rat.divInt_eq_div, Int.cast_list_sum, List.map_map]
      simp [div_eq_mul_inv, List.sum_map_mul_right, Function.comp_def, D]
    _ = l.sum := by
      congr 1
      exact (List.map_congr_left hterm).trans (List.map_id' l)

theorem rationalProduct_eq_prod (l : List Rat) : rationalProduct l = l.prod := by
  induction l with
  | nil => norm_num [rationalProduct, rationalDenominator, Rat.divInt_eq_div]
  | cons q l ih =>
    simp only [rationalProduct, rationalDenominator, List.map_cons, List.prod_cons,
      Rat.divInt_eq_div, Int.cast_mul, Int.cast_natCast] at *
    rw [mul_div_mul_comm, Rat.num_div_den, ih]

@[fun_prop]
theorem polyTime_rationalDenominator :
    ComputableInPolyTime rationalDenominator (encList encRat) encIntBin := by
  unfold rationalDenominator
  fun_prop

@[fun_prop]
theorem polyTime_rationalSum :
    ComputableInPolyTime rationalSum (encList encRat) encRat := by
  unfold rationalSum
  fun_prop

@[fun_prop]
theorem polyTime_rationalProduct :
    ComputableInPolyTime rationalProduct (encList encRat) encRat := by
  unfold rationalProduct
  fun_prop

end ProbMetricDimProof
