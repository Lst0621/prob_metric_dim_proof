import ProbMetricDimProof.Hypercube.Affine
import Mathlib.Data.Fintype.Powerset

/-! The distinct half-cube coordinate slices and XOR hyperplanes. -/
namespace ProbMetricDimProof.Hypercube
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

def parity (A : Finset I) (x : Vertex I) : Bool :=
  decide ((∑ i ∈ A, if x i then 1 else 0) % 2 = 1)

def plane (A : Finset I) (b : Bool) : Finset (Vertex I) :=
  Finset.univ.filter fun x => parity A x = b

@[simp] theorem mem_plane (A : Finset I) (b : Bool) (x : Vertex I) :
    x ∈ plane A b ↔ parity A x = b := by simp [plane]
@[simp] theorem parity_false (A : Finset I) : parity A (fun _ => false) = false := by
  simp [parity]
@[simp] theorem parity_singleton (i : I) (x : Vertex I) : parity {i} x = x i := by
  simp only [parity, Finset.sum_singleton]
  cases h : x i <;> simp [h]
@[simp] theorem parity_pair {i j : I} (hij : i ≠ j) (x : Vertex I) :
    parity {i,j} x = Bool.xor (x i) (x j) := by
  simp only [parity, Finset.sum_insert (show i ∉ ({j} : Finset I) from by simpa),
    Finset.sum_singleton]
  cases hi : x i <;> cases hj : x j <;> simp [hi, hj]
@[simp] theorem parity_one (A : Finset I) (j : I) :
    parity A (Function.update (fun _ => false) j true) = decide (j ∈ A) := by
  simp only [parity, Function.update_apply]
  have hsum : (∑ i ∈ A, if (if i = j then true else false) then 1 else 0) =
      if j ∈ A then 1 else 0 := by
    simp
  rw [hsum]
  by_cases h : j ∈ A <;> simp [h]

/-- A plane uniquely determines both its support and parity value. -/
theorem plane_injective : Function.Injective (fun p : Finset I × Bool => plane p.1 p.2) := by
  rintro ⟨A,b⟩ ⟨B,c⟩ h
  have h0 : (false = b) ↔ (false = c) := by
    have := Finset.ext_iff.mp h (fun _ => false)
    simpa using this
  have hbc : b = c := by cases b <;> cases c <;> simp_all
  subst c
  have hAB : A = B := by
    ext j
    have hj := Finset.ext_iff.mp h (Function.update (fun _ => false) j true)
    simp only [mem_plane, parity_one] at hj
    by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B <;> cases b <;> simp_all
  subst B
  rfl

def smallSupports (I : Type*) [Fintype I] [DecidableEq I] : Finset (Finset I) :=
  Finset.univ.powersetCard 1 ∪ Finset.univ.powersetCard 2

@[simp] theorem mem_smallSupports (A : Finset I) :
    A ∈ smallSupports I ↔ A.card = 1 ∨ A.card = 2 := by
  simp [smallSupports]

def planes (I : Type*) [Fintype I] [DecidableEq I] : Finset (Finset (Vertex I)) :=
  ((smallSupports I).product Finset.univ).image fun p => plane p.1 p.2

@[simp] theorem mem_planes (S : Finset (Vertex I)) :
    S ∈ planes I ↔ ∃ A, (A.card = 1 ∨ A.card = 2) ∧ ∃ b, S = plane A b := by
  simp only [planes, Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product, mem_smallSupports,
    Finset.mem_univ, and_true]
  constructor
  · rintro ⟨⟨A,b⟩, hA, h⟩
    exact ⟨A, hA, b, h.symm⟩
  · rintro ⟨A,hA,b,rfl⟩
    exact ⟨(A,b), hA, rfl⟩

theorem card_planes : (planes I).card = Fintype.card I * (Fintype.card I + 1) := by
  rw [planes, Finset.card_image_of_injective _ plane_injective, Finset.product_eq_sprod,
    Finset.card_product, Finset.card_univ, Fintype.card_bool]
  have hd : Disjoint ((Finset.univ : Finset I).powersetCard 1)
      (Finset.univ.powersetCard 2) := by
    apply Finset.disjoint_left.mpr
    intro A h1 h2
    have := (Finset.mem_powersetCard.mp h1).2
    have := (Finset.mem_powersetCard.mp h2).2
    omega
  rw [smallSupports, Finset.card_union_of_disjoint hd, Finset.card_powersetCard,
    Finset.card_powersetCard, Finset.card_univ, Nat.choose_one_right]
  have hc := Nat.choose_succ_right_eq (Fintype.card I) 1
  simp only [Nat.choose_one_right] at hc
  by_cases h : Fintype.card I = 0
  · simp [h]
  · have ht : Fintype.card I - 1 + 1 = Fintype.card I := by omega
    nlinarith

theorem parity_flip_small {A : Finset I} (hA : A.card = 1 ∨ A.card = 2)
    {i : I} (hi : i ∈ A) (x : Vertex I) : parity A (flip x i) = !parity A x := by
  rcases hA with hA | hA
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hA
    have : i = j := Finset.mem_singleton.mp hi
    subst j
    simp
  · obtain ⟨j,k,hjk,rfl⟩ := Finset.card_eq_two.mp hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [parity_pair hjk, parity_pair hjk]
    rcases hi with rfl | rfl
    · simp [Ne.symm hjk]
    · simp [hjk]

/-- Every one- or two-coordinate parity hyperplane occupies half the cube. -/
theorem twice_card_plane {A : Finset I} (hA : A.card = 1 ∨ A.card = 2) (b : Bool) :
    2 * (plane A b).card = 2 ^ Fintype.card I := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by rcases hA with h | h <;> omega : 0 < A.card)
  have himage : (plane A b).image (fun x => flip x i) = plane A (!b) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      rw [mem_plane, parity_flip_small hA hi, (mem_plane _ _ _).mp hy]
    · intro hx
      refine Finset.mem_image.mpr ⟨flip x i, ?_, flip_flip x i⟩
      rw [mem_plane, parity_flip_small hA hi, (mem_plane _ _ _).mp hx]
      simp
  have heq : (plane A b).card = (plane A (!b)).card := by
    rw [← himage, Finset.card_image_of_injective]
    intro x y h
    have := congrArg (fun z => flip z i) h
    simpa using this
  have hdisj : Disjoint (plane A b) (plane A (!b)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx := (mem_plane _ _ _).mp hx
    have hy := (mem_plane _ _ _).mp hy
    cases b <;> simp_all
  have hunion : plane A b ∪ plane A (!b) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, mem_plane, Finset.mem_univ, iff_true]
    cases hx : parity A x <;> cases b <;> simp
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, ← heq, Finset.card_univ, card_vertex] at hc
  omega

end ProbMetricDimProof.Hypercube
