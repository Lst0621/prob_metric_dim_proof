import ProbMetricDimProof.Graph.Resolving
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.NormNum

/-! The Boolean hypercube, with its graph metric identified with Hamming distance. -/
namespace ProbMetricDimProof.Hypercube
open scoped BigOperators
open SimpleGraph
variable {I : Type*} [DecidableEq I]

abbrev Vertex (I : Type*) := I → Bool

def flip (x : Vertex I) (i : I) : Vertex I := Function.update x i (!x i)

@[simp] theorem flip_apply_same (x : Vertex I) (i : I) : flip x i i = !x i := by
  simp [flip]
@[simp] theorem flip_apply_ne (x : Vertex I) {i j : I} (h : j ≠ i) :
    flip x i j = x j := by simp [flip, h]
@[simp] theorem flip_flip (x : Vertex I) (i : I) : flip (flip x i) i = x := by
  ext j
  by_cases h : j = i <;> simp [h, flip]
@[simp] theorem flip_ne_self (x : Vertex I) (i : I) : flip x i ≠ x := by
  intro h
  have := congrFun h i
  cases hxi : x i <;> simp [hxi] at this

def cubeGraph (I : Type*) [DecidableEq I] : SimpleGraph (Vertex I) where
  Adj x y := ∃ i, y = flip x i
  symm := by
    constructor
    rintro x y ⟨i, rfl⟩
    exact ⟨i, (flip_flip x i).symm⟩
  loopless := by
    constructor
    intro x h
    obtain ⟨i, hi⟩ := h
    exact flip_ne_self x i hi.symm

@[simp] theorem cubeGraph_adj (x y : Vertex I) :
    (cubeGraph I).Adj x y ↔ ∃ i, y = flip x i := Iff.rfl

variable [Fintype I]

def hdist (x y : Vertex I) : Nat := ∑ i, if x i = y i then 0 else 1

@[simp] theorem hdist_self (x : Vertex I) : hdist x x = 0 := by simp [hdist]
theorem hdist_comm (x y : Vertex I) : hdist x y = hdist y x := by
  simp only [hdist, eq_comm]
theorem hdist_eq_hammingDist (x y : Vertex I) : hdist x y = hammingDist x y := by
  simp [hdist, hammingDist, Finset.card_filter]
@[simp] theorem hdist_eq_zero (x y : Vertex I) : hdist x y = 0 ↔ x = y := by
  rw [hdist_eq_hammingDist, hammingDist_eq_zero]
theorem hdist_triangle (x y z : Vertex I) : hdist x z ≤ hdist x y + hdist y z := by
  simpa only [hdist_eq_hammingDist] using hammingDist_triangle x y z

/-- Updating a coordinate changes just its own Hamming contribution. -/
theorem hdist_update (x y : Vertex I) (i : I) (b : Bool) :
    hdist (Function.update x i b) y + (if x i = y i then 0 else 1) =
      hdist x y + (if b = y i then 0 else 1) := by
  unfold hdist
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have heq : (∑ j ∈ Finset.univ.erase i,
      if Function.update x i b j = y j then 0 else 1) =
      ∑ j ∈ Finset.univ.erase i, if x j = y j then 0 else 1 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self]
  rw [heq]
  omega

@[simp] theorem hdist_flip (x : Vertex I) (i : I) : hdist x (flip x i) = 1 := by
  rw [hdist_comm]
  have h := hdist_update x x i (!x i)
  cases hxi : x i <;> simp [hxi, flip] at h ⊢ <;> omega

theorem exists_walk_hdist (x y : Vertex I) :
    ∃ p : (cubeGraph I).Walk x y, p.length = hdist x y := by
  induction h : hdist x y using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases heq : x = y
    · subst y; exact ⟨.nil, by simpa using h⟩
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp heq
      have hb : (!x i) = y i := by
        cases hxi : x i <;> cases hyi : y i <;> simp_all
      have hdec : hdist (flip x i) y + 1 = hdist x y := by
        have h := hdist_update x y i (!x i)
        rw [if_neg hi, if_pos hb] at h
        simpa [flip] using h
      obtain ⟨p, hp⟩ := ih (hdist (flip x i) y) (by omega) (flip x i) y rfl
      exact ⟨.cons ⟨i, rfl⟩ p, by simp [hp]; omega⟩

theorem cubeGraph_connected : (cubeGraph I).Connected := by
  constructor
  intro x y
  obtain ⟨p, _⟩ := exists_walk_hdist x y
  exact ⟨p⟩

private theorem hdist_le_walk_length {x y : Vertex I} (p : (cubeGraph I).Walk x y) :
    hdist x y ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    obtain ⟨i, rfl⟩ := hab
    have htri := hdist_triangle a (flip a i) c
    rw [hdist_flip] at htri
    simp only [Walk.length_cons]
    omega

/-- The actual shortest-path metric of the Boolean hypercube is Hamming distance. -/
theorem cubeGraph_dist (x y : Vertex I) : (cubeGraph I).dist x y = hdist x y := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_hdist x y
    exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := cubeGraph_connected.exists_walk_length_eq_dist x y
    exact hp ▸ hdist_le_walk_length p

@[simp] theorem card_vertex : Fintype.card (Vertex I) = 2 ^ Fintype.card I := by
  simp [Vertex, Fintype.card_fun]

end ProbMetricDimProof.Hypercube
