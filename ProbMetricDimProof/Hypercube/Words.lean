import ProbMetricDimProof.Hypercube.Affine

/-! Fixed/free coordinate words encode vertices, edges, and their distances. -/
namespace ProbMetricDimProof.Hypercube
open scoped BigOperators
open SimpleGraph
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Word (I : Type*) := I → Option Bool

def mismatch (b : Bool) : Option Bool → Nat
  | none => 0
  | some t => if b = t then 0 else 1

def wordDist (s : Vertex I) (w : Word I) : Nat := ∑ i, mismatch (s i) (w i)

def wordCoeff : Option Bool → Int
  | none => 0
  | some false => 1
  | some true => -1

def wordOffset : Option Bool → Int
  | some true => 1
  | _ => 0

theorem wordCoeff_injective : Function.Injective wordCoeff := by decide

theorem wordDist_affine (s : Vertex I) (w : Word I) :
    (wordDist s w : Int) = affine (∑ i, wordOffset (w i)) (fun i => wordCoeff (w i)) s := by
  simp only [wordDist, Nat.cast_sum, affine, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hw : w i with
  | none => simp [hw, mismatch, wordOffset, wordCoeff]
  | some b => cases b <;> cases hs : s i <;> simp [hw, hs, mismatch, wordOffset, wordCoeff]

def vertexWord (x : Vertex I) : Word I := fun i => some (x i)

def edgeWordFn (x y : Vertex I) : Word I :=
  fun i => if x i = y i then some (x i) else none

theorem edgeWordFn_comm (x y : Vertex I) : edgeWordFn x y = edgeWordFn y x := by
  ext i
  by_cases h : x i = y i <;> simp [edgeWordFn, h, Ne.symm, eq_comm]

noncomputable def edgeWord (e : (cubeGraph I).edgeSet) : Word I :=
  Sym2.lift ⟨edgeWordFn, edgeWordFn_comm⟩ e.val

noncomputable def mixedWord : Graph.MixedObject (cubeGraph I) → Word I
  | .vertex x => vertexWord x
  | .edge e => edgeWord e

@[simp] theorem edgeWord_edgeOfAdj {x y : Vertex I} (h : (cubeGraph I).Adj x y) :
    edgeWord (Graph.edgeOfAdj (cubeGraph I) h) = edgeWordFn x y := rfl

@[simp] theorem edgeWordFn_flip (x : Vertex I) (i : I) (j : I) :
    edgeWordFn x (flip x i) j = if j = i then none else some (x j) := by
  by_cases h : j = i
  · subst j
    cases hxi : x i <;> simp [edgeWordFn, hxi]
  · simp [edgeWordFn, h]

@[simp] theorem wordDist_vertexWord (s x : Vertex I) :
    wordDist s (vertexWord x) = hdist s x := by rfl

/-- Distance to the edge with free coordinate `i` is the number of mismatches
on the other, fixed coordinates. -/
theorem wordDist_edgeWordFn_flip (s x : Vertex I) (i : I) :
    wordDist s (edgeWordFn x (flip x i)) = min (hdist s x) (hdist s (flip x i)) := by
  unfold wordDist hdist
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have h1 : (∑ j ∈ Finset.univ.erase i, mismatch (s j) (edgeWordFn x (flip x i) j)) =
      ∑ j ∈ Finset.univ.erase i, if s j = x j then 0 else 1 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.ne_of_mem_erase hj, mismatch]
  have h2 : (∑ j ∈ Finset.univ.erase i, if s j = flip x i j then 0 else 1) =
      ∑ j ∈ Finset.univ.erase i, if s j = x j then 0 else 1 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.ne_of_mem_erase hj]
  rw [h1, h2]
  cases hsi : s i <;> cases hxi : x i <;> simp [hsi, hxi, mismatch]

theorem wordDist_edgeWord (s : Vertex I) (e : (cubeGraph I).edgeSet) :
    wordDist s (edgeWord e) = Graph.edgeDist (cubeGraph I) s e := by
  obtain ⟨x, y, h, rfl⟩ := Graph.exists_edge_endpoints (cubeGraph I) e
  obtain ⟨i, rfl⟩ := h
  rw [edgeWord_edgeOfAdj, Graph.edgeDist_edgeOfAdj,
    cubeGraph_dist, cubeGraph_dist, wordDist_edgeWordFn_flip]

theorem wordDist_mixedWord (s : Vertex I) (X : Graph.MixedObject (cubeGraph I)) :
    wordDist s (mixedWord X) = (Graph.mixedSystem (cubeGraph I)).dist s X := by
  cases X with
  | vertex x => exact (cubeGraph_dist s x).symm
  | edge e => exact wordDist_edgeWord s e

theorem mixedWord_injective : Function.Injective (mixedWord (I := I)) := by
  intro X Y h
  apply Graph.mixed_codes_injective _ cubeGraph_connected
  intro s
  rw [← wordDist_mixedWord, ← wordDist_mixedWord, h]

/-- Distinct mixed objects yield a nonconstant affine distance difference. -/
theorem mixed_difference_nonconstant {X Y : Graph.MixedObject (cubeGraph I)} (h : X ≠ Y) :
    ∃ i, wordCoeff (mixedWord X i) - wordCoeff (mixedWord Y i) ≠ 0 := by
  by_contra hn
  apply h
  apply mixedWord_injective
  funext i
  apply wordCoeff_injective
  have hi : ¬ (wordCoeff (mixedWord X i) - wordCoeff (mixedWord Y i) ≠ 0) := by
    intro hi
    exact hn ⟨i, hi⟩
  omega

end ProbMetricDimProof.Hypercube
