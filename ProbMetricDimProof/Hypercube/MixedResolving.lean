import ProbMetricDimProof.Hypercube.Words
import ProbMetricDimProof.Hypercube.Shapes

/-! Exact maximal mixed equalizers and the half-order non-resolving profile. -/
namespace ProbMetricDimProof.Hypercube
open scoped BigOperators
open SimpleGraph
variable {I : Type*} [Fintype I] [DecidableEq I]

attribute [local instance] Classical.propDecidable

noncomputable def equalizer (X Y : Graph.MixedObject (cubeGraph I)) : Finset (Vertex I) :=
  Finset.univ.filter fun s => (Graph.mixedSystem (cubeGraph I)).dist s X =
    (Graph.mixedSystem (cubeGraph I)).dist s Y

@[simp] theorem mem_equalizer (X Y : Graph.MixedObject (cubeGraph I)) (s : Vertex I) :
    s ∈ equalizer X Y ↔ (Graph.mixedSystem (cubeGraph I)).dist s X =
      (Graph.mixedSystem (cubeGraph I)).dist s Y := by simp [equalizer]

theorem affine_sub (c d : Int) (a b : I → Int) (s : Vertex I) :
    affine (c-d) (fun i => a i - b i) s = affine c a s - affine d b s := by
  unfold affine
  have hsum : (∑ i, if s i then a i - b i else 0) =
      (∑ i, if s i then a i else 0) - ∑ i, if s i then b i else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases s i <;> simp
  rw [hsum]
  omega

theorem equalizer_eq_zeroSet (X Y : Graph.MixedObject (cubeGraph I)) :
    equalizer X Y = zeroSet
      ((∑ i, wordOffset (mixedWord X i)) - ∑ i, wordOffset (mixedWord Y i))
      (fun i => wordCoeff (mixedWord X i) - wordCoeff (mixedWord Y i)) := by
  ext s
  rw [mem_equalizer, mem_zeroSet, affine_sub, ← wordDist_affine, ← wordDist_affine,
    wordDist_mixedWord, wordDist_mixedWord]
  omega

/-- Every mixed equalizer has at most half the hypercube vertices. -/
theorem twice_card_equalizer_le (X Y : Graph.MixedObject (cubeGraph I)) (hXY : X ≠ Y) :
    2 * (equalizer X Y).card ≤ 2 ^ Fintype.card I := by
  rw [equalizer_eq_zeroSet]
  obtain ⟨i, hi⟩ := mixed_difference_nonconstant hXY
  exact twice_card_zeroSet_le _ _ hi

/-- The equalizers attaining the half-cube bound are coordinate slices and
XOR hyperplanes on two coordinates. -/
theorem maximal_equalizer_mem_planes (X Y : Graph.MixedObject (cubeGraph I)) (hXY : X ≠ Y)
    (hcard : 2 * (equalizer X Y).card = 2 ^ Fintype.card I) :
    equalizer X Y ∈ planes I := by
  rw [equalizer_eq_zeroSet] at hcard ⊢
  rcases maximal_zeroSet_classification _ _ (mixed_difference_nonconstant hXY) hcard with h | h
  · obtain ⟨i,b,h⟩ := h
    apply (mem_planes _).mpr
    refine ⟨{i}, Or.inl (Finset.card_singleton i), b, ?_⟩
    ext s
    simp [h s]
  · obtain ⟨i,j,hij,b,h⟩ := h
    apply (mem_planes _).mpr
    refine ⟨{i,j}, Or.inr (by simp [hij]), b, ?_⟩
    ext s
    simp [h s, hij]

theorem nonresolving_iff_subset_equalizer (S : Finset (Vertex I)) :
    ¬ Graph.MixedResolving (cubeGraph I) S ↔
      ∃ X Y, X ≠ Y ∧ S ⊆ equalizer X Y := by
  constructor
  · intro hn
    obtain ⟨X, hX⟩ := Classical.not_forall.mp hn
    obtain ⟨Y, hY⟩ := Classical.not_forall.mp hX
    have h := Classical.not_imp.mp hY
    refine ⟨X,Y,h.1, ?_⟩
    intro s hs
    apply (mem_equalizer _ _ _).mpr
    by_contra hdist
    exact h.2 ⟨s,hs,hdist⟩
  · rintro ⟨X,Y,hXY,hS⟩ hres
    obtain ⟨s,hs,hdist⟩ := hres X Y hXY
    exact hdist ((mem_equalizer _ _ _).mp (hS hs))

def cubeEdge (x : Vertex I) (i : I) : (cubeGraph I).edgeSet :=
  Graph.edgeOfAdj (cubeGraph I) (u := x) (v := flip x i) ⟨i,rfl⟩

@[simp] theorem cubeEdge_word (x : Vertex I) (i j : I) :
    edgeWord (cubeEdge x i) j = if j = i then none else some (x j) := by
  simp [cubeEdge]

theorem cubeEdge_injective (x : Vertex I) : Function.Injective (cubeEdge x) := by
  intro i j h
  by_contra hij
  have hword := congrArg (fun e => edgeWord e i) h
  simp [hij] at hword

/-- The edge distance removes exactly the mismatch at its free coordinate. -/
theorem edgeDist_cubeEdge_add (s x : Vertex I) (i : I) :
    Graph.edgeDist (cubeGraph I) s (cubeEdge x i) + (if s i = x i then 0 else 1) =
      hdist s x := by
  rw [← wordDist_edgeWord]
  unfold wordDist hdist
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have heq : (∑ j ∈ Finset.univ.erase i, mismatch (s j) (edgeWord (cubeEdge x i) j)) =
      ∑ j ∈ Finset.univ.erase i, if s j = x j then 0 else 1 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.ne_of_mem_erase hj, mismatch]
  rw [heq]
  simp [mismatch]

/-- Every coordinate slice is an equalizer of a vertex with an incident edge. -/
theorem plane_singleton_nonresolving (i : I) (b : Bool) :
    ¬ Graph.MixedResolving (cubeGraph I) (plane {i} b) := by
  let x : Vertex I := fun _ => b
  apply (nonresolving_iff_subset_equalizer _).mpr
  refine ⟨.vertex x, .edge (cubeEdge x i), by simp, ?_⟩
  intro s hs
  have hsi : s i = b := by simpa using hs
  apply (mem_equalizer _ _ _).mpr
  simp only [Graph.mixed_dist_vertex, Graph.mixed_dist_edge, cubeGraph_dist]
  have h := edgeDist_cubeEdge_add s x i
  simpa [x, hsi] using h.symm

/-- Every two-coordinate XOR plane is an equalizer of two incident edges. -/
theorem plane_pair_nonresolving {i j : I} (hij : i ≠ j) (b : Bool) :
    ¬ Graph.MixedResolving (cubeGraph I) (plane {i,j} b) := by
  let x : Vertex I := Function.update (fun _ => false) j b
  apply (nonresolving_iff_subset_equalizer _).mpr
  refine ⟨.edge (cubeEdge x i), .edge (cubeEdge x j), ?_, ?_⟩
  · intro h
    exact hij (cubeEdge_injective x (ResolverSystem.MixedObj.edge.inj h))
  · intro s hs
    have hparity : Bool.xor (s i) (s j) = b := by simpa [hij] using hs
    apply (mem_equalizer _ _ _).mpr
    simp only [Graph.mixed_dist_edge]
    have hi := edgeDist_cubeEdge_add s x i
    have hj := edgeDist_cubeEdge_add s x j
    have hxi : x i = false := by simp [x, hij]
    have hxj : x j = b := by simp [x]
    rw [hxi] at hi
    rw [hxj] at hj
    cases hsi : s i <;> cases hsj : s j <;> cases b <;>
      simp_all <;> omega

theorem plane_nonresolving {A : Finset I} (hA : A.card = 1 ∨ A.card = 2) (b : Bool) :
    ¬ Graph.MixedResolving (cubeGraph I) (plane A b) := by
  rcases hA with hA | hA
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hA
    exact plane_singleton_nonresolving i b
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hA
    exact plane_pair_nonresolving hij b

/-- The equality case of the equalizer bound is exactly the stated family. -/
theorem maximal_equalizer_iff (X Y : Graph.MixedObject (cubeGraph I)) (hXY : X ≠ Y) :
    2 * (equalizer X Y).card = 2 ^ Fintype.card I ↔ equalizer X Y ∈ planes I := by
  constructor
  · exact maximal_equalizer_mem_planes X Y hXY
  · intro h
    obtain ⟨A,hA,b,hplane⟩ := (mem_planes _).mp h
    rw [hplane]
    exact twice_card_plane hA b

/-- Every listed plane actually occurs as a maximal mixed equalizer. -/
theorem plane_is_equalizer {A : Finset I} (hA : A.card = 1 ∨ A.card = 2) (b : Bool) :
    ∃ X Y : Graph.MixedObject (cubeGraph I), X ≠ Y ∧ equalizer X Y = plane A b := by
  obtain ⟨X,Y,hXY,hsub⟩ := (nonresolving_iff_subset_equalizer _).mp (plane_nonresolving hA b)
  refine ⟨X,Y,hXY, ?_⟩
  have hc := twice_card_equalizer_le X Y hXY
  have hp := twice_card_plane hA b
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- The mixed non-resolving half-order sets are precisely the listed planes. -/
theorem nonresolving_half_iff_mem_planes (S : Finset (Vertex I))
    (hcard : 2 * S.card = 2 ^ Fintype.card I) :
    ¬ Graph.MixedResolving (cubeGraph I) S ↔ S ∈ planes I := by
  constructor
  · intro hnon
    obtain ⟨X,Y,hXY,hS⟩ := (nonresolving_iff_subset_equalizer S).mp hnon
    have hc := twice_card_equalizer_le X Y hXY
    have hle := Finset.card_le_card hS
    have heq : S = equalizer X Y := Finset.eq_of_subset_of_card_le hS (by omega)
    rw [heq] at hcard ⊢
    exact maximal_equalizer_mem_planes X Y hXY hcard
  · intro hS
    obtain ⟨A,hA,b,rfl⟩ := (mem_planes _).mp hS
    exact plane_nonresolving hA b

/-- Proposition 7.2's exact hypercube count, with no classification hypotheses. -/
theorem nonResolvingCount_half (d : Nat) (hd : 1 ≤ d) :
    nonResolvingCount (Vertex (Fin d)) (Graph.MixedResolving (cubeGraph (Fin d)))
      (2 ^ (d-1)) = d * (d+1) := by
  have hp : 2 * 2 ^ (d-1) = 2 ^ d := by
    conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    omega
  have hsets : nonResolvingSubsets (Vertex (Fin d))
      (Graph.MixedResolving (cubeGraph (Fin d))) (2^(d-1)) = planes (Fin d) := by
    ext S
    simp only [nonResolvingSubsets, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hc,hn⟩
      exact (nonresolving_half_iff_mem_planes S (by simpa [hc] using hp)).mp hn
    · intro hS
      obtain ⟨A,hA,b,rfl⟩ := (mem_planes _).mp hS
      have hc := twice_card_plane hA b
      have hsize : (plane A b).card = 2 ^ (d-1) := by simp only [Fintype.card_fin] at hc; omega
      exact ⟨hsize, plane_nonresolving hA b⟩
  unfold nonResolvingCount
  rw [hsets, card_planes, Fintype.card_fin]

end ProbMetricDimProof.Hypercube
