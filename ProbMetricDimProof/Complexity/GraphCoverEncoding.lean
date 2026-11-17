import ProbMetricDimProof.Complexity.CoverReduction

/-!
# Encoding a finite conflict graph as a vertex-cover input

Enumerate each edge once, in increasing vertex order. Complementation identifies
the resulting vertex-cover count with the number of subsets avoiding conflicts.
-/

namespace ProbMetricDimProof.Hardness

def graphEdges (n : Nat) (adj : Nat → Nat → Bool) : List (Nat × Nat) :=
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v => decide (u < v) && adj u v).map fun v => (u, v)

@[simp]
theorem mem_graphEdges (n : Nat) (adj : Nat → Nat → Bool) (u v : Nat) :
    (u, v) ∈ graphEdges n adj ↔ u < n ∧ v < n ∧ u < v ∧ adj u v = true := by
  simp [graphEdges, List.mem_flatMap, and_assoc]

def graphCoverInput (n : Nat) (adj : Nat → Nat → Bool) : CoverInput where
  v := n
  e := (graphEdges n adj).length
  src := (graphEdges n adj).map Prod.fst
  dst := (graphEdges n adj).map Prod.snd

theorem graphCoverInput_valid (n : Nat) (adj : Nat → Nat → Bool) :
    validCoverInput (graphCoverInput n adj) = true := by
  rw [validCoverInput_spec]
  intro g
  have hg : g.val < (graphEdges n adj).length := g.isLt
  have hm := (mem_graphEdges n adj _ _).mp (List.getElem_mem hg)
  have hs : ((graphCoverInput n adj).src.getD g.val 0) = ((graphEdges n adj)[g.val]).1 := by
    change (((graphEdges n adj).map Prod.fst).getD g.val 0) = _
    rw [List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map]
  have hd : ((graphCoverInput n adj).dst.getD g.val 0) = ((graphEdges n adj)[g.val]).2 := by
    change (((graphEdges n adj).map Prod.snd).getD g.val 0) = _
    rw [List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map]
  rw [hs, hd]
  exact ⟨hm.1, hm.2.1, Nat.ne_of_lt hm.2.2.1⟩

@[simp]
theorem graphCoverInput_src (n : Nat) (adj : Nat → Nat → Bool)
    (g : Fin (graphEdges n adj).length) :
    ((edgeListOfInput (graphCoverInput n adj) (graphCoverInput_valid n adj)).src g).val =
      ((graphEdges n adj)[g.val]).1 := by
  change (((graphEdges n adj).map Prod.fst).getD g.val 0) = _
  rw [List.getD_eq_getElem _ _ (by simpa using g.isLt), List.getElem_map]

@[simp]
theorem graphCoverInput_dst (n : Nat) (adj : Nat → Nat → Bool)
    (g : Fin (graphEdges n adj).length) :
    ((edgeListOfInput (graphCoverInput n adj) (graphCoverInput_valid n adj)).dst g).val =
      ((graphEdges n adj)[g.val]).2 := by
  change (((graphEdges n adj).map Prod.snd).getD g.val 0) = _
  rw [List.getD_eq_getElem _ _ (by simpa using g.isLt), List.getElem_map]

theorem graphCoverInput_covers_iff (n : Nat) (adj : Nat → Nat → Bool) (S : Finset (Fin n)) :
    (edgeListOfInput (graphCoverInput n adj) (graphCoverInput_valid n adj)).IsVertexCover S ↔
      ∀ u v : Fin n, u.val < v.val → adj u.val v.val = true → u ∈ S ∨ v ∈ S := by
  constructor
  · intro h u v huv hadj
    have hm := (mem_graphEdges n adj u.val v.val).mpr ⟨u.isLt, v.isLt, huv, hadj⟩
    obtain ⟨g, hg⟩ := List.mem_iff_get.mp hm
    have hs : (edgeListOfInput (graphCoverInput n adj) (graphCoverInput_valid n adj)).src g = u := by
      apply Fin.ext
      rw [graphCoverInput_src]
      exact congrArg Prod.fst hg
    have hd : (edgeListOfInput (graphCoverInput n adj) (graphCoverInput_valid n adj)).dst g = v := by
      apply Fin.ext
      rw [graphCoverInput_dst]
      exact congrArg Prod.snd hg
    simpa only [hs, hd] using h g
  · intro h g
    have hm := (mem_graphEdges n adj _ _).mp (List.getElem_mem g.isLt)
    apply h
    · simpa only [graphCoverInput_src, graphCoverInput_dst, List.get_eq_getElem] using hm.2.2.1
    · simpa only [graphCoverInput_src, graphCoverInput_dst, List.get_eq_getElem] using hm.2.2.2

def GraphIndependent (n : Nat) (adj : Nat → Nat → Bool) (S : Finset (Fin n)) : Prop :=
  ∀ u v : Fin n, u.val < v.val → adj u.val v.val = true → ¬ (u ∈ S ∧ v ∈ S)

instance (n : Nat) (adj : Nat → Nat → Bool) : DecidablePred (GraphIndependent n adj) := by
  intro S
  unfold GraphIndependent
  infer_instance

theorem graphIndependent_map_iff {V : Type*} [DecidableEq V] (n : Nat)
    (adj : Nat → Nat → Bool) (e : Fin n ≃ V) (R : V → V → Prop)
    (hsymm : Symmetric R) (hirr : ∀ x, ¬ R x x)
    (hadj : ∀ u v : Fin n, adj u.val v.val = true ↔ R (e u) (e v))
    (S : Finset (Fin n)) :
    GraphIndependent n adj S ↔
      ∀ x ∈ S.map e.toEmbedding, ∀ y ∈ S.map e.toEmbedding, ¬ R x y := by
  have hpoint : GraphIndependent n adj S ↔
      ∀ u ∈ S, ∀ v ∈ S, ¬ R (e u) (e v) := by
    constructor
    · intro h u hu v hv hR
      rcases lt_trichotomy u.val v.val with huv | huv | huv
      · exact h u v huv ((hadj u v).mpr hR) ⟨hu, hv⟩
      · have heq : u = v := Fin.ext huv
        exact hirr (e u) (by simpa only [← heq] using hR)
      · exact h v u huv ((hadj v u).mpr (hsymm hR)) ⟨hv, hu⟩
    · intro h u v _ hadj'
      rintro ⟨hu, hv⟩
      exact h u hu v hv ((hadj u v).mp hadj')
  rw [hpoint]
  constructor
  · intro h x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact h u hu v hv
  · intro h u hu v hv
    exact h (e u) (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
      (e v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)

theorem coverCount_graphCoverInput (n : Nat) (adj : Nat → Nat → Bool) :
    coverCount (graphCoverInput n adj) =
      ((Finset.univ : Finset (Finset (Fin n))).filter (GraphIndependent n adj)).card := by
  rw [coverCount, dif_pos (graphCoverInput_valid n adj), EdgeList.vertexCoverCount]
  apply Finset.card_nbij' (fun S => Sᶜ) (fun S => Sᶜ)
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    have h := (graphCoverInput_covers_iff n adj S).mp hS
    intro u v huv hadj
    simpa only [Finset.mem_compl, not_and_or, not_not] using h u v huv hadj
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    apply (graphCoverInput_covers_iff n adj Sᶜ).mpr
    intro u v huv hadj
    simpa only [Finset.mem_compl, not_and_or] using hS u v huv hadj
  · intro S _
    exact compl_compl S
  · intro S _
    exact compl_compl S

theorem card_filter_finset_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W)
    (C : Finset V → Prop) (D : Finset W → Prop) [DecidablePred C] [DecidablePred D]
    (h : ∀ S, C S ↔ D (S.map e.toEmbedding)) :
    ((Finset.univ : Finset (Finset V)).filter C).card =
      ((Finset.univ : Finset (Finset W)).filter D).card := by
  apply Finset.card_nbij' (fun S => S.map e.toEmbedding) (fun S => S.map e.symm.toEmbedding)
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact (h S).mp hS
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    apply (h _).mpr
    simpa [Finset.map_eq_image, Finset.image_image] using hS
  · intro S _
    simp [Finset.map_eq_image, Finset.image_image]
  · intro S _
    simp [Finset.map_eq_image, Finset.image_image]

end ProbMetricDimProof.Hardness
