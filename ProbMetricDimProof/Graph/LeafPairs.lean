import ProbMetricDimProof.Graph.Leaves

/-! Local coupon constraints supplied by two leaves with a common neighbor. -/

namespace ProbMetricDimProof.Graph

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A leaf contributes one final step to every path from another vertex. -/
theorem leaf_dist_eq_parent_add_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) {l p s : V} (hl : G.degree l = 1) (hlp : G.Adj l p)
    (hs : s ≠ l) : G.dist s l = G.dist s p + 1 := by
  obtain ⟨q, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
  obtain ⟨w, _, hw⟩ := hc.exists_path_of_dist l s
  have hn : ¬ w.Nil := SimpleGraph.Walk.not_nil_of_ne hs.symm
  have hfirst : w.snd = p := (huniq w.snd (w.adj_snd hn)).trans (huniq p hlp).symm
  have htail : w.tail.length = G.dist w.snd s :=
    SimpleGraph.length_eq_dist_of_subwalk hw
      ((SimpleGraph.Walk.isSubwalk_drop w 1) : w.tail.IsSubwalk w)
  have hlen := w.length_tail_add_one hn
  simpa [htail, hw, hfirst, SimpleGraph.dist_comm] using hlen.symm

theorem leaf_edgeDist_eq_parent (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) {l p s : V} (hl : G.degree l = 1) (hlp : G.Adj l p)
    (hs : s ≠ l) : edgeDist G s (edgeOfAdj G hlp.symm) = G.dist s p := by
  obtain ⟨q, hq, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
  have hmax : IsMaximalNeighbor G l p := ⟨hlp, fun x hx =>
    Or.inl ((huniq x hx).trans (huniq p hlp).symm)⟩
  have hle := (maximalNeighbor_iff_dist_le G hc hlp).mp hmax s hs
  rw [edgeDist_edgeOfAdj, min_eq_left hle]

/-- Edge resolution must hit each pair of distinct leaves sharing a parent. -/
theorem edge_resolving_hits_leaf_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) {l₀ l₁ p : V} (hne : l₀ ≠ l₁)
    (h₀ : G.degree l₀ = 1) (h₁ : G.degree l₁ = 1)
    (ha₀ : G.Adj l₀ p) (ha₁ : G.Adj l₁ p)
    {S : Finset V} (hS : (edgeSystem G).Resolving S) : l₀ ∈ S ∨ l₁ ∈ S := by
  have he : edgeOfAdj G ha₀.symm ≠ edgeOfAdj G ha₁.symm := by
    intro h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with h | h
    · exact hne h.2
    · exact ha₀.ne h.2
  obtain ⟨s, hs, hsep⟩ := hS _ _ he
  by_contra hn
  push Not at hn
  have hs₀ : s ≠ l₀ := fun heq => hn.1 (heq ▸ hs)
  have hs₁ : s ≠ l₁ := fun heq => hn.2 (heq ▸ hs)
  exact hsep ((leaf_edgeDist_eq_parent G hc h₀ ha₀ hs₀).trans
    (leaf_edgeDist_eq_parent G hc h₁ ha₁ hs₁).symm)

end ProbMetricDimProof.Graph
