import ProbMetricDimProof.Complexity.GadgetCounts

set_option backward.isDefEq.respectTransparency false

/-!
# The cover weight of a graph with pendants

`coverWeight D = Σ_U [U admissible] 3^{|U|}` expands as a sum over vertex sets `Y`: each edge
contributes `4` if `Y` covers it, and `3` otherwise. Attach `t` pendant vertices to every vertex of
`H`, each by one edge, and repeat every edge of `H` `r` times. Summing out the pendants gives
`Σ_Y (3·16^t)^{|Y|} (15^t)^{N-|Y|} Π_g (Y covers g ? 4^r : 3^r)`. For large `r`, dividing by
`4^{r|E|}` keeps only the vertex covers:

  `Σ_{Y covers H} (3·16^t)^{|Y|} (15^t)^{N-|Y|}`,

a polynomial in `3·16^t / 15^t` whose coefficients count the vertex covers of each size.
-/

namespace ProbMetricDimProof.Hardness

open scoped BigOperators

variable {α ε : Type*} [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε]

/-! ### Invariance and the product formula -/

/-- Relabelling vertices and edges preserves the cover weight. -/
theorem coverWeight_congr {α' ε' : Type*} [Fintype α'] [DecidableEq α'] [Fintype ε']
    [DecidableEq ε'] (D : EdgeList α ε) (D' : EdgeList α' ε') (ev : α ≃ α') (ee : ε ≃ ε')
    (hsrc : ∀ g, D'.src (ee g) = ev (D.src g)) (hdst : ∀ g, D'.dst (ee g) = ev (D.dst g)) :
    coverWeight D = coverWeight D' := by
  rw [coverWeight_eq, coverWeight_eq]
  let e : α ⊕ ε ≃ α' ⊕ ε' := Equiv.sumCongr ev ee
  rw [← (Equiv.finsetCongr e).sum_comp]
  apply Finset.sum_congr rfl
  intro U _
  have hcover : coverConstraint D' (Equiv.finsetCongr e U) ↔ coverConstraint D U := by
    simp only [coverConstraint, Equiv.finsetCongr_apply, Finset.mem_map_equiv]
    constructor
    · intro h g
      have hg := h (ee g)
      simpa [e, hsrc, hdst] using hg
    · intro h g'
      obtain ⟨g, rfl⟩ := ee.surjective g'
      have hg := h g
      simpa [e, hsrc, hdst] using hg
  rw [if_congr hcover rfl rfl]
  simp [Equiv.finsetCongr_apply]

/-- `Σ_{Z ⊆ ε} [Z covers what `P` misses] 3^{|Z|} = Π_g (P g ? 4 : 3)`. -/
theorem sum_cover_edges (P : ε → Prop) [DecidablePred P] :
    (∑ Z : Finset ε, if ∀ g, g ∈ Z ∨ P g then 3 ^ Z.card else 0) =
      ∏ g : ε, (if P g then 4 else 3) := by
  have h := Finset.prod_add (fun _ : ε => (3 : Nat)) (fun g => if P g then 1 else 0) Finset.univ
  rw [Finset.powerset_univ] at h
  have hlhs : (∏ g : ε, if P g then 4 else 3) = ∏ g : ε, (3 + if P g then 1 else 0) := by
    apply Finset.prod_congr rfl
    intro g _
    split_ifs <;> rfl
  rw [hlhs, h]
  apply Finset.sum_congr rfl
  intro Z _
  rw [Finset.prod_const, Finset.prod_boole]
  have hiff : (∀ g ∈ Finset.univ \ Z, P g) ↔ ∀ g, g ∈ Z ∨ P g := by
    constructor
    · intro hP g
      by_cases hg : g ∈ Z
      · exact Or.inl hg
      · exact Or.inr (hP g (by simp [hg]))
    · intro hP g hg
      exact (hP g).resolve_left (by simpa using hg)
  by_cases hZ : ∀ g, g ∈ Z ∨ P g
  · have h2 : ∀ g ∈ Finset.univ \ Z, P g := hiff.mpr hZ
    rw [ite_eq_left_of_eq_true _ _ (eq_true hZ), ite_eq_left_of_eq_true _ _ (eq_true h2), mul_one]
  · have h2 : ¬ ∀ g ∈ Finset.univ \ Z, P g := fun h => hZ (hiff.mp h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hZ), ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]

/-- **Product formula** for the cover weight. -/
theorem coverWeight_eq_sum (D : EdgeList α ε) :
    coverWeight D = ∑ Y : Finset α, 3 ^ Y.card *
      ∏ g : ε, (if D.src g ∈ Y ∨ D.dst g ∈ Y then 4 else 3) := by
  rw [coverWeight_eq, ← (Finset.sumEquiv (α := α) (β := ε)).toEquiv.symm.sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro Y _
  rw [← sum_cover_edges, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Z _
  change (if coverConstraint D (Finset.disjSum Y Z) then 3 ^ (Finset.disjSum Y Z).card else 0) = _
  have hc : coverConstraint D (Finset.disjSum Y Z) ↔
      ∀ g, g ∈ Z ∨ (D.src g ∈ Y ∨ D.dst g ∈ Y) := by
    simp only [coverConstraint, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
  rw [if_congr hc rfl rfl, Finset.card_disjSum, pow_add]
  split_ifs <;> simp

/-! ### Pendants -/

/-- `H` with every edge repeated `r` times and `t` pendant vertices on every vertex. -/
def pendantList (H : EdgeList α ε) (r t : Nat) :
    EdgeList (α ⊕ (α × Fin t)) ((ε × Fin r) ⊕ (α × Fin t)) where
  src
    | .inl (g, _) => .inl (H.src g)
    | .inr (x, _) => .inl x
  dst
    | .inl (g, _) => .inl (H.dst g)
    | .inr (x, i) => .inr (x, i)
  src_ne_dst := by
    rintro (⟨g, _⟩ | ⟨x, i⟩) h
    · exact H.src_ne_dst g (Sum.inl_injective h)
    · exact Sum.inl_ne_inr h

omit [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε] in
/-- Choosing a subset of a product of binary choices factorizes. -/
theorem sum_subsets_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : ι → Nat) :
    (∑ Z : Finset ι, (∏ j ∈ Z, f j) * ∏ j ∈ Zᶜ, g j) = ∏ j : ι, (f j + g j) := by
  rw [Finset.prod_add f g Finset.univ, Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro Z _
  rw [Finset.compl_eq_univ_sdiff]

/-- Summing out the pendants of one vertex set. -/
theorem sum_pendant_part (Y : Finset α) (t : Nat) :
    (∑ Z : Finset (α × Fin t), 3 ^ Z.card *
      ∏ j : α × Fin t, (if j.1 ∈ Y ∨ j ∈ Z then 4 else 3)) =
        16 ^ (t * Y.card) * 15 ^ (t * (Fintype.card α - Y.card)) := by
  have hterm (Z : Finset (α × Fin t)) : 3 ^ Z.card *
      ∏ j : α × Fin t, (if j.1 ∈ Y ∨ j ∈ Z then 4 else 3) =
        (∏ j ∈ Z, 12) * ∏ j ∈ Zᶜ, (if j.1 ∈ Y then 4 else 3) := by
    rw [← Finset.prod_mul_prod_compl Z]
    have h1 : (∏ j ∈ Z, (if j.1 ∈ Y ∨ j ∈ Z then 4 else 3)) = ∏ j ∈ Z, 4 :=
      Finset.prod_congr rfl fun j hj => by simp [hj]
    have h2 : (∏ j ∈ Zᶜ, (if j.1 ∈ Y ∨ j ∈ Z then 4 else 3)) =
        ∏ j ∈ Zᶜ, (if j.1 ∈ Y then 4 else 3) :=
      Finset.prod_congr rfl fun j hj => by
        have hj' : j ∉ Z := Finset.mem_compl.mp hj
        simp [hj']
    rw [h1, h2, Finset.prod_const, Finset.prod_const, ← mul_assoc, ← mul_pow]
    norm_num
  simp_rw [hterm]
  rw [sum_subsets_prod, Fintype.prod_prod_type]
  have hx (x : α) : (∏ _i : Fin t, (12 + if x ∈ Y then 4 else 3)) =
      (if x ∈ Y then 16 else 15) ^ t := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    split_ifs <;> rfl
  simp_rw [hx]
  rw [Finset.prod_pow, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hY : (Finset.univ.filter fun x => x ∈ Y).card = Y.card := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hnY : (Finset.univ.filter fun x => x ∉ Y).card = Fintype.card α - Y.card := by
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ_sdiff]
  rw [hY, hnY, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm Y.card t,
    Nat.mul_comm (Fintype.card α - Y.card) t]

/-- **Pendant formula** for the cover weight. -/
theorem coverWeight_pendantList (H : EdgeList α ε) (r t : Nat) :
    coverWeight (pendantList H r t) = ∑ Y : Finset α,
      (3 * 16 ^ t) ^ Y.card * (15 ^ t) ^ (Fintype.card α - Y.card) *
        ∏ g : ε, (if H.src g ∈ Y ∨ H.dst g ∈ Y then 4 ^ r else 3 ^ r) := by
  rw [coverWeight_eq_sum, ← (Finset.sumEquiv (α := α) (β := α × Fin t)).toEquiv.symm.sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro Y _
  have hsplit (Z : Finset (α × Fin t)) :
      3 ^ (Finset.disjSum Y Z).card * ∏ g' : (ε × Fin r) ⊕ (α × Fin t),
        (if (pendantList H r t).src g' ∈ Finset.disjSum Y Z ∨
          (pendantList H r t).dst g' ∈ Finset.disjSum Y Z then 4 else 3) =
      (3 ^ Y.card * ∏ g : ε, (if H.src g ∈ Y ∨ H.dst g ∈ Y then 4 ^ r else 3 ^ r)) *
        (3 ^ Z.card * ∏ j : α × Fin t, (if j.1 ∈ Y ∨ j ∈ Z then 4 else 3)) := by
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Finset.card_disjSum, pow_add]
    have hH : (∏ g : ε, ∏ _c : Fin r,
        (if (pendantList H r t).src (Sum.inl (g, _c)) ∈ Finset.disjSum Y Z ∨
          (pendantList H r t).dst (Sum.inl (g, _c)) ∈ Finset.disjSum Y Z then 4 else 3)) =
        ∏ g : ε, (if H.src g ∈ Y ∨ H.dst g ∈ Y then 4 ^ r else 3 ^ r) := by
      apply Finset.prod_congr rfl
      intro g _
      simp only [pendantList, Finset.inl_mem_disjSum, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      split_ifs <;> rfl
    have hP : (∏ j : α × Fin t,
        (if (pendantList H r t).src (Sum.inr j) ∈ Finset.disjSum Y Z ∨
          (pendantList H r t).dst (Sum.inr j) ∈ Finset.disjSum Y Z then 4 else 3)) =
        ∏ j : α × Fin t, (if j.1 ∈ Y ∨ j ∈ Z then 4 else 3) := by
      apply Finset.prod_congr rfl
      rintro ⟨x, i⟩ _
      simp only [pendantList, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
    rw [hH, hP]
    ring
  change (∑ Z : Finset (α × Fin t), 3 ^ (Finset.disjSum Y Z).card * ∏ g' : (ε × Fin r) ⊕ (α × Fin t),
    (if (pendantList H r t).src g' ∈ Finset.disjSum Y Z ∨
      (pendantList H r t).dst g' ∈ Finset.disjSum Y Z then 4 else 3)) = _
  simp_rw [hsplit]
  rw [← Finset.mul_sum, sum_pendant_part, mul_pow]
  simp only [← pow_mul]
  ring

/-! ### Keeping only the vertex covers -/

/-- Enough copies of each edge of `H` for `pendantList` to separate the vertex covers. -/
def pendantCopies (N t : Nat) : Nat := 5 * ((2 * t + 1) * N) + 1

theorem pendantCopies_spec (N t : Nat) :
    3 ^ pendantCopies N t * (3 * 16 ^ t + 15 ^ t) ^ N < 4 ^ pendantCopies N t := by
  set K := (2 * t + 1) * N
  have hbase : 3 * 16 ^ t + 15 ^ t ≤ 4 ^ (2 * t + 1) := by
    have h15 : 15 ^ t ≤ 16 ^ t := Nat.pow_le_pow_left (by norm_num) t
    have h16 : (16 : Nat) ^ t = 4 ^ (2 * t) := by
      rw [pow_mul]
      norm_num
    rw [pow_succ, h16.symm]
    omega
  have hpow : (3 * 16 ^ t + 15 ^ t) ^ N ≤ 4 ^ K := by
    calc (3 * 16 ^ t + 15 ^ t) ^ N ≤ (4 ^ (2 * t + 1)) ^ N := Nat.pow_le_pow_left hbase N
      _ = 4 ^ K := by rw [← pow_mul]
  have hkey : 3 ^ (5 * K + 1) * 4 ^ K < 4 ^ (5 * K + 1) := by
    have h972 : (972 : Nat) ^ K ≤ 1024 ^ K := Nat.pow_le_pow_left (by norm_num) K
    have hl : 3 ^ (5 * K + 1) * 4 ^ K = 3 * 972 ^ K := by
      rw [pow_succ, pow_mul, show (972 : Nat) = 3 ^ 5 * 4 by norm_num, mul_pow]
      ring
    have hr : (4 : Nat) ^ (5 * K + 1) = 4 * 1024 ^ K := by
      rw [pow_succ, pow_mul, show (1024 : Nat) = 4 ^ 5 by norm_num]
      ring
    rw [hl, hr]
    have hpos : 0 < (1024 : Nat) ^ K := by positivity
    omega
  calc 3 ^ pendantCopies N t * (3 * 16 ^ t + 15 ^ t) ^ N ≤ 3 ^ (5 * K + 1) * 4 ^ K :=
        Nat.mul_le_mul_left _ hpow
    _ < 4 ^ (5 * K + 1) := hkey
    _ = 4 ^ pendantCopies N t := rfl

/-- Dividing the repeated-edge product keeps just the contributions from vertex covers
when the total weight of subsets is small enough. -/
theorem repeatedCoverProduct_div (H : EdgeList α ε) (r : Nat) (a : Finset α → Nat)
    (hr : 3 ^ r * (∑ Y : Finset α, a Y) < 4 ^ r) :
    (∑ Y : Finset α, a Y *
      ∏ g : ε, (if H.src g ∈ Y ∨ H.dst g ∈ Y then 4 ^ r else 3 ^ r)) /
        4 ^ (r * Fintype.card ε) =
      ∑ Y : Finset α, if H.IsVertexCover Y then a Y else 0 := by
  set P : Finset α → Nat := fun Y =>
    ∏ g : ε, (if H.src g ∈ Y ∨ H.dst g ∈ Y then 4 ^ r else 3 ^ r)
  set C := ∑ Y : Finset α, if H.IsVertexCover Y then a Y else 0
  set E := ∑ Y : Finset α, if H.IsVertexCover Y then 0 else a Y * P Y
  have hcoverP (Y : Finset α) (hY : H.IsVertexCover Y) : P Y = 4 ^ (r * Fintype.card ε) := by
    simp only [P]
    have hfun : ∀ g ∈ (Finset.univ : Finset ε),
        (if H.src g ∈ Y ∨ H.dst g ∈ Y then 4 ^ r else 3 ^ r) = 4 ^ r :=
      fun g _ => ite_eq_left_of_eq_true _ _ (eq_true (hY g))
    rw [Finset.prod_congr rfl hfun, Finset.prod_const, Finset.card_univ, ← pow_mul]
  have hsplit : (∑ Y : Finset α, a Y * P Y) = C * 4 ^ (r * Fintype.card ε) + E := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro Y _
    by_cases hY : H.IsVertexCover Y
    · have h := hcoverP Y hY
      simp only [hY, ↓reduceIte, h, add_zero]
    · simp only [hY, ↓reduceIte, zero_mul, zero_add]
  have hE : E < 4 ^ (r * Fintype.card ε) := by
    by_cases he : Fintype.card ε = 0
    · have hall : ∀ Y : Finset α, H.IsVertexCover Y := fun Y g =>
        (Fintype.card_eq_zero_iff.mp he).elim g
      have hE0 : E = 0 := Finset.sum_eq_zero fun Y _ => by simp [hall Y]
      rw [hE0, he]
      simp
    have hbound (Y : Finset α) (hY : ¬ H.IsVertexCover Y) :
        P Y ≤ 3 ^ r * 4 ^ (r * (Fintype.card ε - 1)) := by
      simp only [EdgeList.IsVertexCover, not_forall, not_or] at hY
      obtain ⟨g, hg⟩ := hY
      simp only [P]
      have hng : ¬ (H.src g ∈ Y ∨ H.dst g ∈ Y) := by tauto
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ g)]
      simp only [hng, ↓reduceIte]
      apply Nat.mul_le_mul_left
      calc (∏ x ∈ Finset.univ.erase g, (if H.src x ∈ Y ∨ H.dst x ∈ Y then 4 ^ r else 3 ^ r))
          ≤ (4 ^ r) ^ (Finset.univ.erase g).card := by
            apply Finset.prod_le_pow_card
            intro x _
            split_ifs
            · exact le_rfl
            · exact Nat.pow_le_pow_left (by norm_num) r
        _ = 4 ^ (r * (Fintype.card ε - 1)) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ g), Finset.card_univ, ← pow_mul]
    calc E ≤ ∑ Y : Finset α, a Y * (3 ^ r * 4 ^ (r * (Fintype.card ε - 1))) := by
          apply Finset.sum_le_sum
          intro Y _
          by_cases hY : H.IsVertexCover Y
          · simp [hY]
          · simp only [hY, ↓reduceIte]
            exact Nat.mul_le_mul_left _ (hbound Y hY)
      _ = 3 ^ r * (∑ Y : Finset α, a Y) * 4 ^ (r * (Fintype.card ε - 1)) := by
          rw [← Finset.sum_mul]
          ring
      _ < 4 ^ r * 4 ^ (r * (Fintype.card ε - 1)) :=
          Nat.mul_lt_mul_of_pos_right hr (by positivity)
      _ = 4 ^ (r * Fintype.card ε) := by
          rw [← pow_add]
          congr 1
          have : 1 ≤ Fintype.card ε := Nat.one_le_iff_ne_zero.mpr he
          rw [Nat.mul_sub, Nat.mul_one]
          have : r ≤ r * Fintype.card ε := Nat.le_mul_of_pos_right r this
          omega
  rw [hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hE,
    Nat.zero_add]

/-- **Floor step**: with enough copies, integer division keeps exactly the vertex covers. -/
theorem coverWeight_pendant_div (H : EdgeList α ε) (r t : Nat)
    (hr : 3 ^ r * (3 * 16 ^ t + 15 ^ t) ^ Fintype.card α < 4 ^ r) :
    coverWeight (pendantList H r t) / 4 ^ (r * Fintype.card ε) =
      ∑ Y : Finset α, if H.IsVertexCover Y then
        (3 * 16 ^ t) ^ Y.card * (15 ^ t) ^ (Fintype.card α - Y.card) else 0 := by
  rw [coverWeight_pendantList]
  apply repeatedCoverProduct_div H r
  rw [Fintype.sum_pow_mul_eq_add_pow α _ _]
  exact hr

omit [DecidableEq ε] in
/-- The surviving sum, grouped by the size of the cover. -/
theorem sum_covers_by_size (H : EdgeList α ε) (a b : Nat) :
    (∑ Y : Finset α, if H.IsVertexCover Y then a ^ Y.card * b ^ (Fintype.card α - Y.card) else 0) =
      ∑ j ∈ Finset.range (Fintype.card α + 1),
        ((Finset.univ : Finset (Finset α)).filter fun Y =>
          H.IsVertexCover Y ∧ Y.card = j).card * (a ^ j * b ^ (Fintype.card α - j)) := by
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
    (g := Finset.card) (t := Finset.range (Fintype.card α + 1))]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.filter_filter, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
    apply Finset.sum_congr rfl
    intro Y hY
    rw [(Finset.mem_filter.mp hY).2.2]
  · intro Y _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ Y))

end ProbMetricDimProof.Hardness
