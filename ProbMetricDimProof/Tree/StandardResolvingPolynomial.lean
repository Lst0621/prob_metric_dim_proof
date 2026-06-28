import ProbMetricDimProof.PDim.ResolvingPolynomial
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Standard resolving polynomial for trees

This file records the Lean-side polynomial used in the standard tree theorem.

The graph-theoretic input is the usual characterization for trees: a set
resolves a non-path tree iff, at every exterior major vertex, it meets all but
at most one terminal branch.  Once that characterization has supplied the
coefficient counts, polynomial equality is just extensionality of coefficients.
-/

namespace ProbMetricDimProof
namespace Tree

open Polynomial
open scoped BigOperators

/-- The contribution of marking a terminal branch with `b` vertices.

Here "marked" means that the chosen resolving set contains a nonempty subset
somewhere on the branch, not necessarily the terminal leaf itself. -/
noncomputable def branchPoly (b : Nat) : Polynomial Int :=
  ((1 : Polynomial Int) + X) ^ b - 1

/-- A terminal branch contributes one nonempty choice in each positive degree. -/
theorem coeff_branchPoly (b k : Nat) :
    (branchPoly b).coeff k =
      if k = 0 then 0 else (Nat.choose b k : Int) := by
  by_cases hk : k = 0
  · subst k
    simp [branchPoly, Polynomial.coeff_one_add_X_pow]
  · have hone : (1 : Polynomial Int).coeff k = 0 := by
      simp [Polynomial.coeff_one, hk]
    simp [branchPoly, Polynomial.coeff_one_add_X_pow, hk, hone]

/-- Number of nonempty `k`-subsets of a branch with `b` vertices. -/
theorem resolvingCount_nonempty_fin (b k : Nat) :
    resolvingCount (Fin b) (fun S : Finset (Fin b) => S.Nonempty) k =
      if k = 0 then 0 else Nat.choose b k := by
  classical
  unfold resolvingCount
  by_cases hk : k = 0
  · subst k
    simp
  · have hfilter :
        ((Finset.univ : Finset (Fin b)).powersetCard k).filter
            (fun S : Finset (Fin b) => S.Nonempty) =
          (Finset.univ : Finset (Fin b)).powersetCard k := by
        apply Finset.filter_true_of_mem
        intro S hS
        have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        exact Finset.card_pos.mp (by
          rw [hcard]
          exact Nat.pos_of_ne_zero hk)
    rw [hfilter]
    simp [hk]

/-- `branchPoly b` is the ordinary generating function for nonempty subsets of
a branch with `b` vertices. -/
theorem branchPoly_eq_resolvingPolynomial_nonempty (b : Nat) :
    branchPoly b =
      resolvingPolynomial (Fin b) (fun S : Finset (Fin b) => S.Nonempty) := by
  ext k
  rw [coeff_branchPoly, coeff_resolvingPolynomial, resolvingCount_nonempty_fin]
  by_cases hk : k = 0 <;> simp [hk]

/-- Number of unconstrained `k`-subsets of `Fin c`. -/
theorem resolvingCount_true_fin (c k : Nat) :
    resolvingCount (Fin c) (fun _S : Finset (Fin c) => True) k =
      Nat.choose c k := by
  classical
  unfold resolvingCount
  simp

/-- `(1 + X)^c` is the ordinary generating function for arbitrary subsets of
`c` free vertices. -/
theorem one_add_X_pow_eq_resolvingPolynomial_true (c : Nat) :
    ((1 : Polynomial Int) + X) ^ c =
      resolvingPolynomial (Fin c) (fun _S : Finset (Fin c) => True) := by
  ext k
  rw [Polynomial.coeff_one_add_X_pow, coeff_resolvingPolynomial,
    resolvingCount_true_fin]

/-- `(1 + X)^c` is the generating function for arbitrary subsets of `Fin c`. -/
theorem one_add_X_pow_eq_allSubsetPolynomial (c : Nat) :
    ((1 : Polynomial Int) + X) ^ c =
      Finset.sum ((Finset.univ : Finset (Fin c)).powerset)
        fun S => (X : Polynomial Int) ^ S.card := by
  classical
  rw [one_add_X_pow_eq_resolvingPolynomial_true]
  unfold resolvingPolynomial
  simp

/-- Assemble one subset in each branch into a subset of the dependent sum of
branch vertices. -/
noncomputable def sigmaBranchSubset
    {ι : Type*} [Fintype ι] {b : ι -> Nat}
    (T : ∀ i, Finset (Fin (b i))) :
    Finset (Sigma fun i : ι => Fin (b i)) :=
  Finset.univ.sigma T

/-- Recover the fiber over one branch from a subset of the dependent sum. -/
noncomputable def branchFiberSubset
    {ι : Type*} [Fintype ι] {b : ι -> Nat}
    (S : Finset (Sigma fun i : ι => Fin (b i))) (i : ι) :
    Finset (Fin (b i)) := by
  classical
  exact Finset.univ.filter fun x => (⟨i, x⟩ : Sigma fun i : ι => Fin (b i)) ∈ S

@[simp]
theorem branchFiberSubset_sigmaBranchSubset
    {ι : Type*} [Fintype ι] {b : ι -> Nat}
    (T : ∀ i, Finset (Fin (b i))) (i : ι) :
    branchFiberSubset (sigmaBranchSubset T) i = T i := by
  classical
  ext x
  simp [branchFiberSubset, sigmaBranchSubset]

@[simp]
theorem sigmaBranchSubset_branchFiberSubset
    {ι : Type*} [Fintype ι] {b : ι -> Nat}
    (S : Finset (Sigma fun i : ι => Fin (b i))) :
    sigmaBranchSubset (fun i => branchFiberSubset S i) = S := by
  classical
  ext x
  cases x with
  | mk i x =>
      simp [sigmaBranchSubset, branchFiberSubset]

/-- A subset of branch vertices hits every branch. -/
def hitAllBranches
    {ι : Type*} {b : ι -> Nat}
    (S : Finset (Sigma fun i : ι => Fin (b i))) : Prop :=
  ∀ i, ∃ x : Fin (b i), (⟨i, x⟩ : Sigma fun i : ι => Fin (b i)) ∈ S

/-- A subset of branch vertices hits a specified branch. -/
def branchHitLocal
    {ι : Type*} {b : ι -> Nat}
    (S : Finset (Sigma fun i : ι => Fin (b i))) (i : ι) : Prop :=
  ∃ x : Fin (b i), (⟨i, x⟩ : Sigma fun i : ι => Fin (b i)) ∈ S

/-- Branches missed by a subset of branch vertices. -/
noncomputable def missedBranchesLocal
    {ι : Type*} [Fintype ι] {b : ι -> Nat}
    (S : Finset (Sigma fun i : ι => Fin (b i))) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => ¬ branchHitLocal S i

/-- The local all-but-one condition at one exterior major vertex. -/
def allButOneLocal
    {ι : Type*} [Fintype ι] {b : ι -> Nat}
    (S : Finset (Sigma fun i : ι => Fin (b i))) : Prop :=
  (missedBranchesLocal (b := b) S).card ≤ 1

noncomputable instance allButOneLocal.decidablePred
    {ι : Type*} [Fintype ι] {b : ι -> Nat} :
    DecidablePred (fun S : Finset (Sigma fun i : ι => Fin (b i)) =>
      allButOneLocal (b := b) S) := by
  classical
  infer_instance

@[simp]
theorem mem_missedBranchesLocal
    {ι : Type*} [Fintype ι] {b : ι -> Nat}
    {S : Finset (Sigma fun i : ι => Fin (b i))} {i : ι} :
    i ∈ missedBranchesLocal (b := b) S ↔ ¬ branchHitLocal S i := by
  classical
  simp [missedBranchesLocal]

/-- Embedding from vertices over a subfamily of branch indices into the full
branch vertex type. -/
def subtypeBranchEmbedding
    {ι : Type*} {b : ι -> Nat} (s : Finset ι) :
    (Sigma fun i : {i // i ∈ s} => Fin (b i)) ↪
      Sigma fun i : ι => Fin (b i) :=
  Function.Embedding.sigmaMap
    (⟨Subtype.val, Subtype.val_injective⟩ : {i // i ∈ s} ↪ ι)
    (fun _ => Function.Embedding.refl _)

/-- Regard a subset over a subfamily of branches as a subset of all branch
vertices. -/
noncomputable def subtypeBranchSubset
    {ι : Type*} {b : ι -> Nat} (s : Finset ι)
    (S : Finset (Sigma fun i : {i // i ∈ s} => Fin (b i))) :
    Finset (Sigma fun i : ι => Fin (b i)) :=
  S.map (subtypeBranchEmbedding (b := b) s)

/-- Restrict a full branch subset to a subfamily of branch indices. -/
noncomputable def restrictBranchSubset
    {ι : Type*} {b : ι -> Nat} [∀ i, Fintype (Fin (b i))]
    (s : Finset ι) (S : Finset (Sigma fun i : ι => Fin (b i))) :
    Finset (Sigma fun i : {i // i ∈ s} => Fin (b i)) := by
  classical
  exact Finset.univ.filter fun x =>
    (⟨x.1, x.2⟩ : Sigma fun i : ι => Fin (b i)) ∈ S

@[simp]
theorem mem_subtypeBranchSubset
    {ι : Type*} {b : ι -> Nat} {s : Finset ι}
    {S : Finset (Sigma fun i : {i // i ∈ s} => Fin (b i))}
    {x : Sigma fun i : ι => Fin (b i)} :
    x ∈ subtypeBranchSubset (b := b) s S ↔
      ∃ h : x.1 ∈ s, (⟨⟨x.1, h⟩, x.2⟩ :
        Sigma fun i : {i // i ∈ s} => Fin (b i)) ∈ S := by
  classical
  cases x with
  | mk i x =>
      constructor
      · intro h
        rcases Finset.mem_map.mp h with ⟨y, hyS, hy⟩
        cases y with
        | mk j y =>
            cases hy
            exact ⟨j.2, hyS⟩
      · rintro ⟨hi, hxS⟩
        exact Finset.mem_map.mpr
          ⟨⟨⟨i, hi⟩, x⟩, hxS, rfl⟩

@[simp]
theorem mem_restrictBranchSubset
    {ι : Type*} {b : ι -> Nat} [∀ i, Fintype (Fin (b i))]
    {s : Finset ι} {S : Finset (Sigma fun i : ι => Fin (b i))}
    {x : Sigma fun i : {i // i ∈ s} => Fin (b i)} :
    x ∈ restrictBranchSubset (b := b) s S ↔
      (⟨x.1, x.2⟩ : Sigma fun i : ι => Fin (b i)) ∈ S := by
  classical
  simp [restrictBranchSubset]

@[simp]
theorem restrictBranchSubset_subtypeBranchSubset
    {ι : Type*} {b : ι -> Nat} [∀ i, Fintype (Fin (b i))]
    (s : Finset ι)
    (S : Finset (Sigma fun i : {i // i ∈ s} => Fin (b i))) :
    restrictBranchSubset (b := b) s (subtypeBranchSubset (b := b) s S) = S := by
  classical
  ext x
  constructor
  · intro hx
    rcases mem_subtypeBranchSubset.mp (mem_restrictBranchSubset.mp hx) with
      ⟨_hi, hxS⟩
    simpa using hxS
  · intro hx
    exact mem_restrictBranchSubset.mpr
      (mem_subtypeBranchSubset.mpr ⟨x.1.2, by simpa using hx⟩)

theorem subtypeBranchSubset_restrictBranchSubset
    {ι : Type*} {b : ι -> Nat} [∀ i, Fintype (Fin (b i))]
    {s : Finset ι} {S : Finset (Sigma fun i : ι => Fin (b i))}
    (hS : ∀ x ∈ S, x.1 ∈ s) :
    subtypeBranchSubset (b := b) s
      (restrictBranchSubset (b := b) s S) = S := by
  classical
  ext x
  constructor
  · intro hx
    rcases mem_subtypeBranchSubset.mp hx with ⟨_hi, hxrest⟩
    exact mem_restrictBranchSubset.mp hxrest
  · intro hx
    exact mem_subtypeBranchSubset.mpr
      ⟨hS x hx, mem_restrictBranchSubset.mpr hx⟩

theorem missedBranchesLocal_subtypeBranchSubset_of_hitAll
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι -> Nat}
    (missed : Finset ι)
    (S : Finset
      (Sigma fun i : {i // i ∈ (Finset.univ : Finset ι) \ missed} => Fin (b i)))
    (hS : hitAllBranches
      (b := fun i : {i // i ∈ (Finset.univ : Finset ι) \ missed} => b i) S) :
    missedBranchesLocal (b := b)
        (subtypeBranchSubset (b := b) ((Finset.univ : Finset ι) \ missed) S) =
      missed := by
  classical
  ext i
  constructor
  · intro hiMissedLocal
    by_cases hi : i ∈ missed
    · exact hi
    · exfalso
      have hicomp : i ∈ (Finset.univ : Finset ι) \ missed := by
        simp [hi]
      rcases hS ⟨i, hicomp⟩ with ⟨x, hx⟩
      exact (mem_missedBranchesLocal.mp hiMissedLocal)
        ⟨x, mem_subtypeBranchSubset.mpr ⟨hicomp, hx⟩⟩
  · intro hiMissed
    rw [mem_missedBranchesLocal]
    intro hhit
    rcases hhit with ⟨x, hx⟩
    rcases mem_subtypeBranchSubset.mp hx with ⟨hicomp, _hxS⟩
    exact (Finset.mem_sdiff.mp hicomp).2 hiMissed

theorem branch_subset_mem_complement_missed
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι -> Nat}
    {S : Finset (Sigma fun i : ι => Fin (b i))}
    {x : Sigma fun i : ι => Fin (b i)} (hx : x ∈ S) :
    x.1 ∈ (Finset.univ : Finset ι) \ missedBranchesLocal (b := b) S := by
  classical
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  intro hxMissed
  exact (mem_missedBranchesLocal.mp hxMissed) ⟨x.2, hx⟩

noncomputable instance hitAllBranches.decidablePred
    {ι : Type*} {b : ι -> Nat} :
    DecidablePred (fun S : Finset (Sigma fun i : ι => Fin (b i)) =>
      hitAllBranches (b := b) S) := by
  classical
  infer_instance

/-- Product of nonempty-choice branch factors over a specified branch index set. -/
noncomputable def branchProdOn
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι -> Nat) :
    Polynomial Int :=
  Finset.prod s fun i => branchPoly (b i)

/-- Product of branch factors is the generating function for subsets that hit
every branch. -/
theorem branchProdOn_univ_eq_hitAllBranchesPolynomial
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι -> Nat) :
    branchProdOn (Finset.univ : Finset ι) b =
      Finset.sum
        (((Finset.univ : Finset (Sigma fun i : ι => Fin (b i))).powerset).filter
          (fun S => hitAllBranches (b := b) S))
        fun S => (X : Polynomial Int) ^ S.card := by
  classical
  unfold branchProdOn
  simp_rw [branchPoly_eq_resolvingPolynomial_nonempty, resolvingPolynomial]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_bij'
    (fun T _hT => sigmaBranchSubset T)
    (fun S _hS => fun i => branchFiberSubset S i)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter]
    constructor
    · simp
    · intro i
      have hTi := (Fintype.mem_piFinset.mp hT i)
      rcases (Finset.mem_filter.mp hTi).2 with ⟨x, hx⟩
      exact ⟨x, by simp [sigmaBranchSubset, hx]⟩
  · intro S hS
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_filter]
    constructor
    · simp
    · have hhit : hitAllBranches (b := b) S := (Finset.mem_filter.mp hS).2
      rcases hhit i with ⟨x, hx⟩
      exact ⟨x, by simp [branchFiberSubset, hx]⟩
  · intro T _hT
    funext i
    simp
  · intro S _hS
    simp
  · intro T _hT
    have hcard :
        (sigmaBranchSubset T).card = Finset.sum Finset.univ fun i => (T i).card := by
      simp [sigmaBranchSubset]
    rw [hcard]
    exact (Finset.prod_pow_eq_pow_sum Finset.univ
      (fun i => (T i).card) (X : Polynomial Int))

/-- Version of `branchProdOn_univ_eq_hitAllBranchesPolynomial` for any chosen
set of branch indices. -/
theorem branchProdOn_eq_hitAllBranchesPolynomial_on
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι -> Nat) :
    branchProdOn s b =
      Finset.sum
        (((Finset.univ :
            Finset (Sigma fun i : {i // i ∈ s} => Fin (b i))).powerset).filter
          (fun S => hitAllBranches (b := fun i : {i // i ∈ s} => b i) S))
        fun S => (X : Polynomial Int) ^ S.card := by
  classical
  have h :=
    (branchProdOn_univ_eq_hitAllBranchesPolynomial
      (fun i : {i // i ∈ s} => b i))
  have h' :
      (Finset.prod s.attach fun i => branchPoly (b i)) =
        Finset.sum
          (((Finset.univ :
              Finset (Sigma fun i : {i // i ∈ s} => Fin (b i))).powerset).filter
            (fun S => hitAllBranches (b := fun i : {i // i ∈ s} => b i) S))
          fun S => (X : Polynomial Int) ^ S.card := by
    simpa [branchProdOn] using h
  rw [branchProdOn]
  exact (Finset.prod_attach s (fun i => branchPoly (b i))).symm.trans h'

/-- Local factor over a specified branch index set. -/
noncomputable def localTreeFactorOn
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι -> Nat) :
    Polynomial Int :=
  branchProdOn s b +
    Finset.sum s fun j => branchProdOn (s.erase j) b

/-- Allowed missed-branch patterns: miss no branch, or miss exactly one branch. -/
def missedBranchPatternsOn {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    Finset (Finset ι) :=
  {∅} ∪ s.image fun i => ({i} : Finset ι)

/-- The local factor is equivalently a sum over missed-branch patterns of size
zero or one. -/
theorem localTreeFactorOn_eq_missedBranchPatternsOn
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι -> Nat) :
    localTreeFactorOn s b =
      Finset.sum (missedBranchPatternsOn s) fun missed =>
        branchProdOn (s \ missed) b := by
  classical
  unfold localTreeFactorOn missedBranchPatternsOn branchProdOn
  rw [Finset.sum_union]
  · simp only [Finset.sum_singleton, Finset.sdiff_empty]
    congr 1
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sdiff_singleton_eq_erase]
    · intro a _ha b _hb h
      simpa using h
  · rw [Finset.disjoint_left]
    intro missed hmissed hempty
    rcases Finset.mem_image.mp hempty with ⟨i, _hi, rfl⟩
    simp at hmissed

/-- Membership in `missedBranchPatternsOn`: the missed set is empty or a
singleton coming from the branch index set. -/
theorem mem_missedBranchPatternsOn_iff
    {ι : Type*} [DecidableEq ι] {s missed : Finset ι} :
    missed ∈ missedBranchPatternsOn s ↔
      missed = ∅ ∨ ∃ i ∈ s, missed = {i} := by
  constructor
  · intro h
    rw [missedBranchPatternsOn, Finset.mem_union] at h
    rcases h with h | h
    · left
      simpa using h
    · rcases Finset.mem_image.mp h with ⟨i, hi, hmissed⟩
      right
      exact ⟨i, hi, hmissed.symm⟩
  · intro h
    rw [missedBranchPatternsOn, Finset.mem_union]
    rcases h with rfl | ⟨i, hi, rfl⟩
    · left
      simp
    · right
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

/-- On subsets of `s`, the allowed missed-branch patterns are exactly the sets
of cardinality at most one. -/
theorem mem_missedBranchPatternsOn_iff_card_le_one
    {ι : Type*} [DecidableEq ι] {s missed : Finset ι}
    (hsub : missed ⊆ s) :
    missed ∈ missedBranchPatternsOn s ↔ missed.card ≤ 1 := by
  constructor
  · intro h
    rcases (mem_missedBranchPatternsOn_iff.mp h) with rfl | ⟨i, _hi, rfl⟩ <;> simp
  · intro hcard
    by_cases hzero : missed.card = 0
    · exact mem_missedBranchPatternsOn_iff.mpr
        (Or.inl (Finset.card_eq_zero.mp hzero))
    · have hpos : 0 < missed.card := Nat.pos_of_ne_zero hzero
      have hcard_one : missed.card = 1 :=
        Nat.le_antisymm hcard (Nat.succ_le_of_lt hpos)
      rcases Finset.card_eq_one.mp hcard_one with ⟨i, hi⟩
      exact mem_missedBranchPatternsOn_iff.mpr
        (Or.inr ⟨i, hsub (by simp [hi]), hi⟩)

theorem allButOneLocal_iff_missedPatterns
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι -> Nat}
    (S : Finset (Sigma fun i : ι => Fin (b i))) :
    allButOneLocal (b := b) S ↔
      missedBranchesLocal (b := b) S ∈
        missedBranchPatternsOn (Finset.univ : Finset ι) := by
  unfold allButOneLocal
  rw [mem_missedBranchPatternsOn_iff_card_le_one]
  intro i _hi
  simp

/-- The local factor at one exterior major vertex.

The first product is the case where every terminal branch is met.  The sum over
`j` is the case where exactly the branch `j` is missed. -/
noncomputable def localTreeFactor
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι -> Nat) :
    Polynomial Int :=
  localTreeFactorOn Finset.univ b

/-- `localTreeFactor` is the missed-pattern form over all terminal branches. -/
theorem localTreeFactor_eq_missedBranchPatterns
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι -> Nat) :
    localTreeFactor b =
      Finset.sum (missedBranchPatternsOn (Finset.univ : Finset ι)) fun missed =>
        branchProdOn ((Finset.univ : Finset ι) \ missed) b := by
  exact localTreeFactorOn_eq_missedBranchPatternsOn Finset.univ b

/-- Local all-but-one factor as an explicit generating function: first choose
the missed-branch pattern, then choose a nonempty subset in every remaining
branch. -/
theorem localTreeFactor_eq_missedPatternHitPolynomial
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι -> Nat) :
    localTreeFactor b =
      Finset.sum (missedBranchPatternsOn (Finset.univ : Finset ι)) fun missed =>
        Finset.sum
          (((Finset.univ :
              Finset (Sigma fun i : {i // i ∈ (Finset.univ : Finset ι) \ missed} =>
                Fin (b i))).powerset).filter
            (fun S =>
              hitAllBranches
                (b := fun i : {i // i ∈ (Finset.univ : Finset ι) \ missed} => b i)
                S))
          fun S => (X : Polynomial Int) ^ S.card := by
  rw [localTreeFactor_eq_missedBranchPatterns]
  apply Finset.sum_congr rfl
  intro missed _hmissed
  exact branchProdOn_eq_hitAllBranchesPolynomial_on
    ((Finset.univ : Finset ι) \ missed) b

/-- Local branch subsets that miss at most one branch. -/
noncomputable def localAllowedSubsets
    {ι : Type*} [Fintype ι] (b : ι -> Nat) :
    Finset (Finset (Sigma fun i : ι => Fin (b i))) := by
  classical
  exact ((Finset.univ : Finset (Sigma fun i : ι => Fin (b i))).powerset).filter
    fun S => allButOneLocal (b := b) S

@[simp]
theorem mem_localAllowedSubsets
    {ι : Type*} [Fintype ι] {b : ι -> Nat}
    {S : Finset (Sigma fun i : ι => Fin (b i))} :
    S ∈ localAllowedSubsets b ↔ allButOneLocal (b := b) S := by
  classical
  simp [localAllowedSubsets]

/-- Local all-but-one factor as the generating function of all branch subsets
that miss at most one branch. -/
theorem localTreeFactor_eq_allButOneLocalPolynomial
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι -> Nat) :
    localTreeFactor b =
      Finset.sum (localAllowedSubsets b)
        fun S => (X : Polynomial Int) ^ S.card := by
  classical
  unfold localAllowedSubsets
  rw [localTreeFactor_eq_missedPatternHitPolynomial]
  rw [← Finset.sum_sigma
    (s := missedBranchPatternsOn (Finset.univ : Finset ι))
    (t := fun missed =>
      (((Finset.univ :
          Finset (Sigma fun i : {i // i ∈ (Finset.univ : Finset ι) \ missed} =>
            Fin (b i))).powerset).filter
        (fun S =>
          hitAllBranches
            (b := fun i : {i // i ∈ (Finset.univ : Finset ι) \ missed} => b i)
            S)))
    (f := fun x => (X : Polynomial Int) ^ x.2.card)]
  refine Finset.sum_bij'
    (fun x _hx =>
      subtypeBranchSubset (b := b) ((Finset.univ : Finset ι) \ x.1) x.2)
    (fun S _hS =>
      ⟨missedBranchesLocal (b := b) S,
        restrictBranchSubset (b := b)
          ((Finset.univ : Finset ι) \ missedBranchesLocal (b := b) S) S⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hxmissed, hxS⟩
    rcases Finset.mem_filter.mp hxS with ⟨_hxpow, hxhit⟩
    rw [Finset.mem_filter]
    constructor
    · simp
    · rw [allButOneLocal_iff_missedPatterns]
      simpa [missedBranchesLocal_subtypeBranchSubset_of_hitAll
        (b := b) x.1 x.2 hxhit] using hxmissed
  · intro S hS
    rw [Finset.mem_sigma]
    constructor
    · rw [← allButOneLocal_iff_missedPatterns]
      exact (Finset.mem_filter.mp hS).2
    · rw [Finset.mem_filter]
      constructor
      · simp
      · intro i
        have hinot : i.1 ∉ missedBranchesLocal (b := b) S := by
          exact (Finset.mem_sdiff.mp i.2).2
        have hhit : branchHitLocal S i.1 := by
          by_contra hmiss
          exact hinot (mem_missedBranchesLocal.mpr hmiss)
        rcases hhit with ⟨x, hx⟩
        exact ⟨x, mem_restrictBranchSubset.mpr hx⟩
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨_hxmissed, hxS⟩
    rcases Finset.mem_filter.mp hxS with ⟨_hxpow, hxhit⟩
    cases x with
    | mk missed S =>
        have hmiss :
            missedBranchesLocal (b := b)
              (subtypeBranchSubset (b := b)
                ((Finset.univ : Finset ι) \ missed) S) = missed :=
          missedBranchesLocal_subtypeBranchSubset_of_hitAll
            (b := b) missed S hxhit
        rw [hmiss]
        simp
  · intro S hS
    exact subtypeBranchSubset_restrictBranchSubset
      (b := b) (S := S) (s := (Finset.univ : Finset ι) \
        missedBranchesLocal (b := b) S)
      (fun x hx => branch_subset_mem_complement_missed (b := b) hx)
  · intro x hx
    simp [subtypeBranchSubset]

/-- Abstract vertex type for the standard tree counting theorem: `Fin c` free
vertices plus, for each exterior major vertex `m` and terminal branch `i`,
`b m i` vertices on that branch. -/
abbrev StandardTreeVertex
    {M : Type*} (Branch : M -> Type*) (c : Nat)
    (b : ∀ m, Branch m -> Nat) : Type _ :=
  Fin c ⊕ Sigma fun m : M => Sigma fun i : Branch m => Fin (b m i)

/-- The vertex represented by a position on a terminal branch. -/
def branchVertex
    {M : Type*} {Branch : M -> Type*} {c : Nat}
    {b : ∀ m, Branch m -> Nat}
    (m : M) (i : Branch m) (x : Fin (b m i)) :
    StandardTreeVertex Branch c b :=
  Sum.inr ⟨m, ⟨i, x⟩⟩

/-- A chosen vertex set hits a terminal branch if it contains at least one
vertex from that branch.  This is the branch-marking condition counted by
`branchPoly`: it is not a leaf-only condition. -/
def branchHit
    {M : Type*} {Branch : M -> Type*} {c : Nat}
    {b : ∀ m, Branch m -> Nat}
    (S : Finset (StandardTreeVertex Branch c b)) (m : M) (i : Branch m) :
    Prop :=
  ∃ x : Fin (b m i), branchVertex (c := c) (b := b) m i x ∈ S

/-- Embedding of the free vertices into the abstract standard tree vertex type. -/
def freeEmbedding
    {M : Type*} {Branch : M -> Type*} {c : Nat}
    {b : ∀ m, Branch m -> Nat} :
    Fin c ↪ StandardTreeVertex Branch c b where
  toFun := Sum.inl
  inj' := by
    intro x y h
    injection h

/-- Embedding of all branch vertices into the abstract standard tree vertex type. -/
def branchSigmaEmbedding
    {M : Type*} {Branch : M -> Type*} {c : Nat}
    {b : ∀ m, Branch m -> Nat} :
    (Sigma fun m : M => Sigma fun i : Branch m => Fin (b m i)) ↪
      StandardTreeVertex Branch c b where
  toFun := Sum.inr
  inj' := by
    intro x y h
    injection h

/-- Reassemble a standard-tree subset from its free part and one branch-fiber
subset at each exterior major vertex. -/
noncomputable def standardSubset
    {M : Type*} [Fintype M] [DecidableEq M]
    {Branch : M -> Type*} [∀ m, DecidableEq (Branch m)] {c : Nat}
    {b : ∀ m, Branch m -> Nat}
    (F : Finset (Fin c))
    (T : ∀ m, Finset (Sigma fun i : Branch m => Fin (b m i))) :
    Finset (StandardTreeVertex Branch c b) :=
  F.map freeEmbedding ∪
    (Finset.univ.sigma T).map branchSigmaEmbedding

/-- The free part of a standard-tree subset. -/
noncomputable def standardFreeSubset
    {M : Type*} [DecidableEq M]
    {Branch : M -> Type*} [∀ m, DecidableEq (Branch m)] {c : Nat}
    {b : ∀ m, Branch m -> Nat}
    (S : Finset (StandardTreeVertex Branch c b)) :
    Finset (Fin c) := by
  classical
  exact Finset.univ.filter fun x => (Sum.inl x :
    StandardTreeVertex Branch c b) ∈ S

/-- The branch-fiber part of a standard-tree subset over one exterior major
vertex. -/
noncomputable def standardBranchSubset
    {M : Type*} [DecidableEq M]
    {Branch : M -> Type*} [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)] {c : Nat}
    {b : ∀ m, Branch m -> Nat}
    (S : Finset (StandardTreeVertex Branch c b)) (m : M) :
    Finset (Sigma fun i : Branch m => Fin (b m i)) := by
  classical
  exact Finset.univ.filter fun x => (Sum.inr ⟨m, x⟩ :
    StandardTreeVertex Branch c b) ∈ S

@[simp]
theorem mem_standardFreeSubset
    {M : Type*} [DecidableEq M]
    {Branch : M -> Type*} [∀ m, DecidableEq (Branch m)] {c : Nat}
    {b : ∀ m, Branch m -> Nat}
    {S : Finset (StandardTreeVertex Branch c b)} {x : Fin c} :
    x ∈ standardFreeSubset S ↔
      (Sum.inl x : StandardTreeVertex Branch c b) ∈ S := by
  classical
  simp [standardFreeSubset]

@[simp]
theorem mem_standardBranchSubset
    {M : Type*} [DecidableEq M]
    {Branch : M -> Type*} [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)] {c : Nat}
    {b : ∀ m, Branch m -> Nat}
    {S : Finset (StandardTreeVertex Branch c b)} {m : M}
    {x : Sigma fun i : Branch m => Fin (b m i)} :
    x ∈ standardBranchSubset S m ↔
      (Sum.inr ⟨m, x⟩ : StandardTreeVertex Branch c b) ∈ S := by
  classical
  simp [standardBranchSubset]

@[simp]
theorem standardFreeSubset_standardSubset
    {M : Type*} [Fintype M] [DecidableEq M]
    {Branch : M -> Type*} [∀ m, DecidableEq (Branch m)] {c : Nat}
    {b : ∀ m, Branch m -> Nat}
    (F : Finset (Fin c))
    (T : ∀ m, Finset (Sigma fun i : Branch m => Fin (b m i))) :
    standardFreeSubset (standardSubset (c := c) (b := b) F T) = F := by
  classical
  ext x
  simp [standardSubset, standardFreeSubset, freeEmbedding, branchSigmaEmbedding]

@[simp]
theorem standardBranchSubset_standardSubset
    {M : Type*} [Fintype M] [DecidableEq M]
    {Branch : M -> Type*} [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)] {c : Nat}
    {b : ∀ m, Branch m -> Nat}
    (F : Finset (Fin c))
    (T : ∀ m, Finset (Sigma fun i : Branch m => Fin (b m i))) (m : M) :
    standardBranchSubset (standardSubset (c := c) (b := b) F T) m = T m := by
  classical
  ext x
  simp [standardSubset, standardBranchSubset, freeEmbedding, branchSigmaEmbedding]

@[simp]
theorem standardSubset_standardFreeSubset_standardBranchSubset
    {M : Type*} [Fintype M] [DecidableEq M]
    {Branch : M -> Type*} [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)] {c : Nat}
    {b : ∀ m, Branch m -> Nat}
    (S : Finset (StandardTreeVertex Branch c b)) :
    standardSubset (c := c) (b := b)
      (standardFreeSubset S) (fun m => standardBranchSubset S m) = S := by
  classical
  ext x
  cases x with
  | inl x =>
      simp [standardSubset, standardFreeSubset, standardBranchSubset,
        freeEmbedding, branchSigmaEmbedding]
  | inr x =>
      cases x with
      | mk m x =>
          simp [standardSubset, standardFreeSubset, standardBranchSubset,
            freeEmbedding, branchSigmaEmbedding]

theorem card_standardSubset
    {M : Type*} [Fintype M] [DecidableEq M]
    {Branch : M -> Type*} [∀ m, DecidableEq (Branch m)] {c : Nat}
    {b : ∀ m, Branch m -> Nat}
    (F : Finset (Fin c))
    (T : ∀ m, Finset (Sigma fun i : Branch m => Fin (b m i))) :
    (standardSubset (c := c) (b := b) F T).card =
      F.card + Finset.sum Finset.univ fun m => (T m).card := by
  classical
  unfold standardSubset
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_map, Finset.card_map]
    simp
  · rw [Finset.disjoint_left]
    intro x hxF hxB
    rcases Finset.mem_map.mp hxF with ⟨a, _ha, rfl⟩
    rcases Finset.mem_map.mp hxB with ⟨y, _hy, hy⟩
    cases hy

/-- Terminal branches at `m` missed by a chosen vertex set. -/
noncomputable def missedBranches
    {M : Type*} [DecidableEq M]
    {Branch : M -> Type*} [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)]
    {c : Nat} {b : ∀ m, Branch m -> Nat}
    (S : Finset (StandardTreeVertex Branch c b)) (m : M) :
    Finset (Branch m) := by
  classical
  exact Finset.univ.filter fun i => ¬ branchHit (c := c) (b := b) S m i

@[simp]
theorem missedBranches_eq_missedBranchesLocal_standardBranchSubset
    {M : Type*} [DecidableEq M]
    {Branch : M -> Type*} [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)]
    {c : Nat} {b : ∀ m, Branch m -> Nat}
    (S : Finset (StandardTreeVertex Branch c b)) (m : M) :
    missedBranches (c := c) (b := b) S m =
      missedBranchesLocal (b := b m) (standardBranchSubset (c := c) (b := b) S m) := by
  classical
  ext i
  simp [missedBranches, branchHit, branchHitLocal, branchVertex]

/-- Abstract standard tree resolving family: at every exterior major vertex,
all but at most one terminal branch is hit. -/
def allButOneBranchFamily
    {M : Type*} [DecidableEq M]
    {Branch : M -> Type*} [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)]
    {c : Nat} {b : ∀ m, Branch m -> Nat}
    (S : Finset (StandardTreeVertex Branch c b)) : Prop :=
  ∀ m, (missedBranches (c := c) (b := b) S m).card ≤ 1

noncomputable instance allButOneBranchFamily.decidablePred
    {M : Type*} [DecidableEq M]
    {Branch : M -> Type*} [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)]
    {c : Nat} {b : ∀ m, Branch m -> Nat} :
    DecidablePred (fun S : Finset (StandardTreeVertex Branch c b) =>
      allButOneBranchFamily (c := c) (b := b) S) := by
  classical
  infer_instance

/-- The abstract family is equivalently described by choosing, at each exterior
major vertex, one of the local missed-branch patterns. -/
theorem allButOneBranchFamily_iff_missedPatterns
    {M : Type*} [DecidableEq M]
    {Branch : M -> Type*} [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)]
    {c : Nat} {b : ∀ m, Branch m -> Nat}
    (S : Finset (StandardTreeVertex Branch c b)) :
    allButOneBranchFamily (c := c) (b := b) S ↔
      ∀ m,
        missedBranches (c := c) (b := b) S m ∈
          missedBranchPatternsOn (Finset.univ : Finset (Branch m)) := by
  unfold allButOneBranchFamily
  constructor
  · intro h m
    exact (mem_missedBranchPatternsOn_iff_card_le_one
      (s := (Finset.univ : Finset (Branch m)))
      (missed := missedBranches (c := c) (b := b) S m)
      (by simp)).mpr (h m)
  · intro h m
    exact (mem_missedBranchPatternsOn_iff_card_le_one
      (s := (Finset.univ : Finset (Branch m)))
      (missed := missedBranches (c := c) (b := b) S m)
      (by simp)).mp (h m)

/-- The standard tree resolving polynomial from terminal-branch data.

Here `c` is the number of vertices not lying in a terminal branch of an
exterior major vertex.  For each exterior major vertex `m`, `Branch m` indexes
its terminal branches and `b m i` is the size of branch `i`. -/
noncomputable def standardResolvingPolynomial
    {M : Type*} [Fintype M] [DecidableEq M]
    (Branch : M -> Type*) [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)]
    (c : Nat) (b : ∀ m, Branch m -> Nat) : Polynomial Int :=
  ((1 : Polynomial Int) + X) ^ c *
    Finset.prod Finset.univ fun m => localTreeFactor (b m)

/-- The standard tree product is the generating function for the abstract
all-but-one terminal-branch family. -/
theorem standardResolvingPolynomial_eq_allButOneBranchFamilyPolynomial
    {M : Type*} [Fintype M] [DecidableEq M]
    (Branch : M -> Type*) [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)]
    (c : Nat) (b : ∀ m, Branch m -> Nat) :
    standardResolvingPolynomial Branch c b =
      Finset.sum
        (((Finset.univ : Finset (StandardTreeVertex Branch c b)).powerset).filter
          (fun S => allButOneBranchFamily (c := c) (b := b) S))
        fun S => (X : Polynomial Int) ^ S.card := by
  classical
  unfold standardResolvingPolynomial
  rw [one_add_X_pow_eq_allSubsetPolynomial]
  simp_rw [localTreeFactor_eq_allButOneLocalPolynomial]
  rw [Finset.prod_univ_sum]
  rw [Finset.sum_mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun x _hx => standardSubset (c := c) (b := b) x.1 x.2)
    (fun S _hS =>
      (standardFreeSubset (c := c) (b := b) S,
        fun m => standardBranchSubset (c := c) (b := b) S m))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_product.mp hx with ⟨_hxF, hxT⟩
    rw [Finset.mem_filter]
    constructor
    · simp
    · intro m
      have hxTm : x.2 m ∈ localAllowedSubsets (b m) :=
        Fintype.mem_piFinset.mp hxT m
      have hlocal : allButOneLocal (b := b m) (x.2 m) :=
        mem_localAllowedSubsets.mp hxTm
      simpa [allButOneLocal,
        missedBranches_eq_missedBranchesLocal_standardBranchSubset] using hlocal
  · intro S hS
    rw [Finset.mem_product]
    constructor
    · simp
    · rw [Fintype.mem_piFinset]
      intro m
      rw [mem_localAllowedSubsets]
      have hglobal : allButOneBranchFamily (c := c) (b := b) S :=
        (Finset.mem_filter.mp hS).2
      simpa [allButOneLocal,
        missedBranches_eq_missedBranchesLocal_standardBranchSubset] using hglobal m
  · intro x _hx
    rcases x with ⟨F, T⟩
    simp
  · intro S _hS
    simp
  · intro x _hx
    rcases x with ⟨F, T⟩
    rw [card_standardSubset]
    rw [pow_add]
    congr 1
    exact Finset.prod_pow_eq_pow_sum Finset.univ
      (fun m => (T m).card) (X : Polynomial Int)

/-- The abstract standard tree resolving polynomial is the resolving polynomial
of the abstract all-but-one branch family. -/
theorem resolvingPolynomial_allButOneBranchFamily
    {M : Type*} [Fintype M] [DecidableEq M]
    (Branch : M -> Type*) [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)]
    (c : Nat) (b : ∀ m, Branch m -> Nat) :
    resolvingPolynomial (StandardTreeVertex Branch c b)
        (fun S => allButOneBranchFamily (c := c) (b := b) S) =
      standardResolvingPolynomial Branch c b := by
  classical
  rw [standardResolvingPolynomial_eq_allButOneBranchFamilyPolynomial]
  rfl

/-- Coefficients of the standard tree product count abstract all-but-one
resolving subsets. -/
theorem coeff_standardResolvingPolynomial_allButOneBranchFamily
    {M : Type*} [Fintype M] [DecidableEq M]
    (Branch : M -> Type*) [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)]
    (c : Nat) (b : ∀ m, Branch m -> Nat) (k : Nat) :
    (standardResolvingPolynomial Branch c b).coeff k =
      (resolvingCount (StandardTreeVertex Branch c b)
        (fun S => allButOneBranchFamily (c := c) (b := b) S) k : Int) := by
  rw [← resolvingPolynomial_allButOneBranchFamily Branch c b,
    coeff_resolvingPolynomial]

/-- Global missed-pattern expansion of the standard tree polynomial. -/
theorem standardResolvingPolynomial_eq_missedPatternProduct
    {M : Type*} [Fintype M] [DecidableEq M]
    (Branch : M -> Type*) [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)]
    (c : Nat) (b : ∀ m, Branch m -> Nat) :
    standardResolvingPolynomial Branch c b =
      ((1 : Polynomial Int) + X) ^ c *
        Finset.sum
          (Fintype.piFinset fun m =>
            missedBranchPatternsOn (Finset.univ : Finset (Branch m)))
          (fun missed =>
            Finset.prod Finset.univ fun m =>
              branchProdOn ((Finset.univ : Finset (Branch m)) \ missed m) (b m)) := by
  classical
  unfold standardResolvingPolynomial
  simp_rw [localTreeFactor_eq_missedBranchPatterns]
  rw [Finset.prod_univ_sum]

/-- Coefficient extensionality form of the standard tree resolving-polynomial
formula.

Use this after proving, from the tree resolving-set characterization, that the
displayed tree polynomial has coefficient `resolvingCount V A k` in every
degree `k`. -/
theorem standardResolvingPolynomial_eq_of_coeff
    {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V -> Prop) [DecidablePred A]
    {M : Type*} [Fintype M] [DecidableEq M]
    (Branch : M -> Type*) [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)]
    (c : Nat) (b : ∀ m, Branch m -> Nat)
    (hcoeff : ∀ k,
      (standardResolvingPolynomial Branch c b).coeff k =
        (resolvingCount V A k : Int)) :
    resolvingPolynomial V A = standardResolvingPolynomial Branch c b := by
  ext k
  rw [coeff_resolvingPolynomial]
  exact (hcoeff k).symm

/-- Standard tree resolving polynomial, assuming the usual terminal-branch
characterization/counting statement for the supplied tree data.

For an actual non-path tree, instantiate `A` with the ordinary vertex-resolving
family.  The hypothesis `hcoeff` is the classical tree step: at each exterior
major vertex, a resolving set meets all but at most one terminal branch, and
the free vertices contribute `(1 + X)^c`. -/
theorem standard_tree_resolvingPolynomial
    {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V -> Prop) [DecidablePred A]
    {M : Type*} [Fintype M] [DecidableEq M]
    (Branch : M -> Type*) [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)]
    (c : Nat) (b : ∀ m, Branch m -> Nat)
    (hcoeff : ∀ k,
      (standardResolvingPolynomial Branch c b).coeff k =
        (resolvingCount V A k : Int)) :
    resolvingPolynomial V A = standardResolvingPolynomial Branch c b := by
  exact standardResolvingPolynomial_eq_of_coeff A Branch c b hcoeff

end Tree
end ProbMetricDimProof
