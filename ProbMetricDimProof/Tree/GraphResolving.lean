import ProbMetricDimProof.Tree.StandardResolvingPolynomial
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option linter.unusedSectionVars false
set_option linter.checkUnivs false

/-!
# Graph-facing resolving notions for trees

This file connects the abstract resolving-polynomial API to Mathlib's
`SimpleGraph` API.  The central resolver system is the ordinary graph metric:
a vertex `s` observes an object vertex `v` by the graph distance `G.dist s v`.

The terminal-branch definitions below are phrased directly in graph language;
they are intended as the graph side of the standard tree theorem.  The
polynomial product is indexed by exterior major vertices: major vertices that
have at least one terminal leaf.  The stronger all-major formulation is kept
separately below, since it is a common way to state the resolving-set
characterization.
-/

namespace ProbMetricDimProof
namespace Tree
namespace Graph

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordinary vertex resolving system of a graph, using graph distance. -/
noncomputable def resolverSystem (G : SimpleGraph V) : ResolverSystem V V where
  dist := fun s v => G.dist s v

/-- A standard resolving set in a graph. -/
def Resolving (G : SimpleGraph V) (S : Finset V) : Prop :=
  (resolverSystem G).Resolving S

noncomputable instance resolving.decidablePred (G : SimpleGraph V) :
    DecidablePred (Resolving G) := by
  classical
  infer_instance

theorem resolving_iff (G : SimpleGraph V) (S : Finset V) :
    Resolving G S ↔
      ∀ x y : V, x ≠ y -> ∃ s, s ∈ S ∧ G.dist s x ≠ G.dist s y := by
  rfl

/-- Ordinary graph resolving families are upward closed. -/
theorem resolving_upwardClosed (G : SimpleGraph V) :
    UpwardClosed (Resolving G) :=
  ResolverSystem.resolving_upwardClosed (resolverSystem G)

/-- The standard resolving polynomial of a graph. -/
noncomputable def resolvingPolynomial (G : SimpleGraph V) : Polynomial Int :=
  by
    classical
    exact ProbMetricDimProof.resolvingPolynomial V (Resolving G)

/-- A leaf is a vertex of degree one. -/
def IsLeaf (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  G.degree v = 1

/-- A major vertex is a vertex of degree at least three. -/
def IsMajor (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  3 ≤ G.degree v

/-- `x` lies on a geodesic from `a` to `b`.

For trees this is the same as saying that `x` is on the unique `a`--`b` path. -/
def OnGeodesic (G : SimpleGraph V) (a b x : V) : Prop :=
  G.dist a x + G.dist x b = G.dist a b

/-- A leaf `l` is terminal for a major vertex `m` if `m` is the unique closest
major vertex to `l`.  The strict inequality encodes uniqueness. -/
def IsTerminalLeafFor (G : SimpleGraph V) [DecidableRel G.Adj]
    (m l : V) : Prop :=
  IsLeaf G l ∧ IsMajor G m ∧ m ≠ l ∧
    ∀ m' : V, IsMajor G m' -> m' ≠ m -> G.dist l m < G.dist l m'

/-- An exterior major vertex is a major vertex with at least one terminal leaf. -/
def IsExteriorMajor (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) : Prop :=
  IsMajor G m ∧ ∃ l : V, IsTerminalLeafFor G m l

/-- A vertex on the terminal branch from `m` to `l`.  The major vertex itself is
not counted as part of the branch, but the leaf and internal branch vertices
are. -/
def TerminalBranchVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (m l x : V) : Prop :=
  IsTerminalLeafFor G m l ∧ OnGeodesic G m l x ∧ x ≠ m

/-- A chosen set hits the terminal branch from `m` to `l` when it contains
some vertex on that branch path, excluding `m`; it need not contain the leaf. -/
def HitsTerminalBranch (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (m l : V) : Prop :=
  ∃ x, x ∈ S ∧ TerminalBranchVertex G m l x

/-- Terminal leaves of `m`. -/
noncomputable def terminalLeavesFor (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) : Finset V := by
  classical
  exact Finset.univ.filter fun l => IsTerminalLeafFor G m l

/-- Terminal leaves of `m` whose branches are missed by `S`.  A branch is
missed exactly when `S` contains no vertex on that terminal branch path
excluding the major vertex. -/
noncomputable def missedTerminalLeaves (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (m : V) : Finset V := by
  classical
  exact (terminalLeavesFor G m).filter fun l => ¬ HitsTerminalBranch G S m l

/-- The product-form all-but-one terminal-branch condition for trees, indexed
only by exterior major vertices. -/
def AllButOneTerminalBranches (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Prop :=
  ∀ m, IsExteriorMajor G m -> (missedTerminalLeaves G S m).card ≤ 1

/-- The stronger-looking all-major formulation often used in the metric
dimension literature.  Non-exterior majors have no terminal leaves, so this is
equivalent to `AllButOneTerminalBranches`; the exterior version is the one that
matches the product formula. -/
def AllButOneTerminalBranchesAtAllMajors
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ m, IsMajor G m -> (missedTerminalLeaves G S m).card ≤ 1

@[simp]
theorem mem_terminalLeavesFor (G : SimpleGraph V) [DecidableRel G.Adj]
    {m l : V} :
    l ∈ terminalLeavesFor G m ↔ IsTerminalLeafFor G m l := by
  classical
  simp [terminalLeavesFor]

@[simp]
theorem mem_missedTerminalLeaves (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {m l : V} :
    l ∈ missedTerminalLeaves G S m ↔
      IsTerminalLeafFor G m l ∧ ¬ HitsTerminalBranch G S m l := by
  classical
  simp [missedTerminalLeaves]

/-- The exterior-major and all-major all-but-one formulations agree for the
terminal-leaf definition above. -/
theorem allButOneTerminalBranchesAtAllMajors_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    AllButOneTerminalBranchesAtAllMajors G S ↔
      AllButOneTerminalBranches G S := by
  classical
  constructor
  · intro h m hm
    exact h m hm.1
  · intro h m hmMajor
    by_cases hmExt : IsExteriorMajor G m
    · exact h m hmExt
    · have hempty : missedTerminalLeaves G S m = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro l hl
        have hterm : IsTerminalLeafFor G m l :=
          ((mem_missedTerminalLeaves G).mp hl).1
        exact hmExt ⟨hmMajor, ⟨l, hterm⟩⟩
      rw [hempty]
      simp

/-- The graph-distance resolving polynomial is the abstract resolving
polynomial for `Resolving G`. -/
theorem resolvingPolynomial_eq (G : SimpleGraph V) :
    resolvingPolynomial G =
      ProbMetricDimProof.resolvingPolynomial V (Resolving G) := rfl

/-- Graph-facing standard tree resolving polynomial.

The hypotheses separate the two graph-theoretic ingredients:

* `hmodel` says that the chosen equivalence with the abstract
  `StandardTreeVertex` type carries the exterior-major terminal-branch
  condition to the abstract all-but-one branch family;
* `hchar` is the standard tree characterization of resolving sets in graph
  language.

Under those graph facts, the polynomial identity follows from the fully
formalized abstract counting theorem. -/
theorem resolvingPolynomial_of_terminalBranchModel
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Type*} [Fintype M] [DecidableEq M]
    (Branch : M -> Type*) [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)]
    (c : Nat) (b : ∀ m, Branch m -> Nat)
    (e : V ≃ StandardTreeVertex Branch c b)
    (hmodel : ∀ S : Finset V,
      AllButOneTerminalBranches G S ↔
        allButOneBranchFamily (c := c) (b := b) (S.map e.toEmbedding))
    (hchar : ∀ S : Finset V, Resolving G S ↔ AllButOneTerminalBranches G S) :
    resolvingPolynomial G = standardResolvingPolynomial Branch c b := by
  classical
  rw [resolvingPolynomial_eq]
  exact (ProbMetricDimProof.resolvingPolynomial_equiv e
    (Resolving G)
    (fun S => allButOneBranchFamily (c := c) (b := b) S)
    (fun S => (hchar S).trans (hmodel S))).trans
      (resolvingPolynomial_allButOneBranchFamily Branch c b)

/-- Variant accepting the all-major form of the classical characterization.

The product data still correspond to exterior major vertices; the all-major
condition is converted to the exterior-major condition before applying the
product theorem. -/
theorem resolvingPolynomial_of_terminalBranchModel_allMajors
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Type*} [Fintype M] [DecidableEq M]
    (Branch : M -> Type*) [∀ m, Fintype (Branch m)]
    [∀ m, DecidableEq (Branch m)]
    (c : Nat) (b : ∀ m, Branch m -> Nat)
    (e : V ≃ StandardTreeVertex Branch c b)
    (hmodel : ∀ S : Finset V,
      AllButOneTerminalBranches G S ↔
        allButOneBranchFamily (c := c) (b := b) (S.map e.toEmbedding))
    (hchar : ∀ S : Finset V,
      Resolving G S ↔ AllButOneTerminalBranchesAtAllMajors G S) :
    resolvingPolynomial G = standardResolvingPolynomial Branch c b := by
  classical
  exact resolvingPolynomial_of_terminalBranchModel G Branch c b e hmodel
    (fun S => (hchar S).trans (allButOneTerminalBranchesAtAllMajors_iff G S))

/-- A graph together with exterior-terminal-branch data satisfying the standard
tree resolving-set characterization.  The type `ExteriorMajor` indexes the
exterior major vertices used by the polynomial product; any vertices not lying
on such terminal branches are counted by `freeCount`. -/
structure TerminalBranchModel (G : SimpleGraph V) [DecidableRel G.Adj] where
  ExteriorMajor : Type*
  [exteriorMajorFintype : Fintype ExteriorMajor]
  [exteriorMajorDecidableEq : DecidableEq ExteriorMajor]
  Branch : ExteriorMajor -> Type*
  [branchFintype : ∀ m, Fintype (Branch m)]
  [branchDecidableEq : ∀ m, DecidableEq (Branch m)]
  freeCount : Nat
  branchSize : ∀ m, Branch m -> Nat
  vertexEquiv : V ≃ StandardTreeVertex Branch freeCount branchSize
  allButOne_eq :
    ∀ S : Finset V,
      AllButOneTerminalBranches G S ↔
        allButOneBranchFamily (c := freeCount) (b := branchSize)
          (S.map vertexEquiv.toEmbedding)
  resolving_iff_allButOne :
    ∀ S : Finset V, Resolving G S ↔ AllButOneTerminalBranches G S

attribute [instance] TerminalBranchModel.exteriorMajorFintype
attribute [instance] TerminalBranchModel.exteriorMajorDecidableEq
attribute [instance] TerminalBranchModel.branchFintype
attribute [instance] TerminalBranchModel.branchDecidableEq

/-- Polynomial form of a graph equipped with a terminal-branch model. -/
theorem TerminalBranchModel.resolvingPolynomial_eq
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (model : TerminalBranchModel G) :
    resolvingPolynomial G =
      standardResolvingPolynomial model.Branch model.freeCount model.branchSize := by
  classical
  exact resolvingPolynomial_of_terminalBranchModel G
    model.Branch model.freeCount model.branchSize model.vertexEquiv
    model.allButOne_eq model.resolving_iff_allButOne

end Graph
end Tree
end ProbMetricDimProof
