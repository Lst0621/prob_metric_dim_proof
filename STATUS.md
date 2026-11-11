# Paper-to-Lean status

The reference manuscript is `../pdim/journal/main.tex` and its included files.
The root Lean module imports every project proof module.

## Completed main results

| Paper result | Lean implementation |
| --- | --- |
| Upward closure, Proposition 2.1 | `PDim.Basic` |
| Automorphism obstruction, Lemma 2.2 | `Graph.Automorphism` |
| Co-singleton standard/edge resolution and mixed maximal-neighbor criterion, Lemma 2.3 | `Graph.CoSingleton` |
| General expectation formula, Theorem 3.1 | `PDim.GeneralClosedFormula`, `RecurrenceSolution`, `FiniteSampling`, `HittingTime`, `InfiniteSampling` |
| Subset-lattice absorbing matrix, power convergence, and fundamental matrix, Section 2.3 | `PDim.MarkovMatrix`, `PDim.MarkovLaw` (matrix entries equal actual state probabilities) |
| Sampling without replacement, Proposition 3.3 | `PDim.WithoutReplacement` (uniform permutations and actual first hitting times) |
| Second moments and variance, Proposition 3.5 | `PDim.SecondMoment` (actual infinite-sampling moments and variance) |
| Standard/edge variance examples for paths, complete graphs, and odd/even cycles, Corollary 3.6 | `Graph.Variance` (actual graph-distance stopping times) |
| Mixed dominance, Proposition 3.2, and strict profile comparison, Lemma 6.1 | `PDim.ProfileComparison`, with the general expectation bridge |
| Polynomial coefficient counts, relabeling, decomposition, and harmonic-minus-functional formula, Section 3.2 | `PDim.ResolvingPolynomial`, `PolynomialFormula` |
| Standard/edge and mixed path profiles and formulas, Propositions 4.2–4.3 | `Graph.Path` |
| Complete-graph standard/edge and mixed profiles and formulas, Proposition 4.4 | `Graph.Complete`, `Graph.CoSingleton` |
| Standard/edge cycle families, profiles, and formulas, Proposition 4.5 | `Cycle.StandardResolving`, `Cycle.GraphModel` |
| Complete bipartite standard/edge/mixed families and formulas, bipartite part of Theorem 4.8 and Theorem 4.9 | `Graph.Bipartite` |
| General multipartite standard families, polynomial product, elementary-symmetric formula, and edge/mixed threshold formulas, Theorems 4.8 and 4.10 | `Graph.Multipartite` (including actual hitting-time expectations) |
| Mixed-cycle block criterion, profiles, exact formulas, and limit five, block form of Lemma 4.6 / Theorem 4.7 | `Cycle.MixedResolving`, `ShapeCounts`, `MixedPDim`, `Asymptotics`, `GraphModel` |
| Full standard non-path tree resolving criterion, Lemma 4.11 | `Tree.StandardCriterion` |
| Equality of standard and edge resolving families for trees of order at least three, Proposition 4.12 | `Tree.EdgeResolving` |
| Actual-tree terminal-branch product and standard/edge closed formulas, Theorem 4.13 | `Tree.CanonicalModel`, `StandardPDim`, `Expectations` |
| Mixed-tree leaf criterion and expectation `n H_ℓ`, Lemma 4.14 / Theorem 4.15 | `Tree.MixedResolving`, `PDim.RequiredCoupons`, `Tree.Expectations` |
| Mixed maximum and maximal-neighbor equality case, Proposition 6.4 | `Graph.CoSingleton`, `PDim.Extremal` |

The non-path tree hypothesis is represented by existence of a degree-at-least-
three vertex; the criterion also has a wrapper using at least three leaves.
The canonical model is constructed from the graph, not assumed as a theorem
hypothesis. Standard/edge tree expectations and the mixed-tree expectation
are also stated as integrals of actual first hitting times on the infinite
i.i.d. sample space.

The cycle coordinate distances are proved equal to shortest-path distances
in Mathlib's `cycleGraph`, and its unordered edges are enumerated bijectively
by the clockwise indices used in the calculations. Standard, edge, and mixed
cycle families and formulas therefore also apply to the actual graph model.

## Remaining paper results

| Paper result | Gap |
| --- | --- |
| Integral representation in Section 3.2 | The polynomial integral over `[0, ∞)` is not formalized; the finite coefficient functional is proved. |
| Subdivision lemma, Lemma 4.1 | General subdivision distance identities are not formalized. |
| Cyclic gaps/geodesic triples, geometric form of Lemma 4.6 | The equivalent block criterion is proved and used for all mixed-cycle formulas; the paper's explicit gap/triple equivalences are not separately formalized. |
| Stars and spiders, Corollary 4.16 | Specialized graph constructions and evaluations of the general tree formulas are not formalized. |
| Disjoint unions, Lemma 5.1 through Theorem 5.5 | Infinity-valued cross-component distances, the qualified product rule, bounds, and examples are not formalized. |
| Standard/edge extrema, Theorem 6.2 / Proposition 6.3 | Graph-specific lower bounds and equality characterizations are not formalized. |
| Mixed low levels, Proposition 6.5 | General resolving-pair classification and low-level counts are not formalized. |
| Tree extrema, Theorem 6.7 | The extremal profile comparisons and path/star equality characterizations are not formalized. |
| Hypercube profile comparison, Proposition 7.2 | The equalizer classification and its counting proof are not formalized. |

For the extremal results, the main missing dependency is graph recognition:
singleton standard/edge resolving sets and mixed resolving pairs force the
graph to be a path. Tree extrema also need the leaf bounds with their equality
cases and the co-two-set branch counts. Disjoint unions first need an
extended-distance observation system, since the current graph-facing natural
distance is intended for connected graphs.

The numerical examples, order reversals, and reported exhaustive graph checks
are not separately certified in Lean.

Conjecture 7.1 (the mixed-cycle minimum) remains open in the manuscript itself;
it is not an existing proof awaiting translation into Lean.

## Validation

`lake build` checks every module. Main result axioms are inspected with
`#print axioms`; they use only `propext`, `Classical.choice`, and `Quot.sound`.
There are no `sorry`, `admit`, or custom axiom declarations in project sources.
