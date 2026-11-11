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
| Path recognition from standard/edge singletons and mixed pairs | `Graph.PathRecognition`, with isomorphism/profile transport in `Graph.Isomorphism` |
| Standard and edge general extrema and equality cases, Theorem 6.2 / Proposition 6.3 | `Graph.Extremal` |
| Mixed low-level profiles, Proposition 6.5 | `Graph.Extremal` |
| Tree extrema and path/star equality cases, Theorem 6.7 | `Tree.Extremal`, `Tree.AlmostAllCoupons` |
| Hypercube equalizers, exact half-order count, and profile crossing, Proposition 7.2 | `Hypercube.GraphModel`, `Affine`, `Words`, `Shapes`, `MixedResolving`, `Triples`, `Comparison` |
| Subdivision distance identities and edge-resolution reduction, Lemma 4.1 | `Graph.Subdivision` |
| Polynomial integral representation and convergence, Section 3.2 | `PDim.PolynomialIntegral` |
| Cyclic-gap, minimal span, and geodesic-triple formulations, Lemma 4.6 | `Cycle.GeodesicGaps` (including actual `cycleGraph` statements) |
| Extended-distance blockwise criterion, qualified union product, with-replacement component bounds and strictness, Section 5 | `Graph.ExtendedResolving`, `Graph.DisjointUnion` |
| Balanced spiders, stars, and arbitrary spider polynomial, Corollary 4.16 | `Tree.SpiderCoupons`, `Tree.StarsSpiders` |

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
| Unbalanced spider ordered-tuple formula, Corollary 4.16(i) | The actual spider family, its polynomial, and balanced/star evaluations are proved; the weighted ordered-leg sum is being added. |
| Without-replacement union scaling and final numerical example, Section 5 | The general union theorems, strict bounds, isolated-vertex factor and counterexample are proved; the without-replacement slowing factors and `P6 ⊔ K6` evaluation are being added. |

The graph recognition, tree leaf bounds/equality cases, and exact co-two-set
counts needed for the extrema are proved. Disconnected graphs use actual
extended graph distances, with infinity between components.

The numerical examples, order reversals, and reported exhaustive graph checks
are not separately certified in Lean.

Conjecture 7.1 (the mixed-cycle minimum) remains open in the manuscript itself;
it is not an existing proof awaiting translation into Lean.

## Validation

`lake build` checks every module. Main result axioms are inspected with
`#print axioms`; they use only `propext`, `Classical.choice`, and `Quot.sound`.
There are no `sorry`, `admit`, or custom axiom declarations in project sources.
