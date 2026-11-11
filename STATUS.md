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
| Extended-distance blockwise criterion, qualified union product, component bounds and strictness, Section 5 | `Graph.ExtendedResolving`, `Graph.DisjointUnion` |
| Without-replacement union slowing factors and component bounds, Section 5 | `Graph.UnionWithoutReplacement` (with actual permutation-space expectations) |
| Union counterexample and quoted numerical evaluations, Section 5 | `Graph.DisjointUnion`, `Graph.UnionExamples` |
| Arbitrary, balanced, and star spider formulas, Corollary 4.16 | `Tree.SpiderCoupons`, `Tree.StarsSpiders`, `Tree.SpiderOrderedExpectation` (including the ordered-prefix product-and-sum formula on an actual tree) |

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

## Scope outside the five completed gaps

All five requested theorem groups are now proved: general extrema and graph
recognition; tree extrema and spider formulas; disjoint unions; the hypercube
comparison; and the integral, subdivision, and cyclic-gap/geodesic-triple
identities. Disconnected graphs use actual extended graph distances, with
infinity between components. The union counterexample, `P3 ⊔ P3`, and
`P6 ⊔ K6` evaluations are separately certified.

Other illustrative numerical examples (including the sampling-order reversal
and the seven-vertex mixed-profile example), the reported exhaustive graph
checks, and cited characterizations not used in the proved results are not
separately certified here.

Conjecture 7.1 (the mixed-cycle minimum) remains open in the manuscript itself;
it is not an existing proof awaiting translation into Lean.

## Validation

`lake build` checks every module. Main result axioms are inspected with
`#print axioms`; they use only `propext`, `Classical.choice`, and `Quot.sound`.
There are no `sorry`, `admit`, or custom axiom declarations in project sources.
