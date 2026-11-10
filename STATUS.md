# Paper-to-Lean status

The reference manuscript is `../pdim/journal/main.tex` and its included files.
The root Lean module imports every project proof module.

## Completed main results

| Paper result | Lean implementation |
| --- | --- |
| Upward closure, Proposition 2.1 | `PDim.Basic` |
| Co-singleton standard/edge resolution and mixed maximal-neighbor criterion, Lemma 2.3 | `Graph.CoSingleton` |
| General expectation formula, Theorem 3.1 | `PDim.GeneralClosedFormula`, `RecurrenceSolution`, `FiniteSampling`, `HittingTime`, `InfiniteSampling` |
| Mixed dominance, Proposition 3.2, and strict profile comparison, Lemma 6.1 | `PDim.ProfileComparison`, with the general expectation bridge |
| Polynomial coefficient counts, relabeling, decomposition, and harmonic-minus-functional formula, Section 3.2 | `PDim.ResolvingPolynomial`, `PolynomialFormula` |
| Mixed-cycle block criterion, profiles, exact formulas, and limit five, Lemma 4.6 / Theorem 4.7 | `Cycle.MixedResolving`, `ShapeCounts`, `MixedPDim`, `Asymptotics` |
| Full standard non-path tree resolving criterion, Lemma 4.11 | `Tree.StandardCriterion` |
| Equality of standard and edge resolving families for trees of order at least three, Proposition 4.12 | `Tree.EdgeResolving` |
| Actual-tree terminal-branch product and standard/edge closed formulas, Theorem 4.13 | `Tree.CanonicalModel`, `StandardPDim`, `Expectations` |
| Mixed-tree leaf criterion and expectation `n H_ℓ`, Lemma 4.14 / Theorem 4.15 | `Tree.MixedResolving`, `PDim.RequiredCoupons`, `Tree.Expectations` |
| Mixed maximum and maximal-neighbor equality case, Proposition 6.4 | `Graph.CoSingleton`, `PDim.Extremal` |
| Mixed complete-graph formula, mixed part of Proposition 4.4 | `Graph.CoSingleton.mixedPDim_completeGraph` |

The non-path tree hypothesis is represented by existence of a degree-at-least-
three vertex; the criterion also has a wrapper using at least three leaves.
The canonical model is constructed from the graph, not assumed as a theorem
hypothesis. Standard/edge tree expectations and the mixed-tree expectation
are also stated as integrals of actual first hitting times on the infinite
i.i.d. sample space.

## Remaining paper results

| Paper result | Gap |
| --- | --- |
| Automorphism obstruction, Lemma 2.2 | No general graph-automorphism distance-code theorem yet. |
| Integral representation in Section 3.2 | The polynomial integral over `[0, ∞)` is not formalized; the finite coefficient functional is proved. |
| Sampling without replacement, Proposition 3.3 | No permutation sampling model or its profile formula yet; the finite functional and its comparisons exist. |
| Variance and examples, Proposition 3.5 / Corollary 3.6 | No second-moment or variance theorem yet. |
| Subdivision lemma, Lemma 4.1 | General subdivision distance identities are not formalized. |
| Path formulas, Propositions 4.2–4.3 | Dedicated path graph profiles/expectations are not instantiated. The general mixed-tree formula supplies the mixed result once its two-leaf specialization is proved. |
| Complete graphs, standard/edge part of Proposition 4.4 | Standard/edge resolving profiles and harmonic formulas are not formalized. The mixed part is proved. |
| Standard/edge cycles, Proposition 4.5 | Their full resolving-set classifications and profile evaluations are not formalized. Mixed cycles are proved. |
| Complete bipartite/multipartite graphs, Theorems 4.8–4.10 | Family characterizations and profiles are not formalized. |
| Stars and spiders, Corollary 4.16 | Specialized graph constructions and evaluations of the general tree formulas are not formalized. |
| Disjoint unions, Lemma 5.1 through Theorem 5.5 | Infinity-valued cross-component distances, the qualified product rule, bounds, and examples are not formalized. |
| Standard/edge extrema, Theorem 6.2 / Proposition 6.3 | Graph-specific lower bounds and equality characterizations are not formalized. |
| Mixed low levels, Proposition 6.5 | General resolving-pair classification and low-level counts are not formalized. |
| Tree extrema, Theorem 6.7 | The extremal profile comparisons and path/star equality characterizations are not formalized. |
| Hypercube profile comparison, Proposition 7.2 | The equalizer classification and its counting proof are not formalized. |

The numerical examples, order reversals, and reported exhaustive graph checks
are not separately certified in Lean.

Conjecture 7.1 (the mixed-cycle minimum) remains open in the manuscript itself;
it is not an existing proof awaiting translation into Lean.

## Validation

`lake build` checks every module. Main result axioms are inspected with
`#print axioms`; they use only `propext`, `Classical.choice`, and `Quot.sound`.
There are no `sorry`, `admit`, or custom axiom declarations in project sources.
