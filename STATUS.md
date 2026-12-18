# Paper-to-Lean status

The reference manuscript is `../pdim/journal/main.tex` and its included files.
The root Lean module imports every project proof module. This page maps the
manuscript's results to their Lean statements and records alternate proofs
where available. Some classical dimension results are stated as equivalent
resolving-set criteria. The coverage notes also track accompanying examples
and unnumbered consequences.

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
| Standard/edge cycle families, profiles, and formulas, Proposition 4.5 | `Cycle.StandardResolving`, `Cycle.Expectations` |
| Complete bipartite standard/edge/mixed families and formulas, bipartite part of Theorem 4.8 and Theorem 4.9 | `Graph.Bipartite` |
| General multipartite standard families, polynomial product, elementary-symmetric formula, and edge/mixed threshold formulas, Theorems 4.8 and 4.10 | `Graph.Multipartite` (including actual hitting-time expectations) |
| Mixed-cycle block criterion, profiles, exact formulas, and limit five, block form of Lemma 4.6 / Theorem 4.7 | `Cycle.GraphBridge`, `MixedResolving`, `ShapeCounts`, `MixedPDim`, `Asymptotics`, `Expectations` |
| Uniform mixed-cycle upper bound `11/2` in Example 6.6 | `Cycle.Bounds` (all orders at least three, actual cycle graphs and i.i.d. expected hitting times; even cycles have value strictly below five) |
| Independent span-state Markov proof of Theorem 4.7, with exact transition counts and actual quotient-chain probabilities | `Cycle.SpanGeometry`, `SpanTransitions`, `SpanTransitionCounts`, `OppositeTransitions`, `MarkovAlgebra`, `MarkovPotentials`, `MarkovProof`, `MarkovLumping`, and `PDim.Lumping` |
| Independent word-counting proof of Theorem 4.7 in the unified form `1 + n²/((n-b)(n-b+1)) + [n even] n/((n-2)(n-1))`, `b = ⌈n/2⌉`, as a tail sum of i.i.d. non-resolution probabilities | `PDim.WordTailSum`, `Cycle.WordCount` |
| Full standard non-path tree resolving criterion, Lemma 4.11 | `Tree.StandardCriterion` |
| Equality of standard and edge resolving families for trees of order at least three, Proposition 4.12 | `Tree.EdgeResolving` |
| Actual-tree terminal-branch product and standard/edge closed formulas, Theorem 4.13 | `Tree.CanonicalModel`, `StandardPDim`, `Expectations` |
| Mixed-tree leaf criterion and expectation `n H_ℓ`, Lemma 4.14 / Theorem 4.15 | `Tree.MixedResolving`, `PDim.RequiredCoupons`, `Tree.Expectations` |
| General compulsory-leaf statement cited before Lemma 4.14, and the lower bound `n H_ℓ` for connected graphs | `Graph.Leaves` (including actual hitting-time integral inequalities) |
| General connected-bipartite resolving-to-edge-resolving implication cited in Proposition 4.12 | `Graph.BipartiteResolving` (also gives the expectation comparison) |
| Mixed maximum and maximal-neighbor equality case, Proposition 6.4 | `Graph.CoSingleton`, `PDim.Extremal` |
| Two universal vertices imply the mixed maximum, final clause of Proposition 6.4 | `Graph.UniversalVertices` (entire resolving family and actual hitting-time expectation) |
| Complete graph minus one edge attains the edge and mixed maxima, following Proposition 6.3 / in Proposition 6.4 | `Graph.CompleteMinusEdge` (actual deleted-edge graph, both resolving families and expected hitting times) |
| Path recognition from standard/edge singletons and mixed pairs | `Graph.PathRecognition`, with isomorphism/profile transport in `Graph.Isomorphism` |
| Standard and edge general extrema and equality cases, Theorem 6.2 / Proposition 6.3 | `Graph.Extremal` |
| Standard without-replacement extrema and equality cases following Theorem 6.2 | `Graph.WithoutReplacementExtremal` (explicit values, uniform-permutation mean and integral statements) |
| Zubrilina's neighbourhood characterization following Proposition 6.3 | `Graph.CoTwoEdges`, `Graph.EdgeMaximum` (both directions, cardinality threshold, and edge-expectation maximum) |
| Mixed low-level profiles, Proposition 6.5 | `Graph.Extremal` |
| Tree extrema and path/star equality cases, Theorem 6.7 | `Tree.Extremal`, `Tree.AlmostAllCoupons` |
| General-input #P-completeness of the scaled expectation, the coefficients `R_k`, and the number of resolving sets, Theorem 7.1(i)–(iii) | `Hardness.Unified.manuscriptPdim_sharpPComplete`, `Hardness.Unified.manuscriptCoefficient_sharpPMetricComplete`, `Hardness.Unified.manuscriptTotal_sharpPMetricComplete` for all three notions |
| Hardness already on connected graphs, Theorem 7.1 | `Hardness.Unified.manuscriptPdimOracleProgram`, `Hardness.Unified.manuscriptCoefficient_hardAtMinimum`, and `Hardness.Unified.manuscriptTotalQuery_connected` |
| Minimum-size hardness, Theorem 7.1 | `Hardness.Unified.manuscriptCoefficient_hardAtMinimum` and `Hardness.Unified.manuscriptBasis_sharpPMetricHard` in `Complexity.ManuscriptMinimum`, for all three notions |
| Membership, Proposition 7.3 | `Counting.scaledInfinityAdjacencyPdim_mem_SharpP_permutation`, `resolvingCoefficient_mem_SharpP_breadthFirst`, and `resolvingSetCount_mem_SharpP_breadthFirst` in `Complexity.PermutationMembership` |
| Vertex-cover counting on general graphs, Section 7.1 | `Hardness.CoverSource.coverCount_sharpPMetricComplete` |
| Shared-gadget resolving-set characterization, Proposition 7.4 | `Unified.single_resolves_iff` in `Complexity.SingleChoiceFamily` specializes `Unified.vertex_resolving_iff`, `Unified.edge_resolving_iff`, and `Unified.mixed_resolving_iff` to the paper's single-choice gadget. |
| Referee remark on Section 7.3: the Bergougnoux–Defrain–Mc Inerney graph with `s` vertices, `m` edges and `b` twin pairs has `3^b((2^{2m}−1)2^s + τ)` resolving sets, `τ` the number of transversals; padding with singleton edges and isolated vertices multiplies `τ` by a power of two | `BDM.Data.resolving_iff`, `BDM.Data.card_resolving`, `BDM.Data.transversalCount_eq`, `BDM.transversalCount_padEdges`, `BDM.transversalCount_edgeList`, and the instance `BDM.unaryData_valid` in `Complexity.BDMCount` |
| Hypercube equalizers, exact half-order count, and profile crossing, Proposition 8.2 | `Hypercube.GraphModel`, `Affine`, `Words`, `Shapes`, `MixedResolving`, `Triples`, `Comparison` |
| Subdivision distance identities and edge-resolution reduction, Lemma 4.1 | `Graph.Subdivision` |
| Polynomial integral representation and convergence, Section 3.2 | `PDim.PolynomialIntegral` |
| Cyclic-gap, minimal span, and geodesic-triple formulations, Lemma 4.6 | `Cycle.GeodesicGaps` |
| Extended-distance blockwise criterion, qualified union product, component bounds and strictness, Section 5 | `Graph.ExtendedResolving`, `Graph.DisjointUnion`, `Graph.ComponentResolving` (Lemma 5.1 with each component as its own induced connected graph) |
| Without-replacement union slowing factors and component bounds, Section 5 | `Graph.UnionWithoutReplacement` (with actual permutation-space expectations) |
| Union counterexample and quoted numerical evaluations, Section 5 | `Graph.DisjointUnion`, `Graph.UnionExamples` |
| Sampling-order reversal, Example 3.4 | `Graph.MatrixReversalExample` (full vertex/edge matrices, certified graph distances, complete standard resolving families, profiles and both sampling expectations) |
| Seven-vertex mixed-profile comparison in Section 8 | `Graph.MatrixG7Example` (full G7/C7 matrices and complete mixed resolving families, both polynomials, coefficient crossing and exact difference `23/60`) |
| Arbitrary, balanced, and star spider formulas, Corollary 4.16 | `Tree.SpiderCoupons`, `Tree.StarsSpiders`, `Tree.SpiderOrderedExpectation` (including the ordered-prefix product-and-sum formula on an actual tree), `Tree.SpiderGraph` (the spider built from leg lengths `k`, with certified distances, tree structure, resolving criterion, leaf count, and all three formulas in terms of `k`) |

The non-path tree hypothesis is represented by existence of a degree-at-least-
three vertex; the criterion also has a wrapper using at least three leaves.
The sufficiency proof in `Tree.StandardCriterion` uses components at major
vertices and a geodesic median. `Tree.CanonicalModel` constructs the partition
into terminal branches and free vertices from the graph. Standard, edge, and
mixed tree expectations are also stated as integrals of the first hitting
times on the infinite i.i.d. sample space.

Every cycle result is stated for Mathlib's `cycleGraph n` and the graph systems
`Graph.vertexSystem`, `Graph.edgeSystem`, and `Graph.mixedSystem`.  The proofs
compute in a clockwise coordinate model: `Cycle.GraphBridge` proves that the
coordinate distance is shortest-path distance in `cycleGraph`, enumerates its
unordered edges by clockwise indices, and identifies the coordinate resolving
families with the graph families for `n ≥ 3`.

`PDim.RecurrenceSolution` constructs the unique rational recurrence solution.
`tendsto_integral_truncatedTime_pdimClosedForm` proves convergence of the finite
probability-space expectations, and `integral_hittingTime_eq_pdimClosedForm`
identifies the expectation of the unbounded stopping time with that solution.
`PDim.MarkovMatrix` also identifies the expected hitting-time vector with the
row sums of the fundamental matrix `∑' t, Q^t = (I − Q)⁻¹`.

`Cycle.MarkovProof` exports `mixedPDimClosedForm_odd_cycle_markov` and
`mixedPDimClosedForm_even_cycle_markov`, and computes the expected remaining
time from every initial landmark set. `Cycle.MarkovLumping` identifies the
reduced chain's matrix powers with the actual span-class probabilities.

## Proof methods compared with the manuscript

"Same" means the same mathematical strategy, rather than a line-by-line
translation. Every result in this table is proved in Lean.

| Paper result | Comparison with the paper's proof |
| --- | --- |
| Upward closure, automorphism obstruction, and co-singletons, Propositions/Lemmas 2.1–2.3 | Same separation and distance-code arguments. |
| Subset-lattice Markov chain, Section 2.3 | Different: transient matrix powers converge using hitting-time estimates, rather than invoking triangular-matrix theory. Matrix entries are identified with actual state probabilities. |
| General expectation, Theorem 3.1 | Follows the paper's Boolean-lattice level-sum derivation, with an explicit bridge to infinite i.i.d. sampling and the expectation of the stopping time. |
| Mixed dominance and strict profile comparison, Proposition 3.2 / Lemma 6.1 | Same positivity argument, including the without-replacement functional. |
| Polynomial coefficient functional, Section 3.2 | Same counting and algebra. |
| Improper-integral representation, Section 3.2 | Different: a recurrence for explicit primitives and calculus on the half-line replace the beta-integral substitution. Integrability is proved as well. |
| Sampling without replacement, Proposition 3.3 | Same uniform-subset and tail-sum argument, implemented on an explicit uniform-permutation probability space. |
| Second moment and variance, Proposition 3.5 / Corollary 3.6 | Different: a second-moment recurrence and level sums replace the decomposition into independent geometric waiting times. The family examples evaluate the resulting formulas. |
| Subdivision, Lemma 4.1 | Direct walk and distance arguments establish the subdivision identities. |
| Paths and complete graphs, Propositions 4.2–4.4 | Mostly the same elementary geometry and counting; some direct distance arguments replace the paper's subdivision or automorphism arguments. |
| Standard/edge cycles, Proposition 4.5 | Same midpoint and antipodal classification, including the edge-midpoint model. |
| Mixed-cycle criterion, Lemma 4.6 | Different dependency: direct distance separation proves the block criterion, followed by gap/span/geodesic-triple equivalences; the general unicyclic theorem is not imported. |
| Mixed-cycle expectation and limit, Theorem 4.7 | Both proofs are available: the profile-counting/telescoping proof, and an independent span-state Markov proof following the paper's transition counts and first-step equations. Actual class probabilities are identified with powers of the reduced matrices. |
| Complete bipartite/multipartite graphs, Theorems 4.8–4.10 | Same partwise obstructions and product counting, with direct distance-code proofs where the paper invokes twins or automorphisms. |
| Tree terminal-branch criterion, Lemma 4.11 | Different: both directions are proved from tree geometry rather than importing the cited minimal-basis characterization. |
| Standard/edge tree family equality, Proposition 4.12 | Different: distance parity and tree geometry replace the cited general bipartite implication and branch argument. |
| Tree polynomial and standard/edge expectations, Theorem 4.13 | Same branch-product counting; the canonical branch partition is constructed from the actual tree. |
| Mixed trees, Lemma 4.14 / Theorem 4.15 | The leaf criterion is proved directly; a coupon recurrence establishes the expectation rather than assuming geometric-waiting-time facts. |
| Spiders and stars, Corollary 4.16 | The same ordered-leg formula is obtained by unrolling a finite recurrence and proving the probability-product identity. |
| Union criterion and polynomial product, Lemma 5.1 / Proposition 5.2 / Corollary 5.3 | Same componentwise argument using actual extended distances. |
| Union counterexample, Example 5.4 | Explicit graphs, distances, polynomials, and rational evaluations are certified by finite calculation. |
| Union bounds and strictness, Theorem 5.5 | Different: recurrence scaling and profile comparisons replace the independent-stream construction and Wald's identity. |
| Without-replacement union bounds, Section 5 | Different: polynomial-integral identities prove the slowing factors and bounds. |
| General extrema, Theorem 6.2 / Propositions 6.3–6.5 | Same profile-comparison strategy; the needed path/complete recognition facts are proved directly. |
| Tree extrema, Theorem 6.7 | Same leaf/terminal-branch comparisons, with explicit path and star recognition. |
| Membership, Proposition 7.3 | The paper-following proofs compute distances by breadth-first search and use subset and ordering witnesses for the scaled expectation. The earlier proofs use canonical distance certificates and factorial weights over subset masks. |
| Shared gadget, Proposition 7.4 | `Source.ofEdgeList` gives the paper's construction. The general characterization also applies to `Source.paired` in the alternative reductions. |
| Total counts, Section 7.3 | The single-choice proof uses one oracle query and a floor with `3v + 1` test copies, as in the paper. The paired-choice proof uses pendant weights and Vandermonde interpolation. |
| Size-specific and minimum-size counts, Section 7.4 | The single-choice proof uses private pendants and two test copies to certify one query at the true minimum size. The paired-choice completeness proof computes scaled expectations from coefficient queries. The paired-choice minimum-size proof uses more test copies than source vertices. |
| Scaled expectations, Section 7.5 | The single-choice proof uses the paper's alternating binomial sums and Vandermonde and Cauchy systems to recover the test polynomial. The paired-choice proof recovers a cover profile with a reciprocal-binomial system. |
| Hypercube comparison, Proposition 8.2 | Different: affine sections and coordinate-flip injections replace the probabilistic binomial calculation of equalizer sizes. |

## Results cited from other sources

"Not formalized" here means not established as a general theorem in this
project. It does not assert that no such theorem exists elsewhere in Lean
or Mathlib. Avoided reference theorems are not assumptions or custom axioms.

| Cited mathematical result | Coverage in this project |
| --- | --- |
| Classical metric-dimension path and complete-graph characterizations (Chartrand et al.; Khuller et al.) | Equivalent resolving-set characterizations are proved independently. |
| Edge dimension one iff path, and mixed dimension two iff path (Kelenc et al.) | Equivalent singleton/pair recognition statements are proved independently. |
| Resolving sets are determining sets (Boutin; Erwin–Harary; Cáceres et al.) | The needed automorphism obstruction is proved, including its edge extension. |
| Uniform coupon-collector expectation, without-replacement, and variance formulas (Wild–Janson–Wagner–Laurie) | Proved for arbitrary upward-closed families. The reference's full nonuniform theory is not formalized. |
| Tree minimal resolving-set characterization (Slater, as stated by Boutin) | The equivalent terminal-branch resolving-family criterion is proved. A separate theorem classifying minimal bases is not packaged. |
| Every resolving set in a connected bipartite graph is edge resolving (Kelenc et al.) | Proved in full for connected bipartite graphs, using two-coloring distance parity; the expectation comparison is also proved. |
| Every leaf lies in every mixed resolving set (Kelenc et al.) | Proved for arbitrary finite connected graphs, with the prescribed-leaf coupon lower bound and actual expected-hitting-time inequalities. |
| General branch-resolving result (Chakraborty–Foucaud–Hakanen) | The needed tree-family consequence is proved; the broader reference theorem is not formalized. |
| Mixed resolving criterion for general unicyclic graphs (Sedlar–Škrekovski) | The cycle specialization is proved independently. The general unicyclic theorem is not formalized. |
| Markov-chain lumpability theorem (Kemeny–Snell) | The needed uniform-draw finite-chain lumping statement is proved directly, including matrix-power and actual probability laws. An arbitrary-transition-matrix version of the general reference theorem is not separately formalized. |
| Wald's identity used in the paper's union argument | Not formalized or used as an assumption; the union bounds are proved by a different route. |
| Neighbourhood characterization of edge dimension n−1 (Zubrilina) | Both directions are proved at the resolving-family level. The neighbourhood condition is also equivalent to attaining the edge-expectation maximum. |
| Multipartite metric/edge dimension facts (Saputro et al.; Peterin–Yero) | Stronger resolving-family criteria are proved under the manuscript's hypotheses. |
| General twin-vertex theory (Hernando et al.) | The needed multipartite equal-code obstruction is proved; broader twin theory is not formalized. |
| Multipartite N−r edge/mixed claims attributed to Hayat–Khan–Zhong | The manuscript disputes these claims. Lean proves the manuscript's N−1 correction, rather than assuming the disputed claims. |
| Subdivision distance identities (Yan et al.; Ghalavand et al.) | The needed identities and edge-resolution reduction are proved for the actual subdivision graph in the connected setting. |
| Resolving-polynomial literature (Salman et al.; Ali et al.; Khasraw) | The polynomial framework and the manuscript's qualified union product are proved; other families from these references are not covered wholesale. |
| Probabilistic family formulas and upper bounds (Worley) | The corresponding formulas and bounds appearing as main results in this manuscript are proved; this is not a formalization of the entire thesis. |

Historical, application, and survey citations do not introduce additional
specific theorem claims audited by this table.

## Numerical examples and remaining computational scope

All five requested theorem groups are now proved: general extrema and graph
recognition; tree extrema and spider formulas; disjoint unions; the hypercube
comparison; and the integral, subdivision, and cyclic-gap/geodesic-triple
identities. Disconnected graphs use actual extended graph distances, with
infinity between components. On connected graphs these extended-distance
values equal the natural-distance closed forms used elsewhere, for all three
notions (`UnionNotion.pdim_eq_connectedSystem` and its standard, edge, and
mixed specializations). The union counterexample, `P3 ⊔ P3`, and
`P6 ⊔ K6` evaluations are separately certified.

`Graph.DistanceMatrix` certifies Example 3.4, the G7/C7 comparison, and the
P4/C4 profiles of Example 6.6. The tables list one row per vertex and then one
per unordered edge. The checker certifies shortest-path distances, unique edge
enumeration, and edge distances as minima of endpoint distances. Complete
resolving families are checked by kernel computation using integer masks whose
bit `i` selects vertex `i`.

| Manuscript item | Status |
| --- | --- |
| Example 6.6: mixed profiles and expectations of P4 versus C4 | Certified in `Graph.MatrixP4C4Example` from literal distance matrices and complete mixed resolving families; the general `pdim_m(C_n) < pdim_m(P_n)` for `n ≥ 4` is also proved. |
| Example 6.6: `pdim_m(C_n) ≤ 11/2` for every `n ≥ 3` | Proved in Lean, including actual expected hitting times. |
| Exhaustive connected-graph checks for orders four through nine | Not certified in Lean. |
| Conjecture 8.1: cycles uniquely minimize the mixed expectation | Open in the manuscript and unproved in Lean; this is not an existing paper proof awaiting translation. |
| Questions 8.3–8.6: grids, local operations, simpler tree formulas, variance extrema | Open questions rather than proved results. |
| Remark 7.2: non-resolving counterparts of Theorem 7.1 (ii)–(iii) | Not stated separately in Lean; each differs from a formalized function by one subtraction. |

## Counting complexity, Section 7

The counting functions in Theorem 7.1 use a framed list of Boolean rows.
Distinct vertices are adjacent when either matrix entry supplies the edge.
Part (ii) pairs the graph with a unary size. For positive-order graphs these
inputs and the paper's encodings translate in polynomial time. Lean also
handles the empty table. Disconnected graphs use genuinely infinite
distances in all three functions.

The membership proofs for Proposition 7.3 use a certified breadth-first
distance computation. The scaled expectation counts one witness per
non-resolving subset and qualifying vertex ordering. The two resolving-set
counts use the subset mask alone.
`Counting.factorial_mul_infinity_pdimClosedForm_adjacency` gives the scaled
count in Equation (8), and `Counting.scaledInfinityAdjacencyPdim_eq_integral`
identifies it with the factorial-scaled stopping-time expectation on
nonempty inputs.

The single-choice completeness theorems in `Hardness.Unified` use the shared
gadget of Proposition 7.4 and follow Sections 7.3–7.5. The paired-choice proofs
give another reduction for each of the same completeness statements. Both
families query only connected graphs, so the reductions also apply when oracle
values on disconnected graphs are set to zero.

The paper cites Provan and Ball for vertex-cover counting hardness.
`Hardness.CoverSource.coverCount_sharpPMetricComplete` proves completeness on
general graphs from CSLib's verified `zeroOnePermanent_sharpPMetricComplete`.

[COUNTING.md](COUNTING.md) describes the shared-gadget reductions, the
original hub and fork proofs, and their machine-based certificates.

## Validation

`lake build` checks every module. Every audit script checks its main results
with `#assert_standard_axioms` (`ProbMetricDimProof.AxiomAudit`). The command fails, and so fails CI, unless
the axioms are among `propext`, `Classical.choice`, and `Quot.sound`. All 14
scripts run in CI.
There are no `sorry`, `admit`, or custom axiom declarations in project sources.
`lake env lean scripts/check_cycle_wordcount.lean` audits the word-counting
proof of the mixed-cycle formula and checks that it depends on neither earlier
cycle proof.
`lake env lean scripts/check_cycle_markov.lean` additionally audits both
mixed-cycle proofs and checks that the Markov proof does not transitively
depend on the existing cycle expectation proofs.
`lake env lean scripts/check_graph_characterizations.lean` audits the general
leaf, bipartite, and edge-maximum results cited in the journal manuscript.
`lake env lean scripts/check_extremal_corollaries.lean` audits the universal-
vertex consequence, complete-minus-an-edge examples, and without-replacement
extrema and equality cases.
`lake env lean scripts/check_matrix_examples.lean` audits the distance-matrix
soundness theorem, complete claimed resolving families, and the exact
sampling-reversal, G7/C7, and P4/C4 results.
`lake env lean scripts/check_paper_statements.lean` audits the paper-form
statements: spiders from leg lengths, Lemma 5.1 on component graphs, the
non-path tree wrappers, Proposition 4.4, Proposition 6.5, and the Section 5
numerical remarks.
`lake env lean scripts/check_cycle_bounds.lean` audits the uniform mixed-cycle
bound.
`lake env lean scripts/check_counting.lean` audits the subset counting,
observation-table interpretation, and invertibility of the profile matrix, and
checks the empty, singleton, path-three, and complete-three counts by kernel
computation. `lake env lean scripts/check_membership.lean`
audits the machine-based #P membership theorem and its efficiency certificates.
`lake env lean scripts/check_edge_mixed.lean` audits edge/mixed completeness,
the fork characterizations, encoder, and recovery certificates, and checks
exact graph counts and the decoder by kernel computation.
`lake env lean scripts/check_disconnected.lean` audits all three infinity-aware
completeness theorems and checks isolated vertices, an edge with an isolated
vertex, two disjoint edges, empty and singleton inputs, and incorrect certificates.
`lake env lean scripts/check_hardness.lean` audits the permanent-to-profile
identity, the concrete query construction and decoding time certificates, and
the isomorphisms connecting the queries to the actual graph oracle. Kernel checks
cover rational arithmetic, linear solving, the conflict input of a small matrix,
degenerate shapes, and recovery of a seven-entry profile and of the permanent
from factorial-scaled answers computed from the closed form.
`lake env lean scripts/check_completeness.lean` audits the full #P-completeness
theorem, its Valiant source theorem, metric reduction, and strict oracle
composition, and the expectation identities. Kernel checks cover batch
decoding, bit queries, true-cell enumeration, conflict counts, and the shape of
the query row for empty and small matrix inputs. The complete theorem uses only standard Lean axioms.
`lake env lean scripts/check_resolving_counts.lean` audits both shared-gadget
proofs of all nine completeness results and the minimum-size hardness and
query promise. It checks the
coefficient formula, a Vandermonde solve, and a pendant input by kernel
computation.
