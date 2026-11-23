# Paper-to-Lean status

The reference manuscript is `../pdim/journal/main.tex` and its included files.
The root Lean module imports every project proof module.

Coverage below concerns the statements used in this manuscript, not every
theorem in each cited reference. Some classical dimension statements are
expressed by equivalent resolving-set criteria rather than a separately
defined minimum-dimension function. A completed main theorem does not imply
that every accompanying example or unnumbered consequence has its own Lean
statement; those distinctions are recorded below.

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
| #P-completeness of the scaled expectation, the coefficients `R_k`, and the number of resolving sets, Theorem 7.1 (i)–(iii), all three notions | `Hardness.scaledInfinityAdjacencyPdim_sharpPComplete`, `resolvingCoefficient_sharpPComplete`, `resolvingSetCount_sharpPComplete` |
| Hardness already on connected graphs, Theorem 7.1, and with the functions set to `0` on disconnected graphs | (i): `scaledInfinityAdjacencyPdim_sharpPHard_connected`, and `scaledAdjacencyPdim_sharpPComplete`, `scaledAdjacencyEdgePdim_sharpPComplete`, `scaledAdjacencyMixedPdim_sharpPComplete` for the zero-on-disconnected functions; (ii)–(iii): the permanent programs `coefficientPermanent_polyTimeOracleProgram` and `countPermanent_polyTimeOracleProgram` are correct against every oracle that answers correctly on connected graphs |
| Membership, Proposition 7.3 | `Counting.scaledInfinityAdjacencyPdim_mem_SharpP`, `resolvingCoefficient_mem_SharpP`, `resolvingSetCount_mem_SharpP` |
| Block lumping, Lemma 7.4 | `Complexity.PairLumping` (`pdimClosedForm_blocksHit`), `Complexity.GadgetCounts` (`card_filter_blocksHit`) |
| Required blocks and recovery of the profile, Lemmas 7.5–7.6 | `Complexity.RequiredBlock` (`pdimClosedForm_requireLeft`, `requiredMatrixAt_det_ne_zero`) |
| Permanent from covers and from the repeated cover profile, Lemma 7.7 | `Complexity.PermanentProfile` (`conflictCover_iff`, `card_conflictCovers_eq_permanent`, `permanent_eq_conflictProfile`), `Complexity.VertexCover` (`resolvingCount_coverConstraint_copies`) |
| Pendant cover weights, Lemma 7.8 | `Complexity.CoverWeight` (`coverWeight_pendantList`, `coverWeight_pendant_div`, `pendantCopies_spec`) |
| Hub gadget, Lemma 7.9 / Proposition 7.10 | `Complexity.GadgetGraph` (`gadget_resolving_iff`), `GadgetPDim` (`gadget_pdimClosedForm`), `GadgetCounts` (`card_resolving_gadget`) |
| Fork gadget, Lemmas 7.11–7.12 / Proposition 7.13, and the `b_k` recursion | `Complexity.ForkGadget`, `ForkEdgeResolving` (`fork_edge_resolving_iff`), `ForkMixedResolving` (`fork_mixed_resolving_iff`), `ForkProfile` (`fork_edge_pdimClosedForm`), `ForkMixedProfile` (`fork_mixed_pdimClosedForm`), `GadgetCounts` (`card_edgeResolving_fork`, `card_mixedResolving_fork`), `PairExpansionAlgorithm` |
| The reductions in the proof of Theorem 7.1 | `Complexity.OracleReduction`, `ForkOracleReduction`, `CoefficientReduction` (`pdimFromCoefficients_eq`), `VandermondeSolve` (`solveCoverCounts_eq`), `CountReduction` (`countDecode_correct`) |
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
| Membership, Proposition 7.3 | Different: the verifier guesses a canonical distance certificate, of which exactly one is accepted, rather than computing distances by breadth-first search. The factorial weights of `f_∗` come from CSLib's closure of #P under weighted sums over subset masks, rather than from orderings in the witness. |
| Block lumping, Lemma 7.4 | Different for the expectation: the first-step recurrence is lifted from blocks to the whole set (`recurrenceValue_blocksHit`), rather than conditioning on the useful draws. Same count of the sets. |
| Required blocks, recovery, permanent, and pendant weights, Lemmas 7.5–7.8 | Same arguments; Lemma 7.6 is proved through the Vandermonde determinant of the rising-factorial evaluation matrix. |
| Hub and fork gadgets, Lemmas 7.9–7.12 / Propositions 7.10 and 7.13 | Same constructions and separation arguments. |
| Reductions, proof of Theorem 7.1 | Different packaging: the paper composes Turing reductions, while Lean builds one oracle program from the permanent for each function, because CSLib substitutes oracles only for Boolean functions. Linear systems are solved by CSLib's verified Bareiss elimination, and running times are certified on multitape Turing machines. |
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

The shared package proves the exact subset-witness counting identity and an
executable observation-table count equal to the scaled pdim closed form.

The unified project pins Lean/Mathlib `v4.36.0` and CSLib Frontier, with the
tracked compatibility patch described in `COUNTING.md`.
`Counting.scaledTablePdim_mem_SharpP` (through `tableCount_mem_SharpP`) proves actual membership in
`Cslib.Complexity.SharpP` under a framed unary observation-table encoding,
uniformly over input sizes. The polynomial-time nonresolution and factorial
computations are certified against the library's multitape Turing-machine
model. The theorem and its shared mathematical bridge use only the standard
Lean axioms.

`Counting.scaledAdjacencyPdim_mem_SharpP` now proves #P membership for Boolean
adjacency input. Exactly one `n³`-bit canonical distance certificate is accepted
on a connected graph; empty and disconnected inputs return zero. The natural
output is proved equal to `(n - 1)! * pdimClosedForm` of the actual represented
graph. The local certificate verifies actual shortest distances, rather than
assuming the observations match a graph. `Complexity.Expectation` states each
scaled function as `(n - 1)!` times the integral of the actual first resolving
time on the infinite i.i.d. sample space: on connected inputs for the
`scaledAdjacency*` functions, and on every input with at least one vertex for the
infinity-aware functions.

`Counting.scaledAdjacencyEdgePdim_mem_SharpP` and
`Counting.scaledAdjacencyMixedPdim_mem_SharpP` extend membership to the edge
and mixed expectations, scaled by `(n - 1)!` with `n` the vertex count.
Rectangular observation tables separate landmarks from objects. Canonical
edge enumeration and the existing distance-matrix certificate identify every
object with an actual graph edge or mixed object. The same unique distance
certificate prevents extra counting multiplicity. Empty/disconnected inputs
again return zero.

Hardness reduces directly from CSLib's verified 0/1 permanent
(`zeroOnePermanent_sharpPMetricComplete`). For an `n`-row table with `N` true
cells, `permanentCoverInput` is the rook-conflict graph of the cells, and every
conflict is repeated `max(N - n, 0) + 1` times (natural subtraction in Lean). For tables with `n ≤ N`,
`permanent_eq_conflictProfile` proves that the permanent equals the
level-`(N - n)` entry of the profile of the
repeated cover constraint: below the multiplicity, a solution has a vertex cover
as its vertex part (`resolvingCount_coverConstraint_copies`), and the complement
of a cover is a partial matching (`conflictCover_iff`), so it has at most `n`
cells. `decodePermanent` reads this entry when `0 < n ≤ N`. It returns `0` when
`N < n` (`permanent_eq_zero_of_lt`); the level-`0` entry can then be `1`, as for a
2 × 2 matrix with one true cell. It returns `1` for the empty matrix, whose
recovered profile is empty.
The earlier standalone theorem `coverCount_sharpPMetricHard`, #P-hardness of
counting vertex covers by cloning matrix cells, has been retired. The graph
reductions now start directly from the permanent. The manuscript counts vertex
covers of the conflict graph only to read off the permanent (Lemma 7.7), not
as a #P-hard source problem.

`Hardness.permanentReduction_correct` proves that one row of concrete Boolean
adjacency queries and a natural-valued decoder recover the permanent from the
actual `scaledAdjacencyPdim` oracle. Both `polyTime_permanentQueries` and
`polyTime_permanentDecode` use CSLib's multi-tape machine model. The
implementation uses explicit landmark codes, verified Bareiss elimination, and
binary rational arithmetic. `gadgetQueryIso` identifies every encoded query
with the connected abstract gadget, and `permanent_connected_polyTimeOracleProgram`
packages the queries and decoder as one strict polynomial-time bit-oracle program.

`Complexity.ForkGadget` supplies a shared connected construction for edge and
mixed hardness. `fork_edge_resolving_iff` and `fork_mixed_resolving_iff` prove
the full cover-constraint characterizations, including necessity and sufficiency.
Edge resolution requires one leaf from each pair; mixed resolution requires
both. The only residual collisions encode source-edge cover constraints.
`ForkQuery` proves the generated Boolean table is isomorphic to this graph.
`recoverForkCoverProfile_forkAnswers` recovers the same cover-constraint profile
from the actual graph oracle, and `forkPermanentReduction_correct` reads the
permanent off it. Query construction, rational profile solving, and pair-profile
inversion all have polynomial-time machine certificates.
`scaledAdjacencyEdgePdim_sharpPComplete` and
`scaledAdjacencyMixedPdim_sharpPComplete` give #P-completeness under polynomial-time
Turing reductions. `scaledAdjacencyEdgeMixedPdim_sharpPHard_connected` proves
hardness with answers constrained only on connected graphs.

`Hardness.scaledAdjacencyPdim_sharpPComplete` proves #P membership and hardness
under polynomial-time Turing reductions, explicitly quantified over every
CSLib #P function and input encoding. The function is natural-valued: connected
graphs return `(n - 1)! * pdim(G)`, while empty and disconnected inputs return
zero. No parsimonious/single-query hardness, rational-valued #P membership,
or without-replacement, PP, or approximation complexity theorem is claimed.
`scaledAdjacencyPdim_sharpPHard_connected` strengthens the hardness result to
an oracle whose answers are constrained only on connected graphs; arbitrary
answers on disconnected inputs cannot affect the result.

The genuine disconnected extension is also formalized for all three notions.
`scaledInfinityAdjacencyPdim` is defined as `(n - 1)!` times the closed form for
Mathlib's extended distances. `Graph.infinityDist` encodes unreachable pairs by
the vertex count, and `decode_infinityDist` identifies this code with the
extended distance. The encoding preserves edge minima and exactly the resolving
families. `InfinityDistanceCertificate` proves existence and soundness of
finite-distance and unreachability certificates. Selecting every vertex resolves
every object, including on disconnected graphs.
`Counting.scaledInfinityAdjacencyPdim_mem_SharpP` and
`Hardness.scaledInfinityAdjacencyPdim_sharpPComplete` are shared theorems for
vertex, edge, and mixed expectations. `scaledInfinityAdjacencyPdim_eq_connected`
connects them to the older definitions, so the existing connected-query hardness
constructions transfer unchanged. Empty inputs return zero; disconnected inputs
receive their actual infinity-aware scaled expectation through these functions.
The older zero-on-disconnected functions remain available.

The coefficients of the resolving polynomial (`resolvingCoefficient`) and the
number of resolving sets (`resolvingSetCount`) are also #P-complete, for all three
notions and with the same infinity-aware semantics. The main theorems are
`resolvingCoefficient_sharpPComplete` and `resolvingSetCount_sharpPComplete`,
parts (ii) and (iii) of Theorem 7.1; `COUNTING.md` describes the reductions.
The Lean input is CSLib's list encoding of Boolean rows, with `k` in unary for
part (ii), rather than the manuscript's `n²`-bit strings; on graphs with at
least one vertex the two encodings convert into each other in polynomial time.

## Validation

`lake build` checks every module. Every audit script checks its main results
with `#assert_standard_axioms` (`ProbMetricDimProof.AxiomAudit`). The command fails, and so fails CI, unless
the axioms are among `propext`, `Classical.choice`, and `Quot.sound`. All 13
scripts run in CI.
There are no `sorry`, `admit`, or custom axiom declarations in project sources.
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
`lake env lean scripts/check_resolving_counts.lean` audits the completeness of
resolving-polynomial coefficients and resolving-set counts, and checks the
coefficient formula, a Vandermonde solve, and a pendant input by kernel
computation.
