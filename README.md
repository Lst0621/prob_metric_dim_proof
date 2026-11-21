# Probabilistic Metric Dimension: Lean Formalization

[![Build Lean proof](https://github.com/Lst0621/prob_metric_dim_proof/actions/workflows/build-lean.yml/badge.svg?branch=main)](https://github.com/Lst0621/prob_metric_dim_proof/actions/workflows/build-lean.yml)

Lean 4 and Mathlib formalization of results from *Probabilistic metric
dimension of graphs*.

Completed Lean components:

- General Boolean-lattice closed formula, a constructed rational recurrence
  solution, uniqueness, and the already-absorbing empty-set case.
- Uniform finite draw strings, their capped resolution times, and actual
  probability-space integrals. These expectations increase to the rational
  recurrence value; the expectation recurrence is derived rather than assumed.
- The infinite i.i.d. sample space, the actual first hitting time, its almost
  sure finiteness and integrability, and the equality of its expectation with
  `pdimClosedForm` (the full probability-space statement of Theorem 3.1).
- The subset-lattice absorbing Markov matrix, transient matrix powers tending
  to zero, convergence of the full matrix powers to an absorbing stochastic
  limit, the convergent fundamental matrix, and the matrix hitting-time
  equation with its unique solution (`PDim.MarkovMatrix`).
- Matrix-power entries equal the actual state probabilities of the frozen
  marking process, on both finite uniform draws and the infinite i.i.d.
  sample space (`PDim.MarkovLaw`).
- Uniform permutation sampling without replacement, its actual first hitting
  time, uniform subset marginals, and the profile expectation formula
  (Proposition 3.3, `PDim.WithoutReplacement`).
- The second-moment profile formula, square integrability, and actual
  probability-space variance (Proposition 3.5, `PDim.SecondMoment`).
- Actual standard/edge variances for paths, complete graphs, odd cycles, and
  even cycles (Corollary 3.6, `Graph.Variance`).
- Positive profile comparisons, strict comparisons, equality under a profile
  comparison, and mixed dominance (paper Proposition 3.2 and Lemma 6.1, on the
  closed-form side).
- Resolving/non-resolving polynomial decomposition and the harmonic-minus-
  coefficient-functional identity from Section 3.2.
- The prescribed-coupon formula `n * harmonic |L|` and the polynomial
  `X^|L| * (1 + X)^(n - |L|)` for all supersets of a fixed set `L`.
- All cycle results are stated for Mathlib's `cycleGraph n` with the graph
  systems `Graph.vertexSystem`, `Graph.edgeSystem`, and `Graph.mixedSystem`.
  Proofs compute in a clockwise coordinate model that `Cycle.GraphBridge`
  identifies with `cycleGraph` for `n ≥ 3`.
- Mixed resolving criterion for cycles `C_n`, including the odd block
  characterization and the even block-or-small-set characterization.
- Closed formulas for `Graph.mixedPDimClosedForm (cycleGraph n)`:
  - `mixedPDimClosedForm_odd_cycle`
  - `mixedPDimClosedForm_even_cycle`
- Standard/edge cycle classifications, profiles, and closed formulas
  (Proposition 4.5, `Cycle.StandardResolving`), with the corresponding
  hitting-time integrals in `Cycle.Expectations`.
- The mixed-cycle limit `5` as the order tends to infinity.
- The uniform mixed-cycle bound `pdim_m(C_n) ≤ 11/2` for `n ≥ 3` used in
  Example 6.6, including actual graph and i.i.d. expectation statements
  (`Cycle.Bounds`). Even cycles satisfy the stronger bound `pdim_m(C_n) < 5`.
- A separate proof of the mixed-cycle formulas following the paper's Markov
  argument: shortest-arc endpoints, exact span-class transitions, the even
  singleton/antipodal exceptions, the lumped transition matrices and their
  actual sampling laws, and the expected remaining times from every subset
  (`Cycle.MarkovProof`, `Cycle.MarkovLumping`). The profile-counting proof in
  `Cycle.MixedPDim` is retained.
- Reusable cyclic block-counting lemmas factored into `Cycle.ShapeCounts`.
- Resolving polynomial infrastructure, including relabeling invariance.
- Standard tree resolving-polynomial product proof in the abstract
  terminal-branch model, and its closed-form coefficient-functional consequence.
- Both directions of the standard tree resolving-set criterion (Lemma 4.11),
  proved from `IsTree` and existence of a major vertex. A wrapper takes the
  equivalent non-path hypothesis of at least three leaves.
- Equality of the entire standard and edge resolving families of a tree of
  order at least three (Proposition 4.12), including their polynomials and
  closed-form values.
- The canonical terminal-branch partition and `TerminalBranchModel` constructed
  from an actual tree. The standard/edge tree polynomial and closed formulas
  in Theorem 4.13 no longer assume an externally supplied model.
- A shared graph API for vertex, unordered-edge, and mixed distance systems.
- The general compulsory-leaf theorem: every mixed resolving set of a finite
  connected graph contains all leaves, giving the lower bound `n * harmonic ℓ`
  for both the closed-form value and the actual expected hitting time
  (`Graph.Leaves`).
- Every vertex resolving set of a connected bipartite graph is edge resolving,
  with the resulting edge/vertex expectation comparison
  (`Graph.BipartiteResolving`).
- Zubrilina's neighbourhood characterization of maximum edge dimension,
  expressed as the resolving-set cardinality threshold and the equality case
  of the edge-expectation upper bound (`Graph.CoTwoEdges`, `Graph.EdgeMaximum`).
- The universal-vertex consequence in Proposition 6.4: two universal vertices
  force mixed resolution to collect all vertices, with expectation `n H_n`
  (`Graph.UniversalVertices`).
- The complete graph with one edge deleted, of order at least four, attains
  both the edge and mixed maxima. Its resolving-family characterizations
  and actual expected hitting times are proved (`Graph.CompleteMinusEdge`).
- The standard without-replacement extrema following Theorem 6.2:
  `2 - 2/n ≤ pdim_wo(G) ≤ n - 1`, with equality exactly for paths and complete
  graphs, including actual permutation-space expectations
  (`Graph.WithoutReplacementExtremal`).
- Certified finite vertex/edge distance matrices: finite adjacency checks prove
  shortest-path distances, exact edge enumeration, and equality between table
  row separation and actual graph resolution (`Graph.DistanceMatrix`).
- Hardcoded matrices and complete resolving-subset lists for Example 3.4's
  sampling-order reversal and Section 7's G7/C7 comparison, including the exact
  profiles, polynomials, and expectation values (`Graph.MatrixReversalExample`,
  `Graph.MatrixG7Example`).
- Automorphism invariance of distance codes and the fixed-landmark obstruction
  to vertex, edge, and mixed resolution (Lemma 2.2).
- Complete standard, edge, and mixed path classifications, polynomials, and
  closed formulas (Propositions 4.2–4.3).
- Standard and edge complete-graph classifications, profiles, and expectations
  `n * (harmonic n - 1)` (Proposition 4.4; the mixed case is also proved).
- Complete bipartite standard/edge and mixed classifications, polynomials,
  profiles, and actual hitting-time expectations (`Graph.Bipartite`).
- Complete multipartite standard classifications and polynomial formulas, and
  the standard/edge/mixed distinctions for at least three parts
  (`Graph.Multipartite`, Theorems 4.8 and 4.10).
- The graph-facing mixed-tree characterization: a set is mixed resolving if
  and only if it contains all leaves (Lemma 4.14), proved from `SimpleGraph.IsTree`.
- The mixed-tree recurrence formula `n * harmonic ℓ` (Theorem 4.15), its resolving
  polynomial, and convergence of capped probability-space expectations to that
  formula. No terminal-branch model is assumed for these mixed results.
- Standard, edge, and mixed tree formulas as integrals of actual unbounded
  hitting times on one infinite sampling space (`Tree.Expectations`).
- Co-singleton standard and edge resolution, and the maximal-neighbor criterion
  for mixed resolution (Lemma 2.3).
- The mixed upper bound `n * harmonic n` with its maximal-neighbor equality
  characterization (Proposition 6.4), including the mixed complete-graph formula.
- Path recognition from small resolving sets, general standard/edge extrema
  and their equality cases, and the mixed low-level counts (Section 6).
- Tree extrema with path/star equality cases, the exact co-two-set count,
  arbitrary spider polynomials and ordered-leg expectation sums, balanced
  spider formulas, and star formulas.
- Extended graph distances, qualified disjoint-union products, strict component
  expectation bounds, the without-replacement slowing factors, isolated-vertex
  factors, the union counterexample, and the quoted numerical union values.
- The full hypercube equalizer count and cycle profile crossing (Proposition 7.2).
- The polynomial improper-integral formula with integrability, general
  subdivision identities, and the cyclic-gap/span/geodesic-triple criteria.

## Probability and Recurrence

`PDim.GeneralClosedFormula` proves the algebraic recurrence-to-closed-form
theorem. `PDim.RecurrenceSolution` now constructs that rational recurrence
solution and proves uniqueness. It also proves the original uniform one-step
equation before repeated draws are rearranged.

`PDim.FiniteSampling` defines the marking algorithm on a finite draw string.
It proves that its average over all strings is the finite-horizon dynamic
recurrence, that these averages increase and are bounded, and that their limit
is the unique rational recurrence value.

`PDim.SamplingProbability` constructs the uniform PMF on draw strings and
identifies the finite means with Bochner integrals of their capped resolution
times. Its theorem `tendsto_integral_truncatedTime_pdimClosedForm` shows that
these actual probability-space expectations converge to `pdimClosedForm` for
every upward-closed family containing the full vertex set.

`PDim.HittingTime` defines the unbounded marking time on infinite streams.
It equals the first absorption index when absorption occurs and infinity when
it never occurs. `PDim.InfiniteSampling` constructs one infinite product
probability space whose finite prefixes have exactly the uniform draw laws.
Monotone convergence identifies the integral of that first hitting time with
the rational recurrence value. The file also proves almost sure absorption
and integrability. The theorem `integral_hittingTime_eq_pdimClosedForm` is the
general closed formula for the actual unbounded stopping-time expectation.

`PDim.MarkovMatrix` uses all subsets as states and makes absorbing subsets
stay fixed. Its transient block `Q` satisfies `Q^t → 0`. The full matrix
powers converge to a stochastic limit supported on absorbing columns.
The series `N = ∑' t, Q^t` converges and is a two-sided inverse of `I - Q`;
`N *ᵥ 1` equals the actual expected hitting-time vector. Thus the matrix
formulation and the infinite-sampling formulation give the same expectation.
`PDim.MarkovLaw` also proves that each entry `(P^t) S T` is the probability
that the operational frozen state, started at `S`, equals `T` after `t`
draws. Thus the matrix power limit is a limit of actual sampling probabilities.

The Lean names `mixedPDimClosedForm` and `pdimClosedForm` are rational definitions.
The probability bridge now proves that these values equal the corresponding
expectations; the random process and its expected value are defined separately.

## Two mixed-cycle proofs

`Cycle.MixedPDim` proves the cycle formulas by counting non-resolving subsets
and evaluating the general profile formula. `Cycle.MarkovProof` independently
follows the paper's span-state first-step equations, using proved geometric
transition counts and recurrence uniqueness. Its main results are
`mixedPDimClosedForm_odd_cycle_markov` and `mixedPDimClosedForm_even_cycle_markov`; it also proves
the expected remaining time from every initial landmark set.
`Cycle.MarkovLumping` identifies powers of the reduced transition matrices
with actual span-class probabilities. The general uniform-draw lumping
infrastructure is in `PDim.Lumping`.

Run `lake env lean scripts/check_cycle_markov.lean` to inspect the axioms of
both proofs and verify that the new formulas do not transitively depend on
the old cycle expectation proofs.

## Certified matrix examples

`Graph.DistanceMatrix` checks connected finite graphs using an object-by-vertex
table: the vertex rows come first, followed by one row per unordered edge.
Its finite certificate proves the vertex distances, complete and unique edge
enumeration, and every edge-distance entry. The soundness theorem then
identifies table row separation with actual graph resolution.

The literal data and complete subset lists are in
`Graph.MatrixReversalExample` (Example 3.4, matrices 11×6 and 13×6) and
`Graph.MatrixG7Example` (Section 7, matrices 16×7 and 14×7), and
`Graph.MatrixP4C4Example` (Example 6.6, matrices 7×4 and 8×4, with the graphs
identified with `pathGraph 4` and `cycleGraph 4`). Subset lists use
integer masks whose bit `i` selects vertex `i`. Kernel computation checks both
the validity of the matrices and the soundness and completeness of the lists.
Run `lake env lean scripts/check_matrix_examples.lean` for the axiom audit.

Example 6.6's general `11/2` cycle bound is proved in Lean; run
`lake env lean scripts/check_cycle_bounds.lean` for its axiom audit.

## Standard Tree Status

The standard tree resolving-set characterization is proved in
`Tree.StandardCriterion`: the all-but-one terminal-branch condition is both
necessary and sufficient for a finite non-path tree. The proof expresses
non-pathness by existence of a major vertex; a wrapper derives that hypothesis
from at least three leaves. Sufficiency is proved for arbitrary vertex pairs
by passing to the components at major vertices and using a geodesic median.

`Tree.CanonicalModel` proves that terminal branches are disjoint, partitions
the actual vertex type into those branches and the free vertices, and builds
the equivalence required by `TerminalBranchModel`. Consequently the polynomial
product and closed formula are graph-facing theorems from `IsTree` and the
non-path hypothesis, without assumed characterization or partition fields.
Branch marking means that some vertex along the branch is selected, not
necessarily the leaf. `Tree.EdgeResolving` proves equality of the standard and
edge families for every tree of order at least three, including paths.
The mixed-tree characterization and formula are proved independently of the
standard-tree construction.

## Counting complexity

The `Complexity` modules develop the counting argument for
`(n - 1)! * pdim(G)`. The project proves membership
in a machine-based class #P for Boolean graph adjacency-table input and for
explicit observation-table input, using
[CSLib Frontier](https://github.com/cslib-community/cslib-frontier). The scaled
graph function is also proved #P-hard under polynomial-time Turing reductions,
giving #P-completeness in the library's bit-oracle machine model. Connected
inputs return `(n - 1)! * pdim(G)`; empty and disconnected inputs return zero.
This direction is not in the manuscript.

`scaledAdjacencyEdgePdim_mem_SharpP` and
`scaledAdjacencyMixedPdim_mem_SharpP` also prove membership for the factorial-scaled
edge and mixed expectations. The factorial uses the number of sampled vertices,
even though the number of objects differs. The corresponding
`Hardness.scaledAdjacencyEdgePdim_sharpPComplete` and
`Hardness.scaledAdjacencyMixedPdim_sharpPComplete` prove completeness under
polynomial-time Turing reductions, already with connected query graphs.

The infinity-aware functions `scaledInfinityVertexPdim`,
`scaledInfinityEdgePdim`, and `scaledInfinityMixedPdim` cover disconnected graphs
as well. They are defined as `(n - 1)!` times the closed form for the actual
extended shortest-path distance: unreachable pairs have distance infinity. All
three are #P-complete under polynomial-time Turing reductions, and agree with the
earlier functions on connected inputs. The older `scaledAdjacency*` functions
retain their zero-on-disconnected convention. Inside the membership verifier,
infinity is encoded by the vertex count, above every finite shortest distance; a
unique local distance certificate prevents extra counting multiplicity.
`Complexity.Expectation` states each function as `(n - 1)!` times the expected
first resolving time of actual i.i.d. uniform vertex draws: on connected inputs
for the `scaledAdjacency*` functions, and on every input with at least one vertex
for the infinity-aware functions.

Hardness reduces from CSLib's verified 0/1 permanent. The true cells of an
`n`-row matrix, with rook conflicts repeated `max(N - n, 0) + 1` times, form the source
graph of a gadget whose resolving sets are exactly the sets that meet every
landmark pair and whose choice and gadget pairs satisfy a cover constraint.
Gadget queries with consecutive numbers of landmark pairs determine the whole
profile of that constraint. When `n ≤ N`, its entry at level `N - n` is the
permanent: below the multiplicity, solutions are vertex covers, and the
complement of a cover is a partial matching. `decodePermanent` reads this entry
when `0 < n ≤ N`. It returns `0` when `N < n` and `1` for the empty matrix.
The earlier standalone theorem `coverCount_sharpPMetricHard`, #P-hardness of
counting vertex covers by cloning matrix cells, has been retired. The graph
reductions now start directly from the permanent, and the manuscript does not
use vertex-cover counting.

Module paths changed in this rewrite. `Complexity.SharpPHardness` is now
`Complexity.GadgetPDim`. The forwarding modules `Complexity.RectangularMembership`
and `Complexity.StrideProfileAlgorithm` are replaced by `Complexity.MatrixMembership`
and `Complexity.ProfileAlgorithm`. `Complexity.PermanentCoverReduction` was removed. Its function
`permanentCoverInput` now lives in `Complexity.PermanentProfile` with the same name
and type, but its output changed. It now builds the conflict graph with one vertex
per true cell, where it used to build the cloned vertex-cover input. For the
all-true 2 × 2 matrix it gives 4 vertices and 4 edges, where it gave 24 and 144.
Callers that relied on the cloned graph, or on its decoder `permanentCoverDecode`,
need the old construction from version control.
`Complexity.CountExtraction`, `Complexity.InterpolationAlgorithm`, and
`Complexity.ReductionBounds` were removed with the vertex-cover route and have no
replacement.

- `Complexity.Integrality`: `(n - 1)! * pdim = ∑_k k! (n - 1 - k)! N_k`, which
  is a natural number.
- `Complexity.CountingWitness`: the weighted profile sum counts each smaller
  non-resolving subset with the exact factorial witness multiplicity; Boolean
  masks represent subsets bijectively.
- `Complexity.ObservationTable` and `Complexity.MatrixMembership`: an executable
  weighted subset count equals the scaled pdim closed form of a table's
  observation system, and belongs to #P. Tables of actual graph distances give
  the same count as the graph.
- `Graph.DistanceCertificate`: zero, predecessor, and edge-Lipschitz checks
  uniquely certify actual shortest distances; connected graph distances fit
  in blocks of width `n`.
- `Complexity.AdjacencyTable`: total interpretation of Boolean adjacency tables
  as undirected simple graphs, with an executable local distance checker.
- `Complexity.GraphMembership`: actual #P membership for the scaled graph
  problem under adjacency encoding. Exactly one canonical distance certificate
  is accepted on connected input. Disconnected and empty inputs return zero.
- `Complexity.EdgeMixedMembership`: separate object and landmark counts,
  enumerate actual unordered edges once, and prove machine-based #P membership
  for edge and mixed graph pdim.
- `Graph.ExtendedDistance`, `Graph.InfinityDistanceCertificate`, and
  `Complexity.InfinityAdjacency`: infinity-aware observations and a unique
  polynomial-time distance verifier for all finite graphs.
- `Complexity.InfinityMembership` and `Complexity.InfinityCompleteness`: shared
  membership and completeness for vertex, edge, and mixed pdim on connected or
  disconnected inputs, with the same factorial scaling.
- `Complexity.PairLumping`: if resolution depends only on which equal-size
  blocks a set meets, pdim is the block-level value scaled by `n / (s |P|)`.
- `Complexity.RequiredBlock` and `Complexity.ProfileRecovery`: the closed form
  with a block of required coupons; its reciprocal-binomial query matrix is a
  diagonally scaled Vandermonde matrix in rising factorials, hence invertible.
- `Complexity.ProfileAlgorithm` and `Complexity.RationalArithmetic`: executable
  profile recovery using CSLib's verified Bareiss solver, with binary rational
  sums and machine-based polynomial-time certificates.
- `Complexity.GadgetGraph` and `Complexity.GadgetPDim`: a connected diameter-two
  gadget graph built from an edge list, its exact resolving-set
  characterization, and its closed form through the cover-constraint profile.
- `Complexity.CanonicalCode`, `Complexity.GadgetEncoding`,
  `Complexity.GadgetQuery`, and `Complexity.GadgetRecovery`: explicit landmark
  codes, polynomial-time Boolean adjacency-table generation, a proved
  isomorphism to the connected gadget, and a decoder returning the exact profile
  from actual factorial-scaled answers.
- `Complexity.VertexCover`: below the edge multiplicity, the level-`k` solutions
  of the repeated cover constraint are exactly the vertex covers of size `k`
  whenever no cover is smaller.
- `Complexity.MatchingSource`, `Complexity.MatrixCellEncoding`,
  `Complexity.GraphCoverEncoding`, and `Complexity.PermanentProfile`: true cells,
  rook conflicts, and `permanent_eq_conflictProfile`, which identifies the 0/1
  permanent with the level-`(N - n)` profile entry when `n ≤ N`.
  `decodePermanent` reads it, and decodes the other shapes directly.
- `Complexity.CoverReduction`, `Complexity.BatchOracle`, and
  `Complexity.OracleReduction`: one row of certified gadget queries and one
  strict polynomial-time bit-oracle program computing the permanent.
- `Complexity.Completeness`: `scaledAdjacencyPdim_sharpPComplete` composes #P
  membership and that program with CSLib's metric reduction to the permanent.
  `scaledAdjacencyPdim_sharpPHard_connected` proves hardness even when the
  oracle is specified only on connected graph inputs.
- `Complexity.ForkEdgeResolving` and `Complexity.ForkMixedResolving`: exact
  cover-constraint characterizations of a shared connected fork gadget.
- `Complexity.ForkRecovery`, `Complexity.ForkCoverReduction`, and
  `Complexity.ForkOracleReduction`: certified fork query rows and exact recovery
  of the same profile. Mixed recovery first inverts the polynomial substitution
  `X ↦ 2X + X²`.
- `Complexity.EdgeMixedCompleteness`: #P-completeness of both factorial-scaled
  means under strict polynomial-time bit-oracle reductions.
- `Complexity.Expectation`: each scaled function equals `(n - 1)!` times the
  integral of the actual unbounded first resolving time, on connected inputs for
  `scaledAdjacency*` and on every input with at least one vertex for the
  infinity-aware functions.

`Counting.scaledTablePdim_mem_SharpP` has the actual conclusion
`scaledTablePdim ∈ Cslib.Complexity.SharpP tableEncoding`, uniformly over all
table sizes. It is a thin wrapper around `tableCount_mem_SharpP`:
`factorial_mul_pdimClosedForm_observationSystem` identifies the executable
`tableCount` with the scaled closed form of the table's observation system. The encoding
frames rows and writes natural entries in unary. The proof uses polynomial-time
checking of nonresolution, binary factorial computation, and exact counting
closure. It introduces no local definition of #P or assumptions about a
verifier's efficiency.

`Counting.scaledAdjacencyPdim_mem_SharpP` proves membership for graph adjacency
input in the same machine-based class. Its distance certificate has `n³` bits,
with canonical unary distance blocks. `verifyDistanceWord_unique` proves the
count is not multiplied by distance certificates, and
`factorial_mul_pdimClosedForm_adjacency` identifies the output with the original
graph expression on every connected input.

`Hardness.scaledAdjacencyPdim_sharpPComplete` states membership in CSLib's #P
and that every #P function is computable in polynomial time with this function's
bit graph as oracle. This is Turing completeness; no parsimonious or single-query
hardness theorem is claimed. The exact theorem concerns the natural-valued
factorial-scaled function, rather than placing rational-valued pdim itself in #P.
The edge and mixed functions have the same Turing completeness result.
Without-replacement complexity, PP, and approximation results remain open here.
Run `lake env lean scripts/check_edge_mixed.lean` for their axiom audits and
kernel-checked single-edge, path, triangle, singleton, and disconnected cases.
Run `lake env lean scripts/check_disconnected.lean` to audit the infinity-aware
theorems and verify isolated vertices, disconnected edges, mixed components,
and rejection of incorrect reachability certificates.
Run `lake env lean scripts/check_completeness.lean` for the complete hardness
chain and source-reduction checks, `lake env lean scripts/check_hardness.lean` for reduction and decoder audits,
`lake env lean scripts/check_counting.lean` for the shared results, and see
[`COUNTING.md`](COUNTING.md) for the machine-based build and audit.

## Remaining scope

The five requested theorem groups are proved. The sampling-order reversal,
G7/C7 comparison, and P4/C4 profiles of Example 6.6 are also certified using
literal distance matrices and complete resolving-subset lists. Example 6.6's
uniform cycle bound is also proved in Lean. Spiders are also constructed
directly from their leg lengths (`Tree.SpiderGraph`), and Lemma 5.1 is also
stated with each component as its own connected graph
(`Graph.ComponentResolving`).
Reported exhaustive graph enumerations are not certified in Lean; their scope
is recorded in `STATUS.md`.

See [STATUS.md](STATUS.md) for theorem coverage and the remaining computational scope. The standard
tree converse, terminal-branch-model construction, edge-family equality, and
infinite-sampling probability bridge are all proved.

Conjecture 7.1 is still open in the manuscript: it asserts that cycles uniquely
minimize the mixed expectation among connected graphs of fixed order at least
four. The paper reports finite exhaustive checks, not a proof for every order.
Proposition 7.2, the hypercube profile comparison, is formalized in the
`Hypercube` modules.

## Verification

The project pins stable Lean and Mathlib `v4.36.0`. From this directory run:

```sh
export LAKE_CACHE_DIR="$PWD/.lake/cache"
bash scripts/fetch_dependencies.sh
lake build
```

The downloader fetches locked packages, restores available proof caches, and
applies the tracked CSLib compatibility patch. Downloaded packages and caches
stay in ignored `.lake/` folders.
GitHub Actions runs the same setup, build, and counting audits on pushes and
pull requests. The root `ProbMetricDimProof.lean`
imports every project proof module. Main result dependencies can be inspected
with `#print axioms`; the formalization uses standard Lean axioms and no
`sorry`, `admit`, or custom axioms.
