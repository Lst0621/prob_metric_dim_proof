# Machine-based counting complexity

The project uses the existing class `Cslib.Complexity.SharpP` from
[CSLib Frontier](https://github.com/cslib-community/cslib-frontier), built on
[CSLib](https://github.com/leanprover/cslib). Its polynomial-time certificates
contain implementations on multitape Turing machines. The project does not
replace #P by an informal or locally weakened definition.

The dependency is pinned to
`eaa6d6a9af92ed5fce711f9d43356f9157351cc7`. The whole project uses stable Lean
`v4.36.0` and Mathlib `v4.36.0`; exact revisions are recorded in
`lake-manifest.json`. The pinned CSLib source still uses one rc2-era Mathlib
signature, so `patches/cslib-frontier-lean436.patch` supplies a one-line
compatibility change. It preserves the theorem statement and is checked by
Lean with the rest of the dependency. `scripts/patch_dependencies.sh` applies
it idempotently during dependency updates and cache setup.

The project retains Lean's pre-4.36 elaborator unfolding behavior for the
existing proofs through `backward.isDefEq.respectTransparency = false`.
Kernel checking and the mathematical statements are unchanged.

## Proved results

The single-choice proofs below follow Sections 7.3–7.5 of the manuscript.
The paired-choice reductions also prove all three completeness statements.
Each theorem is quantified over all three notions.

| Paper result | Lean theorem in `Hardness.Unified` | Module |
| --- | --- | --- |
| (i) Factorial-scaled expected stopping time | `manuscriptPdim_sharpPComplete` | [`ManuscriptExpectation`](ProbMetricDimProof/Complexity/ManuscriptExpectation.lean) |
| (ii) Number of resolving sets of a given size | `manuscriptCoefficient_sharpPMetricComplete` | [`ManuscriptMinimum`](ProbMetricDimProof/Complexity/ManuscriptMinimum.lean) |
| (iii) Total number of resolving sets | `manuscriptTotal_sharpPMetricComplete` | [`ManuscriptCountReduction`](ProbMetricDimProof/Complexity/ManuscriptCountReduction.lean) |

`Unified.manuscriptCoefficient_hardAtMinimum` certifies a metric reduction
whose query is a connected graph with its true minimum size supplied.
`Unified.manuscriptBasis_sharpPMetricHard` proves #P-hardness for the basis
count given the graph alone.

Proposition 7.4 in the paper's single-choice gadget is
`Unified.single_resolves_iff` in `Complexity.SingleChoiceFamily`. It
specializes the general lemmas `Unified.vertex_resolving_iff`,
`Unified.edge_resolving_iff`, and `Unified.mixed_resolving_iff` to
`Source.ofEdgeList`. `CoverCountSource.coverCount_sharpPMetricComplete`
proves #P-completeness of vertex-cover counting on general edge-list inputs
under metric reductions from the verified permanent theorem.

## Single-choice reductions

`Unified.singleQueryIso` identifies the polynomial-time query encoder with
the graph in the paper. All hardness queries are on connected graphs.

- **Total counts (§7.3).** With `3v + 1` copies of each test, integer division
  of the total count by the known factor yields the vertex-cover count.
- **Size-specific and minimum-size counts (§7.4).** Attach one private pendant
  to every source vertex. Two copies of each test make an uncovered edge cost
  one extra vertex beyond the minimum resolving size. One coefficient query
  at that size gives the cover count up to a known leaf factor.
- **Scaled expectation (§7.5).** The coefficient functional
  `coefficientAverage` sends `X^k` to `1/(k+1)`. Varying the number of spare
  centres produces a rational system for the test failure quotient
  `(1 - ψ)/X`. The decoder subtracts the binomial expansion of the leaves-only
  term. The standard and edge matrices reduce to Vandermonde
  evaluation, and the mixed matrix is Cauchy. Evaluating at `1/2` gives the
  total count for the floor step.

## Paired-choice reductions

The oracle programs `Unified.pdimOracleProgram`,
`Unified.coefficientOracleProgram`, and `Unified.countOracleProgram`
begin with the permanent and use `Source.paired`, which gives each source
vertex two choice vertices. `Unified.queryIso` identifies the generated
Boolean table with the abstract gadget, and `Unified.polyTime_query`
certifies the encoder. All oracle queries are on connected graphs.

- **Scaled expectation.** `Unified.recoverCoverProfile_eq` varies the
  number of spare centres and recovers the cover profile by an exact
  binomial-coefficient system. The mixed case undoes the pair expansion
  given by `X ↦ 2X + X²`.
- **Size-specific counts.** `pdimFromCoefficients_eq` computes each scaled
  expectation from a row of coefficient queries.
- **Total counts.** `Unified.card_resolves` identifies the gadget count
  with a constant times the cover weight. Pendant weights and Vandermonde
  interpolation extract the permanent from these counts.

- **Minimum-size counts.** One private pendant per source vertex gives a
  bijection between all original covers and the covers of the new graph of
  minimum size. The Lean reduction uses paired choices and `v + 1` copies of
  each test, where `v` is the order of the original cover graph. The count of
  minimum resolving sets is an explicit power of two times the original cover
  count.

[STATUS.md](STATUS.md) gives the statement-by-statement map.

## Membership and expectation semantics

For a graph on `n > 0` vertices, `Complexity.Integrality` proves that multiplying
pdim by `(n - 1)!` gives the natural count `∑ₖ k! (n - 1 - k)! Nₖ`, where the
sum runs over `0 ≤ k < n` and `Nₖ` counts non-resolving subsets of size `k`.

The single-choice completeness theorems use the verifier from Proposition 7.3.
For the scaled expectation its witness consists of the mask of a non-resolving
set `S` and a vertex ordering. The ordering starts with `S` and ends with the
largest unmarked vertex. The verifier computes extended distances by
breadth-first search, then checks the mask and the ordering. The two freely
ordered blocks give exactly `|S|! (n - 1 - |S|)!` witnesses for each qualifying
set. The coefficient and total counts use the same distance computation and a
subset mask. [Membership proofs](ProbMetricDimProof/Complexity/PermutationMembership.lean)

`ProbMetricDimProof.Hardness.scaledAdjacencyPdim_sharpPComplete` proves both
membership in CSLib's #P and that every #P function, under every input encoding,
is computable in polynomial time with the bit graph of `scaledAdjacencyPdim`
as oracle. It uses CSLib's strict multi-tape oracle-machine certificates.
This is #P-completeness under polynomial-time Turing reductions; CSLib's
parsimonious `SharpPHard` and single-query `SharpPMetricHard` are stronger
notions and are not asserted for graph pdim.

`ProbMetricDimProof.Counting.scaledAdjacencyPdim_mem_SharpP` states

```lean
scaledAdjacencyPdim ∈ Cslib.Complexity.SharpP adjacencyEncoding
```

An adjacency input is a framed list of Boolean rows. Vertices are row indices;
diagonal entries are ignored and either orientation supplies an undirected
edge. On connected input, `factorial_mul_pdimClosedForm_adjacency` proves the
output is exactly `(n - 1)! * pdimClosedForm` of this actual graph. Disconnected
and empty inputs return zero, so the counting function is total.

The proof guesses an `n³`-bit distance certificate. Each entry uses `n` unary
bits in a canonical order. Zero entries, a decreasing adjacent predecessor,
and an edge-Lipschitz check certify the actual shortest distances. The
existence and uniqueness theorems ensure exactly one distance certificate is
accepted for a connected graph. The count then includes only the intended
subset and factorial witnesses; guessing distances adds no multiplicity.

The same adjacency encoding now has two additional membership theorems:

```lean
scaledAdjacencyEdgePdim ∈ Cslib.Complexity.SharpP adjacencyEncoding
scaledAdjacencyMixedPdim ∈ Cslib.Complexity.SharpP adjacencyEncoding
```

Both functions return `(n - 1)!` times the corresponding expectation on connected
input and zero on empty/disconnected input. The sampled set still consists of
vertices. Edge observations are minimum endpoint distances; mixed observations
contain vertex and edge rows. Rectangular observation tables keep the vertex
count separate from the row count. `EdgeEnumeration` proves that every unordered edge
occurs exactly once, and the certified matrix equivalences identify these rows
with actual graph objects.

`Hardness.scaledAdjacencyEdgePdim_sharpPComplete` and
`Hardness.scaledAdjacencyMixedPdim_sharpPComplete` also prove hardness under
polynomial-time Turing reductions. A connected fork gadget has two pendant
leaves per landmark coordinate and a pair of critical edges per source edge.
The full resolving-family theorems prove that these critical edges impose
exactly the cover constraint. Edge resolution requires each leaf pair to be
hit; mixed resolution requires every leaf. Consecutive required-block sizes
recover the free profile in both cases. For mixed queries, an invertible
triangular system undoes the substitution `X ↦ 2X + X²` caused by the paired
choices. The permanent is then read off the same profile entry as for the
vertex gadget.

`forkQueryIso` identifies the explicit adjacency input with the abstract graph.
`forkPermanentReduction_correct` proves exact recovery of the permanent from
actual natural oracle answers; both query generation and decoding have
machine-based polynomial-time certificates. `ForkOracleReduction` supplies the
strict bit-oracle program, and `EdgeMixedCompleteness` composes it with CSLib's
verified Valiant theorem. Every query graph is connected. The hardness theorem also
allows arbitrary oracle answers on disconnected inputs.

The separate infinity-aware extension computes genuine values on disconnected
graphs. Its public functions are `scaledInfinityVertexPdim`,
`scaledInfinityEdgePdim`, and `scaledInfinityMixedPdim`. They have the same
adjacency-matrix input and factorial scaling. `Graph.infinityDist` represents
infinity by `n`, while every finite shortest distance is less than `n`.
`decode_infinityDist` and `decode_infinityEdgeDist` prove agreement with actual
extended distances; `infinityResolving_iff_extendedSystem` proves the exact
resolving semantics, so the functions, defined through extended distances, equal
the verifier's table counts. Full vertex selection resolves all objects for every graph.

`verifyInfinityDistances` checks bounded entries, zeros, decreasing predecessors
for finite positive entries, closure of infinity across adjacent vertices, and
the finite-distance Lipschitz inequalities. The shared certificate theorem proves
that an entry is finite exactly when its endpoints are reachable, and proves
the exact shortest distance. Its canonical unary encoding has exactly one
accepted certificate on every input, including disconnected and empty graphs.
This gives a second membership proof for all three notions using canonical
distance certificates and weighted subsets.

`scaledInfinityAdjacencyPdim_eq_connected` proves agreement with the existing
connected functions. The connected-query hardness programs therefore transfer
to the new functions, yielding `scaledInfinityAdjacencyPdim_sharpPComplete` for
all three notions. `scripts/check_disconnected.lean` audits the complete chain
and checks exact scaled values on disconnected graphs by kernel computation.

`Complexity.Expectation` identifies the counts with `(n - 1)!` times the
expected stopping time of i.i.d. uniform vertex draws. The `scaledAdjacency*`
identities apply to connected inputs, and the infinity-aware identities apply
to all nonempty inputs. Both sets of counting functions assign zero to the
empty input.

`ProbMetricDimProof.Counting.scaledTablePdim_mem_SharpP` states

```lean
scaledTablePdim ∈ Cslib.Complexity.SharpP tableEncoding
```

The input is a list of natural-number rows, encoded using framed lists and
unary entries. The number of objects and available observations is the number
of rows. Missing entries are interpreted as zero, making the function total
on malformed tables too. The theorem quantifies over all table sizes.
`scaledTablePdim` is the natural value of `(n - 1)! * pdimClosedForm` for the
represented observation system. `factorial_mul_pdimClosedForm_observationSystem`
proves it equals the executable `tableCount`, whose membership is
`tableCount_mem_SharpP`, and
`factorial_mul_graph_pdim_of_table` identifies this same count with the graph
expression when the table entries are actual graph distances.

The proof checks nonresolution deterministically, computes the factorial
weights in binary in polynomial time, and sums the resulting counting function
over Boolean subset masks using the library's #P closure theorem. Masks encode
each subset once. The counting closure supplies exact witness padding, so
unused bits do not introduce extra accepted witnesses.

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

## Build and audit

With `elan`, `lake`, Bash, and GNU coreutils installed, run from the repository root:

```sh
export LAKE_CACHE_DIR="$PWD/.lake/cache"
bash scripts/fetch_dependencies.sh
lake build
lake env lean scripts/check_counting.lean
lake env lean scripts/check_membership.lean
lake env lean scripts/check_edge_mixed.lean
lake env lean scripts/check_disconnected.lean
lake env lean scripts/check_hardness.lean
lake env lean scripts/check_completeness.lean
lake env lean scripts/check_resolving_counts.lean
```

Every audit script checks its theorems with `#assert_standard_axioms`
(`ProbMetricDimProof.AxiomAudit`). Like `#print axioms` it prints the axioms
used, but it fails, and so fails CI, unless they are among `propext`,
`Classical.choice`, and `Quot.sound`. A `sorry` (`sorryAx`) is therefore caught.

Elan selects the pinned toolchain automatically. The downloader materializes
the locked packages and fetches Mathlib's precompiled proofs. It also tries
the CSLib MIT and GCS caches, with finite timeouts and only for the exact Lean
toolchain. Missing optional CSLib caches fall back to a source build. All
downloaded packages, build outputs, and download logs are below ignored
`.lake/` folders. GitHub Actions runs this same download, build, and audit sequence.

The axiom audit
for membership, its polynomial-time certificates, and the graph-table bridge
reports only `propext`, `Classical.choice`, and `Quot.sound`.

The membership audit also checks empty, singleton, connected two-vertex, and
disconnected two-vertex counts by kernel computation. It rejects incorrect
distance tables and noncanonical distance words, and accepts the explicit
path-three distance certificate.

## Original hub and fork reductions

Hardness reduces directly from CSLib's verified 0/1 permanent. For an `n`-row
Boolean table with `N` true cells, `permanentCoverInput` lists the rook
conflicts between distinct cells sharing a row or a column, and
`permanentCopies` repeats every conflict `max(N - n, 0) + 1` times: in Lean it is
`N - n + 1` with natural-number subtraction, so `N - n + 1` when `n ≤ N` and `1`
otherwise. The vertex gadget of
this repeated edge list resolves exactly the sets meeting every landmark pair
and satisfying the cover constraint. For tables with `n ≤ N`,
`permanent_eq_conflictProfile` proves that the number of constraint solutions of
size `N - n` is the permanent. Below the
multiplicity a solution has no edge coupons and its cells form a vertex cover
(`resolvingCount_coverConstraint_copies`). The complement of a cover is a partial
matching, so it has at most `n` cells (`conflictCover_iff`), and the solutions of
size `N - n` are exactly the complements of the perfect matchings.
For tables with at least as many true cells as rows (`n ≤ N`), the profile
entry at level `N - n` is the permanent. `decodePermanent` reads that entry when
`0 < n ≤ N`. It returns `0` when `N < n`, since then no permutation exists
(`permanent_eq_zero_of_lt`), while the level-`0` entry can be `1`: for example, a
2 × 2 matrix with one true cell. It returns `1` for the empty matrix, whose recovered
profile is empty.
`Hardness.permanentReduction_correct` states

```lean
permanentDecode A ((permanentQueries A).map (List.map scaledAdjacencyPdim)) =
  ZeroOnePermanent A
```

`permanentQueries` generates one row of `N + e(max(N - n, 0) + 1)` dense Boolean tables,
one per landmark offset, where `e` is the number of conflicts. Explicit codes
`{0, index + 1}` avoid a search for landmark codes, and `gadgetQueryIso` proves
these tables represent the connected abstract gadgets.
`polyTime_permanentQueries` certifies their construction.
`polyTime_permanentDecode` certifies decoding of binary natural oracle answers.
The vertex gadget has diameter at most two. `Complexity.PairLumping` expresses its
expected stopping time in terms of the blocks hit by the sampled set.
`Complexity.RequiredBlock` proves invertibility of the query matrix using the
Vandermonde determinant of a rising-factorial evaluation matrix.
The decoder removes the factorial and affine scaling, uses CSLib's verified
polynomial-time Bareiss solver to recover the whole profile, and returns its
entry at level `N - n`; the empty matrix and tables with fewer true cells than
rows are decoded directly. Binary integer sums implement common-denominator
rational arithmetic, and the time certificates include intermediate bit costs.

`scripts/check_hardness.lean` audits these theorems and checks empty profiles,
signed arithmetic, a nontrivial solve, the conflict input of a small matrix,
degenerate shapes, and the complete decoder on factorial-scaled answers computed
from the closed form, by kernel computation.

`batchReduction_polyTimeOracleProgram` packs a batch into a padded square array
of fixed-width binary answers. Its one bit-reading program has a polynomial
clock against arbitrary replies. The #P output bound supplies enough bits for
each actual answer, and the decoder discards padding. The same program is
correct against every language answering the oracle's encoded bits.
`permanent_connected_polyTimeOracleProgram` applies it to the graph query row,
and `permanentQueries_connected` proves every actual query graph is connected.
`scaledAdjacencyPdim_sharpPHard` then reduces every #P function through the
permanent's metric reduction to that graph oracle.
`scaledAdjacencyPdim_sharpPHard_connected` supplies one uniform program for
every oracle that answers correctly on connected graph inputs, allowing
arbitrary answers on disconnected inputs. Thus hardness already holds for
the connected-graph problem.

`scripts/check_completeness.lean` audits this full chain, including the upstream
Valiant theorem and the expectation identities of `Complexity.Expectation`, and
checks batch decoding, bit reads, source enumeration, conflict counts, and the
query row of empty and small matrices by kernel proofs. The complete theorem
depends only on `propext`, `Classical.choice`, and `Quot.sound`.

The formal target is the natural-valued scaled graph function. This work does
not claim parsimonious/single-query graph hardness or complexity theorems for
without-replacement, PP, or approximation variants.

### Original resolving-polynomial and total-count programs

The hub and fork programs also prove parts (ii) and (iii) of Theorem 7.1,
with the same infinity-aware semantics as `scaledInfinityAdjacencyPdim`.

- `resolvingCoefficient notion (A, k)`, the coefficient `R_k` of the resolving
  polynomial, on `coefficientEncoding` (an adjacency table and a unary `k`):
  `Hardness.resolvingCoefficient_sharpPComplete`;
- `resolvingSetCount notion A`, the number of resolving sets:
  `Hardness.resolvingSetCount_sharpPComplete`.

Membership (`Complexity.ResolvingCounts`) reuses the unique distance certificate
and counts the resolving masks, with or without a size condition.

CSLib substitutes oracles only for Boolean outputs, so each hardness proof is a
direct program from the permanent:

- **Coefficients** (`Complexity.CoefficientReduction`). The scaled expectation is
  `Σ_k k! (n - 1 - k)! (C(n, k) - R_k)` (`pdimFromCoefficients_eq`). So every pdim
  query of the existing reductions becomes one row of coefficient queries, and
  the old decoders run on the recomputed values.
- **Counts** (`Complexity.GadgetCounts`, `CoverWeight`, `VandermondeSolve`,
  `CountReduction`). The resolving sets of a gadget number a constant times the
  cover weight `Σ_U [U admissible] 3^{|U|}`. The constants are:
  - `2 · 3^m` for the hub;
  - `2^{c + e + 1} 3^c` for the fork, edge notion;
  - `2^{c + e + 1}` for the fork, mixed notion,

  where `c` is the number of fork coordinates and `e` the number of edges. For
  `t = 0, …, N`, one gadget is built on the conflict graph with each edge
  repeated `5(2t + 1)N + 1` times and `t` pendants on every vertex. Integer
  division by `4^{r|E|}` keeps only the vertex covers
  (`coverWeight_pendant_div`), giving `Σ_j c_j (3 · 16^t)^j (15^t)^{N - j}`.
  Dividing by `15^{tN}` gives `P(y_t) = Σ_j c_j y_t^j` at `y_t = 3 · 16^t / 15^t`
  (`countValue`). For one isolated vertex the values before this division are
  `4, 63`, and the solver receives `4, 63/15`. A Vandermonde solve at the points
  `y_0, …, y_N` recovers every `c_j`. When `n ≤ N`, `c_{N - n}` is the permanent
  (`card_conflictCovers_eq_permanent`). Otherwise the decoder returns `0` without
  reading the profile, and `1` for the empty matrix. The `1 × 1` zero matrix shows
  why: its empty conflict graph has `c_0 = 1`, but its permanent is `0`.

Every query graph is connected. The permanent programs
`coefficientPermanent_polyTimeOracleProgram` and
`countPermanent_polyTimeOracleProgram` are correct against every oracle that
answers correctly on connected graphs, so hardness already holds on connected
graphs, as in the manuscript.

`scripts/check_resolving_counts.lean` audits these theorems and checks the
coefficient formula on `K_3`, a small Vandermonde solve, and a pendant input by
kernel computation.
