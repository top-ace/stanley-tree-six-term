# Mathematical dependency map

Start with [VerifyInterface.lean](VerifyInterface.lean). Each of the nineteen theorems in namespace `Referee` states a graph-level assertion with its own local definitions and a proof. [STATEMENT_AUDIT.md](STATEMENT_AUDIT.md) compares these with the written mathematics. [THEOREMS.md](THEOREMS.md) indexes individual source sites. All paths in the tables are relative to this Lean directory.

## Main results

| Paper | Referee theorems | Main proof modules under Six/ |
|---|---|---|
| §1 and §2.1, actual rooted and unrooted inputs | `GraphNames`, `RootProduct`, `NewParent` | Trees, Free, Cut, GraphCut, Review/Graph, Review/Keys, Review/Gluing, Review/Bridge |
| Theorem 1.1 | `Presentation`, `OverFields`, `OrdinaryCSF` | Presentation, Grade, TheoremOne, Chromatic, Review/Rows, Review/Theorems |
| Corollary 2.5 | `FreeCokernel`, `CutRank` | CutGrade, Lengths, Image, Rank, Review/Bridge |
| Theorem 1.2 | `Index`, `CoefficientChange` | IndexFormula, PartitionCount, SmallIndex, Positive, BaseChange, UniversalIndex, Review/Index, Review/Change |
| Corollary 4.2 | `Smith` | Smith, Corollaries, Review/Index |
| Corollary 4.3 | `Membership` | Detection, Membership, Review/Criterion, Review/Theorems |
| Corollary 4.4 | `UniformTests`, `TestMinimum` | BaseChange, UniversalIndex, Review/Tests |
| Theorem 1.3 and full-tree endpoint | `ProperSubtrees`, `WholeTree` | Classification, PathScores, Independence, Review/Subtrees |
| Theorem 1.4 and its consequences | `WordBasis`, `RowMinimum`, `CaterpillarSupport` | Words, WordSpan, Quartic, WordLift, WordBasis, WordCoordinates, Review/WordReview, Review/Minimum, Review/SpinePath, Review/Caterpillar |

## Reading the proofs

### Trees, cuts and proper colorings

1. The `StanleyM3` modules supply finite rooted realizations and the graph and coloring machinery. See [PROVENANCE.tsv](PROVENANCE.tsv) for versioned source attribution. The new result needs neither a maximum-split hypothesis nor a reconstruction theorem for unrooted trees.
2. `Trees` identifies the quotient by edge rerooting with actual unrooted isomorphism. `Free` has the rooted monoid algebra and the free unrooted module. The latter is called `Forest` and its basis elements are single unrooted trees. The order-$n$ space is a homogeneous submodule.
3. `GraphCut` proves the edge expansion. `Chromatic` compares whole linear relations using the power-sum injection and finite coloring fibers. The rational polynomial in rooted names and the ordinary unrooted chromatic function serve different purposes.

### Generation in §2

1. `Relations` expands the six-term identity, proves both vanishing assertions and gives an integral certificate for twice every supplement. `Spans` converts trilinear expressions to spans of actual triples. `SixOperators` and `TwiceCertificate` supply the elementary identities.
2. `Context` takes a quotient by elements whose products by every rooted factor forget into the prescribed row span. `Straighten` proves closure of the normal span. `Translate`, `Coordinates` and `Decode` implement the coordinate changes with unit leading coefficients. `Pair` straightens the quotient element and its opened cut polynomial together, avoiding any assumption of injectivity of an induced map.
3. `Glue` extends compatible values on variable multiples. `RerootKernel` realizes the closure kernel, including all monomial multiples. `Presentation` proves the resulting equality in the ambient free module. `Grade` and `TheoremOne` restore each order. The complement of the opened image gives the cut cokernel in `Image`.

### Binary detection and counting in §§3–4

1. `Binary` and `Residue` give the derivation and the root-independent reading. `Defect` handles the product-rule error terms. `Hankel` proves the minor span, compatibility of the derivation on the ideal and vanishing on derivatives of the ideal.
2. `Semigroup` puts the excess index into one factor and proves the actual kernel of the semigroup map. `TripleDiff` chooses predecessors with a separate boundary when the second exponent is one. `ParityBridge` identifies the induced derivation with the Boolean formula in `ParityFibres`. The equivalence `normal_iff`, the graded support result `homogeneous` and the reconstruction and comparison results verify the two families in Lemma 3.5 on the polynomial model.
3. `Lifts.test_correction` (in namespace `Six.Bin`) corrects the semigroup derivative and the forgotten derivative simultaneously. In particular `trace_intersection` covers the intersection with the entire linear image. `Reduction` uses doubling and an integral lift. `Detection` identifies the image in each weight and `Membership` proves `defectEquiv` and the arbitrary-root test.
4. `SquareKernel` uses the highest variable of odd multiplicity. `DifferentialRank` counts the first cokernel. `Slots` supplies a direct complement for the second one. `IndexFormula` proves the signed subtraction, the group equivalence and the cardinality. `PartitionCount` proves a recurrence for genuine partitions. `SmallIndex` reduces the small inputs in the kernel and `Positive` supplies witnesses of both parities in all larger orders.
5. `Smith` and `Corollaries` give the rank, saturation, integral splitting and compatible bases. `BaseChange` extends binary coordinates by a linear retraction on the polynomial quotient. `UniversalIndex` reduces supplementary generators from the integers and proves the exact kernel over any ring. `Review/Tests` uses the same probes simultaneously over every ring and proves optimality even with arbitrary decoding after additive tests.

### Proper connected induced subtrees in §5

1. `Selected` works with genuine induced vertex sets. `Crossing` and `Combine` prove the decomposition at a graft. `SubsetSum` and `Transform` evaluate the two transforms, including single-vertex contributions.
2. `Moves` and `Ladder` give the commutation identity and its binomial expansion. `Lower`, `MoveSpaces` and `Projection` use strong induction on excess order. The diagonal term in `recover_level` is nonzero over the rationals. `projected_eq` equates both spans.
3. `Leaves` counts degree-one vertices. `Brooms` and `LeafClass` reduce trees to brooms using moves in positive exterior contexts. `Scores.recover_projected` (namespace `Six.Subtree`) uses `chrom_order`, hence the full rational generation result. The boundary inversion in the paper proves the same sufficiency independently.
4. `Classification` proves both implications and the endpoint. `PathScores` and `Independence` give the dimensions and prove `total_injective` and `project_surjective`.

No computation in the separate finite verification package is an input to the formal proof.

## M6-quartic

Theorem 1.4 uses `Six.Words`, `Six.WordSpan`, `Six.Quartic`, `Six.WordLift`, `Six.WordBasis` and `Six.WordCoordinates`. The binary triple is the residue of a product of three derivatives. Two identities fix one input at the first variable. Path words span the polynomial model in the other two inputs. Integer lifting precedes selection of actual rows as basis elements. `Referee.WordBasis` records simultaneous choice, `Referee.RowMinimum` proves the lower bound by the extended binary tests, and `Referee.CaterpillarSupport` exhibits an induced path and carries the cardinal bound through cancellation.

## M6

For the complete interface see `VerifyInterface.lean`. The independent proposition check is in `STANDALONE.txt`. `REPLAY.txt` pairs each checker output with the four source and artifact fingerprints. `NANODA.txt` covers the exported closure. `RECOMPILE.tsv` distinguishes the identical binary products from path-bearing metadata.
