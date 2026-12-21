# Prior work and novelty audit

This audit is scoped to the mathematical contribution in the nine
compared theorem statements. The candidate claim of originality is
the family-specific strategy-graph result, including a matching
Black asymptotic rate and exact White minimum for specified growing
Gardner diagrams. A literature search can establish relevant
antecedents and the absence of a located equivalent result. It
cannot establish exhaustive priority.

## Explicit antecedents

### 1. Gardner's minichess

Mehdi Mhalla and Frédéric Prost, *Gardner's Minichess Variant is
solved*, 2013 preprint, [arXiv:1307.7118](https://arxiv.org/abs/1307.7118)
([full text](https://arxiv.org/pdf/1307.7118)). Section 1 states
single pawn advances, no en passant and no castling. Section 2
reports a draw from the 5×5 starting array using two defensive
oracles. Sections 3–4 contain examples of blocked pawn structures
and king shuttles, including e6–f6. These are direct strategic
antecedents. Their proof concerns the specified 5×5 variant.

The authors' [supplemental material](https://membres-lig.imag.fr/prost/MiniChessResolution/)
includes the [Gardner analysis PGN](https://membres-lig.imag.fr/prost/MiniChessResolution/pgn_files/Gardneranalysis.pgn).
The base diagram $P_0$ is the 31-ply endpoint of the following
line from that analysis.

```text
1. d4 e4 2. f4 c4 3. Nb4 Nxb4 4. cxb4 Rc6 5. Bc3 cxb3
6. Rxb3 Rc4 7. Qd2 Rc6 8. Qc2 Rc4 9. Qe2 Bxf4 10. exf4 Qc6
11. Qd2 Qd6 12. Bb2 Qc6 13. Ke3 Ke6 14. Rc3 Rxc3+
15. Qxc3 Qxc3+ 16. Bxc3
```

The previously retrieved PGN is preserved outside this package. Its
SHA-256 checksum is
`1baee3ab4ab6497d022b71e866e21c0790691ce518e9c83080c61714dbf87549`.
The W007 replay parser independently checked the exact line against
that archived source during this preparation. There was one matching
leaf with the expected five-by-five placement and Black to move.
The [source replay record](verification/gardner-source-replay.txt)
documents the check. The direct web fetch of the PGN did not return
readable content in this turn, so the exact bytes checked are the
archived copy. The authors' public index and paper were independently
consulted.

The present generalized diagrams and numerical graph-cardinality
theorems are absent from the primary sections consulted. No claim
about the authors' entire 5×5 oracle is needed in the proof. In
particular, the paper's engine adjudications and its other lines
are independent of the stated theorems.

### 2. Generalized-chess computational complexity

Aviezri S. Fraenkel and David Lichtenstein, *Computing a perfect
strategy for n × n chess requires time exponential in n*,
Journal of Combinatorial Theory, Series A 31(2), 199–214, 1981.
[DOI and publisher](https://doi.org/10.1016/0097-3165(81)90016-9)
([full paper](https://kubokovac.eu/zlozitost/mat/chessExptime.pdf)).

The introduction and reduction establish exponential-time
completeness of deciding winning positions for a natural class
of generalized chess games. Their construction uses blocked
pieces and movable pieces representing Boolean variables. The
decision problem and their specified growing piece counts are
important hypotheses. The existence of this complexity result
does not itself give a lower bound on a particular explicit
defense representation or on a fixed-calculus proof. Here both
sides have an explicit simple strategy, and the lower bound is a
count of full positions forced into every qualifying Black graph
for a particular family. The proof yields that count directly.

### 3. Prior small representations of strategies

Gilles Geeraerts, Joël Goossens, Thi-Van-Anh Nguyen and Amélie
Stainer, *Synthesising succinct strategies in safety games with an
application to real-time scheduling*, Theoretical Computer Science
735, 24–49, 2018.
[DOI](https://doi.org/10.1016/j.tcs.2017.06.004)
([authors' preprint](https://verif.ulb.ac.be/ggeeraer/papers/reach-synth.pdf)).
The introduction illustrates strategy tables and succinct
representations on a safety arena. Sections 4–6 develop
antichain-based representations and synthesis techniques. This is
a direct antecedent for the representation distinction.

Tomáš Brázdil, Krishnendu Chatterjee, Jan Křetínský and Viktor
Toman, *Strategy Representation by Decision Trees in Reactive
Synthesis*, TACAS 2018, pp. 385–407.
[Open chapter](https://doi.org/10.1007/978-3-319-89960-2_21).
The introduction and subsequent sections compare decision-tree
and BDD strategy representations. A one-test strategy is a
particularly simple decision tree. This work establishes that
the general concept of succinct strategies predates the present
example. The minimum full-placement graph count for the specified
chess families is the distinct target.

Aviezri S. Fraenkel, *Scenic trails ascending from sea-level Nim
to alpine chess*, Games of No Chance, MSRI Publications 29,
13–42, [arXiv:math/9503222](https://arxiv.org/abs/math/9503222).
Section 2 gives simple impartial strategies whose evaluation
requires modest computation while play can be exponentially
long in the succinct input size. This demonstrates a related
separation of strategy computation and play length. Our
measure instead counts distinct full positions in a graph
closed under all opposing moves. The broad observation that
efficient strategies may coexist with large explicit
representations is standard.

## Searches

I checked public literature results for combinations of
generalized chess, Gardner minichess, pawn fortress,
strategy graph, minimum explicit defense, succinct strategies,
exponential state or strategy graph, bishop placements, and
binomial graph bounds. I also searched for the specific Gardner
analysis endpoint and Lean/formal strategy-graph results. I
located the antecedents above and no equivalent theorem for
this exact odd-board family and graph measure.

The search does not cover all unindexed chess-composition
publications or unpublished manuscripts, and leaves priority open. We do not assert that this is the first exponential
separation in chess or in safety games.

## Assessment and scope for submission

The generic gap between a compact strategy and a large state
graph is known. The potentially publishable specialization is
a complete chess-legal construction, a fixed one-occupancy-test
rule valid at every relevant turn for either color, a universal
Black graph lower bound (even after merging transpositions),
a matching Black asymptotic order, and an exact White graph
minimum. Its provenance is fully explicit. The formal proof
is independent of claims from the cited game-solving work.

The size parameter is side length, which is proportional to the
number of men in these positions. The dense board encoding has
$n^2$ cells. For a dense board representation the lower bound has exponent proportional
to the square root of its cell count. The rules
exclude compulsory repetition and move-count termination. The
roots are specified diagrams rather than conventional initial
arrays. These restrictions are stated in the Challenge and in
the abstract. The contribution is an example of representation
complexity with exact bounds under a fixed graph model.
