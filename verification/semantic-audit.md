# Statement and proof-assembly self-assessment

Scope: the nine selected theorem signatures and their 61 independent
Challenge definitions, as checked against the standalone proof
sources. This is a same-context preparation audit.

| Question | Finding |
| --- | --- |
| Root and rules | P and Q are explicitly defined by placements with Black to move. Legal movement restricts endpoints to the square, and reachable positions have empty off-board cells. Clock, repetition, castling, en passant and dead-position termination are outside the game model. |
| Uniform strategy | The actual function Rule.take reads one square and chooses one of two fixed directed edges. Plays universally quantifies compliant paths, enforces legality at all own turns and rules out own mate. Holds separately requires a total legal policy from the specified root. |
| Nonvacuity | upperP and upperQ construct qualifying finite graphs. The bounds for Q and the exact White minimum use m ≥ 1. The uniform rule theorem holds also at the formal Q 0 diagram; that diagram has two bishops and is excluded from the positive-m counting theorem. |
| Arbitrary Black choices | charged.turn proves a live root-own successor exists, then uses blackOnly for the graph's selected edge. charged.force follows any legal opponent move preserving the e3 guard. Tokens.fill supplies all right-hand occupancy sets. No particular Black king location is assumed after arbitrary defense choices. |
| Injective count | count recovers the Camp and turn from any full state by Ready.injective and counts one witness per pair. White's sum_cost additionally recovers the Black king location. Thus transposition sharing does not invalidate either bound. |
| White minimum | available excludes stalemate in the counted lower region by path closure and the strict space bound; Starts.answer proves every chosen White reply changes that placement. FourSites.Window.pair supplies an eight-unit lower bound for two king sites; the odd-rectangle tiling and upperW give equality. |
| Numerical rate | central_hi, central_lo, wing_lo, wing_hi and pow_side yield the exact integer inequalities in sharp_growth. Since finite qualifying graphs exist, taking the minimum is valid. Dividing and taking nonnegative square roots gives the stated constants. |
| Cost measure | Full vertices include complete placements and turn and may merge transpositions. The rules are a uniform one-query selection procedure under board access. Coordinate format, board data, update cost and formal proof checking are distinct. Bounds are exponential in board side length. |
| Generality | P 0 has a verified source diagram antecedent. The growing diagrams are specified positions independent of ordinary openings. The proof uses actual chess-type geometric movement and king safety in the exact clock-free rule profile. |

The first packaging obstruction was Comparator's distinction between
the generated elaborations of direction in two separately compiled
modules. The port uses an explicit Color.casesOn with motive Prop on
both sides. scripts/PortFidelity.lean proves agreement with the original
match for each color. This is a representation repair; the formal
game relation and target signatures retain their meaning.

No blocking issue was identified in this scoped self-assessment.
This local audit preceded the author's subsequent confirmation of review,
which is recorded in formalization.yaml. Official hosted verification
and editorial decision remain separate gates.
