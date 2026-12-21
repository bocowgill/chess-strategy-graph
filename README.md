# A tiny strategy with an exponentially large explicit graph

**Bo Cowgill**

A Lean formalization of exact strategy-graph bounds for a family of
generalized Gardner chess positions. Codex was used to formalize the
results in Lean.

## Main result

A game can have an exceptionally simple drawing strategy even when
every explicit full-position graph certifying that strategy's objective
must be very large. For the specified positions $Q_m$ on odd boards
of side $n=2m+5$, $m\ge1$, both players can guarantee at least a draw by
alternating a piece between two fixed squares. Each move selection needs
only one test of the current board. Yet the minimum number
$M_B(Q_m)$ of vertices in a full Black defense graph satisfies

$$
\frac{\sqrt n\,2^n}{\sqrt{7168}}
\;\le\; M_B(Q_m) \;\le\;16\sqrt n\,2^n.
$$

Thus $M_B(Q_m)=\Theta(\sqrt n\,2^n)$ along these odd side lengths.
For White the exact minimum for both $P_m$ and $Q_m$ is

$$
M_W(P_m)=M_W(Q_m)=4n(n-4).
$$

The Lean theorem `Chess.Strip.sharp_growth` proves the two integer
inequalities underlying the Black bound. `Chess.Strip.white_exact`
establishes both minima for White. Both sides' uniform move rules are
proved correct by `Chess.Strip.uniform`.

## The positions

Files and ranks are numbered 2 through $n+1$. On each even file a
White pawn on rank 4 faces a Black pawn on rank 5. Black also has a pawn
on e4 and a king on e6. Black moves first in each diagram.

In $P_m$, White has Ke3, Bc3 and $m$ bishops on rank 2 at files
6, 8, …, $2m+4$. In $Q_m$, White has Kd2, Bc3, Be3 and $m-1$
bishops at files 8, 10, …, $2m+4$. Here are the diagrams for $m=1$,
so $n=7$.

```text
   P1                    Q1
8  . . . . . . .      8  . . . . . . .
7  . . . . . . .      7  . . . . . . .
6  . . . k . . .      6  . . . k . . .
5  p . p . p . p      5  p . p . p . p
4  P . P p P . P      4  P . P p P . P
3  . B . K . . .      3  . B . B . . .
2  . . . . B . .      2  . . K . . . .
   b c d e f g h         b c d e f g h
```

Under the waiting rules the blocked pawns keep the dark-square bishops
and White king below rank 4 and the Black king above rank 5. Black
waits with Ke6–f6.
White waits with Bc3–b2, retaining a piece on e3. Both guarantees hold
against all legal opposing moves after the respective player follows
the rule.

The modeled game permits ordinary moves of the six kinds of pieces,
single pawn advances, and promotion to Q/R/B/N. Checkmate loses,
stalemate and infinite play draw. Castling, en passant, move counters,
repetition cutoffs and automatic dead-position termination are omitted.
The positions are specified diagrams. The result uses the side length
as the asymptotic parameter.

## What a graph measures

A full defense graph is a finite set of placements with turn containing
the root, avoiding the defending player's checkmate, retaining a legal
successor at each live defending turn and containing **every** legal
successor at an opposing turn. Equal placements and turns share a
vertex. The minimum ranges over all such graphs, with arbitrary legal
defending choices.

The exponential lower bound comes from the opponent's freedom to move
bishops along a partially occupied path of dark squares. In $Q_m$
the White king can additionally visit $2m$ independent light squares.
These choices force distinct full vertices regardless of Black's policy.
A matching upper bound counts the king and bishop placements while
Black uses the waiting rule.

One occupancy test means one board query for move selection under the
specified access model. The board, rules, coordinate representation
and verification of the invariant carry their own costs. The theorem
concerns explicit graph vertices. Circuit or program bit-length,
fixed-calculus proof size, machine verification time and the value
of the standard starting position of chess are outside its scope.

See the [mathematical exposition](research-note.md) and
[prior-work audit](novelty-audit.md) for the precise bounds and their
relation to earlier work.

## Formal statements

All declarations are in the namespace `Chess.Strip`.

| Declaration | Result |
| --- | --- |
| `uniform` | Same two one-query rules legal and safe under compliant play |
| `drawnP`, `drawnQ` | Both colors can avoid losing under arbitrary legal opposing play |
| `lowerP`, `lowerQ` | Binomial lower bounds for every Black graph containing the corresponding root |
| `upperP`, `upperQ` | Explicit upper bounds for both players |
| `sharp_growth` | Matching constant-factor squared bounds for Black in $Q_m$ |
| `white_exact` | Exact minimum graph cardinality for White in both families |

[Challenge.lean](Challenge.lean) independently states the definitions and
all nine targets, with deliberate Comparator proof holes.
[Solution.lean](Solution.lean) imports the complete proofs.

## Verification

Lean v4.35.0, Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

```sh
lake exe cache get
lake --wfail build Solution
lake env lean scripts/Audit.lean
lake env lean scripts/PortFidelity.lean
python3 scripts/check-fidelity.py
bash scripts/verify-comparator.sh
```

The [verification report](verification/REPORT.md) records the exact local
checks. `scripts/verify-comparator.sh --local-exports` runs an explicit
trusted-source comparison on macOS without Linux confinement. Palomar
runs its own pinned Linux workflow before accepting a submission.

## Provenance and license

The 5×5 base diagram is the endpoint of a line in Mehdi Mhalla and
Frédéric Prost's supplemental [Gardner analysis](https://membres-lig.imag.fr/prost/MiniChessResolution/).
Their paper [Gardner's Minichess Variant is solved](https://arxiv.org/abs/1307.7118)
already describes blocked positions and two-square defenses. The
parameterized graph bounds and exact White minimum are the mathematical
contribution studied here.

The chess piece primitives reproduce those in
[Formal Conjectures PR 5216](https://github.com/google-deepmind/formal-conjectures/pull/5216).
The generalized strip movement relation and all proofs are contained in
this repository. The exact original source hashes, extracted declarations
and audited port transformations are listed in
[source-provenance.json](source-provenance.json).

Licensed under [Apache 2.0](LICENSE).
