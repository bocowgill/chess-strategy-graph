# Explicit defense size in a family of Gardner-style chess positions

**Bo Cowgill**

## Setting

For $m\ge 0$ put $n=2m+5$. Cells are pairs of natural numbers in
the square $[2,n+1]^2$. A placement gives the optional piece at each
cell. A position adds the side to move. The starting diagrams defined
as `P` and `Q` have empty cells outside the square, and every transition
requires both endpoints to lie inside it. Thus the representation as
a total function on natural-number cell coordinates does not allow
off-board pieces to appear along a play from these starts.

The rules are the six ordinary piece movements, single pawn advances,
capture of opposing non-king pieces, and promotion to queen, rook,
bishop or knight. A legal move may not leave its own king attacked.
Checkmate is an attacked king of the side to move with no legal move.
Stalemate and infinite play have value draw. The model omits castling,
en passant, move-count and repetition termination, and automatic
dead-position draws.

At each even file there is a White pawn on rank 4 and a Black pawn
on rank 5. Black's other pieces are a pawn on e4 and a king on e6.
In the first position $P_m$, White has a king on e3, a bishop on c3,
and bishops on the even files $6,8,\ldots,2m+4$ of rank 2. In the
second $Q_m$, White has a king on d2, bishops on c3 and e3, and
bishops on the even files $8,10,\ldots,2m+4$ of rank 2. The second
family is used for the graph rate when $m\ge 1$. Black moves first
in both.

Fix a color $d$ and a root $p$. A finite set $G$ of full
positions with turn qualifies as a defense graph if it contains
$p$, has no checkmated $d$-turn position, retains at least one
legal successor at each nonterminal $d$-turn position, and includes
every legal successor at each opposing turn. In Lean this is
`Graph n d G` together with `p ∈ G`. Define $M_d(p)$ to be the
minimum cardinality of these sets when the class is nonempty.
No connectivity constraint is needed for the lower bound. The
qualifying graphs may include redundant vertices. The existence
of a finite graph permits choosing a legal in-graph action whenever
needed and extending it to a total legal policy at other live
positions. `CanHold.holds` proves this extension.

## Theorems

The same two rules are legal and avoid loss for every $m\ge0$
from either specified root. At an own turn, White tests for a
White bishop on c3 and moves to b2 if it is present, or from b2 to
c3 otherwise. Black tests for a Black king on e6 and moves to f6
if it is present, or from f6 to e6 otherwise. The Lean definition
`Rule.take` returns both coordinates from that one conditional. The move selector can be evaluated once and its pair retained. `Plays` quantifies over all
reachable paths respecting the rule at the selected color's turns
and permitting every opposing legal move. `uniform` proves this
claim. `drawnP` and `drawnQ` additionally give total legal nonloss
policies for each color, the latter for $m\ge1$.

The minimum Black graph satisfies
$$
6\binom{2m+1}{m}\le M_B(P_m)
\le 8n\binom n{m+1}
\qquad (m\ge0),
$$
$$
4m\binom{2m+1}{m-1}\le M_B(Q_m)
\le 8n\binom n{m+1}
\qquad(m\ge1).
$$

For the second family the formally checked sharper-rate statement is
$$
n4^n\le 7168M_B(Q_m)^2,
\qquad
M_B(Q_m)^2\le256n4^n.
$$
In particular $M_B(Q_m)=\Theta(\sqrt n\,2^n)$.
For $m\ge1$ the minimum White graph is
$$
M_W(P_m)=M_W(Q_m)=4n(n-4).
$$
The constructive upper bounds make all of these minima meaningful.

## Proof

### The separated regions

An even-file pawns pair is blocked vertically by its opposite-color
pawn. None of its diagonal forward squares on the opposing pawn's
rank contains an opposing piece. The additional pawn on e4 has Black's color. A White bishop at one of the dark squares of ranks 2 and 3
cannot break through rank 4. On any upward diagonal the rank 4 cell
on its ray is dark, so that cell holds its own pawn. All pieces have
to obey the full geometric move relation, including king safety.
The Black pawns on rank 5 guard the odd-file gaps on rank 4, even
if the pawn at e4 were removed. The e4 pawn additionally attacks
d3 and f3. These cells are excluded from the White king's region.

The Black king stays in the upper rectangle
$[2,n+1]\times[6,n+1]$. The White pawns on even files guard the
odd-file gaps of rank 5, with their own file occupied by an
opposing pawn. All steps within the upper rectangle are safe.
When a White king or bishop occupies e3, the e4 pawn cannot
advance. The pawn's two diagonal targets contain neither kind
of White piece in these configurations, so it cannot capture.

The proof formalizes the low placement as a king location and
a finite set of files for bishops. `Ready` requires the king to
be low, outside the two attacked cells, distinct from every
bishop, and every bishop file to be in range. `Fixed` adds an
occupant on e3. The modules `StripShape`, `StripGuard`,
`StripPawn`, `StripEffect` and `StripMoves` prove both the move
classification and the needed legal moves. When Black waits,
the fixed pawn wall confines all White responses. When White
waits, its bishop shuttles between c3 and b2 and the separate
occupant on e3 remains in place. Thus all Black responses stay
in the upper rectangle. `StripUpper` supplies finite closed
sets and `StripProgram` proves the literal rules follow them.

### Black lower bounds

Consider an arbitrary qualifying Black defense graph. On White
turns restrict attention to legal bishop and king moves keeping
e3 occupied. At a Black turn at least one upper-rectangle king
edge is available, so graph closure requires a legal successor.
The move classification implies that every such Black move
only changes the upper king location. After any chosen move
the graph contains all legal White successors. This argument
is formalized by `charged.turn`, `charged.force`, `charged.walk`
and `charged.slide` in `StripCharge`.

The dark squares in the two lower ranks form a path indexed by
file. A bishop can move to an empty adjacent dark site by a
diagonal step. For $k$ indistinguishable bishops moving on an
interval of $r$ sites, every $k$-subset is connected to
every other by single steps into empty neighbors. `Tokens.fill`
proves this by minimizing the sum of occupied indices in a
nonempty closed subset. Every occupied index with a free left
neighbor could be slid left to decrease the sum. Hence the
left-packed subset is in the closed set. The same argument
applies to its complement because each slide is reversible,
so a nonempty closed set contains every $k$-subset.

For $P_m$, keep the king at e3 and move the c3 bishop among the
three sites b2, c3 and d2. Independently the other $m$ bishops
occupy any $m$-subset of the $2m+1$ dark sites of files 6
through $n+1$. Thus there are at least
$3\binom{2m+1}{m}$ distinct lower placements. Each occurs with
both turns in the graph, since the required Black response
preserves the lower placement. The Black king location may
depend on all previous choices. Distinct lower placements or
turns nevertheless give distinct full vertices. This proves
the lower bound for $P_m$ through `count` and `lowerP`.

For $Q_m$, hold the two bishops on c3 and e3. The king can
move from d2 via e2 and f2 to g2. From there it visits the
$2m$ light squares, one in each file from 7 through $n+1$.
At each light square the $m-1$ extra bishops can occupy any
subset of that size on the $2m+1$ right-hand dark sites.
The same two-turn injection gives
$4m\binom{2m+1}{m-1}$ distinct full vertices. The formal
reachability steps are `cross` and `visit`, and the cardinal
bound is `lowerQ` in `StripGrowth`.

The guard at e3 is preserved throughout these counted legal
continuations. Therefore the argument works for all graphs
satisfying the exact closure clauses, without bounding the
defender's computation or fixing a particular Black policy.

### Black upper and asymptotic bounds

Use Black's waiting rule. There are at most two Black king
locations, two possible turns, $2n$ possible White king
locations, and $\binom n{m+1}$ possible sets of bishop files.
The pawn wall remains fixed. These configurations form a
closed safety graph of at most $8n\binom n{m+1}$ vertices
for either family with $m\ge1$, and for $P_0$ as well.

Let $C_m=\binom{2m}{m}$. The recurrence
$(m+1)C_{m+1}=2(2m+1)C_m$ yields
$$
(3m+1)C_m^2\le16^m\le 4mC_m^2 \quad(m\ge1).
$$
For the first inequality, after multiplying both sides of
the induction step by $(m+1)^2$, the comparison of coefficients
has slack $4m$. For the second it has slack $16(m+1)$.
The first also holds for $m=0$. The base cases follow from
$C_0=1, C_1=2$.

Using the adjacent binomial identities gives
$2\binom{2m+1}{m-1}\ge C_m$ for $m\ge1$ and
$\binom{n}{m+1}\le C_{m+3}$. Consequently the lower bound
implies $M_B(Q_m)\ge2m C_m$. Squaring and using the second
central-binomial inequality gives $M_B(Q_m)^2\ge m16^m$.
For $m\ge1$, $n=2m+5\le7m$ and $4^n=1024\,16^m$.
It follows that $n4^n\le7168M_B(Q_m)^2$.

For the upper bound use
$n\binom n{m+1}^{\!2}\le16^{m+3}$, which follows from
$n\le3(m+3)+1$ and the first central-binomial inequality.
Then
$$
\left(8n\binom n{m+1}\right)^2
\le64n\,16^{m+3}=256n4^n.
$$
`StripRate` proves these integer inequalities without use of
Stirling's formula or approximation.

### Exact White graph size

Against an arbitrary White graph, restrict Black to upper-rectangle
king moves. A legal White move changes the lower placement and
preserves its piece count. Since there is at least one bishop
and strictly more path sites than bishops plus the king, White
cannot be stalemated in these reachable lower configurations.
`StripMobile.available` proves this using adjacent vacant sites.
A path of upper king steps therefore forces storage of at least
one Black-turn lower placement at every king site.

For each upper-rectangle site $z$, count the distinct lower
placements stored at that site with Black and White to move,
calling their sum $c(z)$. Distinct labels recover the full
position including turn; hence the sum of costs is at most
the graph cardinality.

Any two neighboring king sites belong to a common $2\times2$
square for $m\ge1$. Its four sites are mutually adjacent.
`FourSites.Window.account` uses three rounds of visits and
one final delivery to show a site costs at least three,
and a site costing three forces each distinct neighbor to
cost at least five. Consequently
$c(z)+c(y)\ge8$ for any two neighboring sites. The proof
and its specialization to the legal king rectangle appear
in `FourSites`, `StripSquares` and `StripWindow`.

The upper rectangle has odd width $n$ and odd height $n-4$.
Both are at least three. Reserve a $3\times3$ corner, pair
the remaining sites in adjacent pairs along the residual ranks
and files, and in the corner pair six vertices and use the
remaining three mutually adjacent sites as a triangle. Each
pair costs at least eight. Summing the pair inequalities on
the triangle gives twice its cost at least 24, hence its cost
at least twelve. `StripTiles.tile` formalizes this argument
by induction extending an odd rectangle by two rows or columns.
Thus all graphs cost at least $4n(n-4)$. White's two bishop
positions, the $n(n-4)$ upper king sites, and two turns
give the matching graph. This proves `white_exact`.

## Interpretation and scope

The result measures a full state-labeled graph with turn and
opposing-move closure. It includes transposition sharing, and
the lower bounds are universal over qualifying graphs. The
one-query move selection is uniform in board size, using fixed
piece identities and fixed coordinates. Coordinate encoding,
access to the board, outputting a move or updated position,
and mathematical verification of the invariant all have costs.
The Lean code supplies a concrete rule and its semantics,
without a minimum program-size theorem or a standard-machine
time bound.

The base position $P_0$ has a published Gardner analysis
antecedent. The asymptotic comparison uses specified growing
positions with many same-color bishops. Reachability of the
large diagrams from a conventional opening is outside the result.
No claim is made about a fixed proof calculus, unrestricted proofs,
the time complexity of deciding arbitrary chess positions, or
the standard chess opening's game value.

Early compulsory repetition, move-count and dead-position
termination change the exact graph model. The verified claims
apply to the stated clock-free semantics. The strategically
simple nonloss rules remain interesting even though the exact
graph lower bounds for different terminal conventions require
their own theorems.

## Verification correspondence

The nine compared statements are `uniform`, `drawnP`, `drawnQ`,
`lowerP`, `lowerQ`, `upperP`, `upperQ`, `sharp_growth` and
`white_exact`. All are original W007 theorem statements with
their exact quantifiers preserved. `Challenge.lean` contains
an independent definition surface importing only Mathlib.
The standalone proof modules retain their original logic, with
the module mode and only the adaptations recorded in
`source-provenance.json`. The proofs require no external
game-solving data or precomputed graph of the family.
