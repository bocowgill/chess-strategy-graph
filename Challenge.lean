/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib

@[expose] public section

/-!
# A tiny strategy with an exponentially large explicit graph

We use Gardner-style chess on the odd square of side `n = 2*m + 5`,
files and ranks 2 through n+1. Pawns advance one square, capture
diagonally and promote to any non-pawn non-king piece. Castling,
en passant, move counters and compulsory repetition cutoffs are excluded.
Checkmate loses, stalemate and infinite legal play draw.

The starts P and Q are particular full placements with Black to move.
A graph is a finite set of full placements with turn. It must contain
the root, avoid the owner's checkmate, include a successor at each
live owner turn and every legal successor at each opposing turn.
Equal placements with equal turns are shared.

The rules white and black read one square under a board-access model
and move the selected bishop or king between two fixed squares. Plays
requires legality and safety at every reachable compliant own turn.
Holds allows arbitrary total legal policies. Graph.card counts full
vertices, independent of the defender's computational resources.
The size parameter is the board side length.
-/

namespace Chess

/-- The two players in a game of chess. -/
inductive Color
  | white
  | black
  deriving DecidableEq

/-- The opponent of a player. -/
def Color.other : Color → Color
  | .white => .black
  | .black => .white

/-- The six kinds of chess piece. -/
inductive PieceKind
  | king
  | queen
  | rook
  | bishop
  | knight
  | pawn
  deriving DecidableEq

/-- A chess piece has a color and a kind. -/
structure Piece where
  color : Color
  kind : PieceKind
  deriving DecidableEq

/-- Whether $x$ lies strictly between $a$ and $b$. -/
def StrictlyBetween (a b x : ℕ) : Prop :=
  min a b < x ∧ x < max a b

end Chess

namespace Chess.Strip

abbrev Cell := ℕ × ℕ
abbrev Grid := Cell → Option Piece

structure Post where
  board : Grid
  turn : Color

def side (m : ℕ) := 2*m+5

def rangeOK (n i : ℕ) := 2 ≤ i ∧ i ≤ n+1
def on (n : ℕ) (x : Cell) := rangeOK n x.1 ∧ rangeOK n x.2

def near (x y : Cell) :=
  x ≠ y ∧ Nat.dist x.1 y.1 ≤ 1 ∧ Nat.dist x.2 y.2 ≤ 1

def row (x y : Cell) := x.1 = y.1 ∨ x.2 = y.2
def slant (x y : Cell) := Nat.dist x.1 y.1 = Nat.dist x.2 y.2

def between (x y z : Cell) :=
  (x.1 = y.1 ∧ z.1 = x.1 ∧ StrictlyBetween x.2 y.2 z.2) ∨
  (x.2 = y.2 ∧ z.2 = x.2 ∧ StrictlyBetween x.1 y.1 z.1) ∨
  (slant x y ∧ slant x z ∧ StrictlyBetween x.1 y.1 z.1 ∧ StrictlyBetween x.2 y.2 z.2)

def free (b : Grid) (x y : Cell) := ∀ z, between x y z → b z = none

def direction (d : Color) (i j : ℕ) : Prop :=
  Color.casesOn (motive := fun _ => Prop) d (j = i + 1) (i = j + 1)

def pawnAttack (d : Color) (x y : Cell) :=
  Nat.dist x.1 y.1 = 1 ∧ direction d x.2 y.2

def attacks (b : Grid) (v : Piece) (x y : Cell) :=
  match v.kind with
  | .king => near x y
  | .bishop => x ≠ y ∧ slant x y ∧ free b x y
  | .rook => x ≠ y ∧ row x y ∧ free b x y
  | .queen => x ≠ y ∧ (row x y ∨ slant x y) ∧ free b x y
  | .knight =>
    (Nat.dist x.1 y.1 = 1 ∧ Nat.dist x.2 y.2 = 2) ∨
    (Nat.dist x.1 y.1 = 2 ∧ Nat.dist x.2 y.2 = 1)
  | .pawn => pawnAttack v.color x y

def threat (b : Grid) (d : Color) :=
  ∃ k, b k = some ⟨d,.king⟩ ∧
    ∃ x v, b x = some v ∧ v.color = d.other ∧ attacks b v x k

def motion (b : Grid) (v : Piece) (x y : Cell) :=
  if v.kind = .pawn then
    direction v.color x.2 y.2 ∧
    ((x.1 = y.1 ∧ b y = none) ∨ (Nat.dist x.1 y.1 = 1 ∧ b y ≠ none))
  else attacks b v x y

def allowed (b : Grid) (d : Color) (y : Cell) :=
  ∀ v, b y = some v → v.color = d.other ∧ v.kind ≠ .king

def validKind (n : ℕ) (v : Piece) (y : Cell) (k : PieceKind) :=
  if v.kind = .pawn ∧ y.2 = (if v.color = .white then n+1 else 2) then
    k ≠ .pawn ∧ k ≠ .king
  else k = v.kind

def update (b : Grid) (x y : Cell) (v : Piece) : Grid :=
  fun s ↦ if s = y then some v else if s = x then none else b s

/-- An edge, with the target kind recording any promotion. -/
def next (n : ℕ) (p q : Post) :=
  ∃ x y v k, on n x ∧ on n y ∧ x ≠ y ∧
    p.board x = some v ∧ v.color = p.turn ∧ allowed p.board p.turn y ∧
    motion p.board v x y ∧ validKind n v y k ∧
    q.board = update p.board x y ⟨v.color,k⟩ ∧ q.turn = p.turn.other ∧
    ¬threat q.board p.turn

def active (n : ℕ) (p : Post) := ∃ q, next n p q

def mated (n : ℕ) (p : Post) := threat p.board p.turn ∧ ¬active n p

/-- Finite state-labelled safety graph, with choices left implicit. -/
structure Graph (n : ℕ) (d : Color) (G : Finset Post) : Prop where
  safe : ∀ p ∈ G, p.turn = d → ¬mated n p
  own : ∀ p ∈ G, p.turn = d → active n p → ∃ q ∈ G, next n p q
  all : ∀ p ∈ G, p.turn ≠ d → ∀ q, next n p q → q ∈ G

/-- Play following a defense must answer every opposing move.
Both infinite play and stalemate count as safe. -/
def Holds (n : ℕ) (d : Color) (p : Post) :=
  ∃ f : Post → Post,
    (∀ a, a.turn = d → active n a → next n a (f a)) ∧
    ∀ z, Relation.ReflTransGen
      (fun a b ↦ next n a b ∧ (a.turn = d → f a = b)) p z →
        z.turn = d → ¬mated n z

def slot (i : ℕ) : Cell := (i,2+i%2)
def wall (n : ℕ) (r : ℕ) (s : Cell) := rangeOK n s.1 ∧ s.1%2 = 0 ∧ s.2 = r

def stopper : Cell := (5,4)
def gate : Cell := (5,3)

structure Camp where
  king : Cell
  men : Finset ℕ
  deriving DecidableEq

def bishop (w : Camp) (s : Cell) := s.1 ∈ w.men ∧ s = slot s.1

instance (n i : ℕ) : Decidable (rangeOK n i) := by unfold rangeOK; infer_instance
instance (n r : ℕ) (s : Cell) : Decidable (wall n r s) := by unfold wall; infer_instance
instance (w : Camp) (s : Cell) : Decidable (bishop w s) := by unfold bishop; infer_instance

def wk : Piece := ⟨.white,.king⟩
def wb : Piece := ⟨.white,.bishop⟩
def wp : Piece := ⟨.white,.pawn⟩
def bp : Piece := ⟨.black,.pawn⟩
def bk : Piece := ⟨.black,.king⟩

def lower (w : Camp) (s : Cell) : Option Piece :=
  if s = w.king then some wk else if bishop w s then some wb else none

def pawns (n : ℕ) (s : Cell) : Option Piece :=
  if wall n 4 s then some wp
  else if wall n 5 s ∨ s = stopper then some bp
  else none

def board (n : ℕ) (w : Camp) (z : Cell) : Grid := fun s ↦
  if s.2 ≤ 3 then lower w s
  else if s = z then some bk
  else pawns n s

def state (n : ℕ) (w : Camp) (z : Cell) (d : Color) : Post := ⟨board n w z,d⟩

def add (b : Camp) (s : Finset ℕ) : Camp := ⟨b.king,b.men ∪ s⟩

def left (i : ℕ) : Camp := ⟨gate,{i}⟩
def guard (a : Cell) : Camp := ⟨a,{3,5}⟩

def extras (start k : ℕ) := (Finset.range k).image fun j ↦ start+2*j

def first (m : ℕ) := add (left 3) (extras 6 m)
def second (m : ℕ) := add (guard (4,2)) (extras 8 (m-1))
def P (m : ℕ) := state (side m) (first m) (5,6) .black
def Q (m : ℕ) := state (side m) (second m) (5,6) .black

def bound (n : ℕ) (d : Color) (p : Post) (k : ℕ) :=
  ∃ G, Graph n d G ∧ p ∈ G ∧ G.card ≤ k

structure Rule where
  piece : Piece
  a : Cell
  b : Cell

def Rule.take (r : Rule) (p : Post) : Cell × Cell :=
  if p.board r.a = some r.piece then (r.a,r.b) else (r.b,r.a)

def Rule.play (r : Rule) (p : Post) : Post :=
  ⟨update p.board (r.take p).1 (r.take p).2 r.piece,p.turn.other⟩

def white : Rule := ⟨wb,slot 3,slot 2⟩
def black : Rule := ⟨bk,(5,6),(6,6)⟩

def Follows (n : ℕ) (r : Rule) (a b : Post) :=
  next n a b ∧ (a.turn = r.piece.color → b = r.play a)

def Plays (n : ℕ) (r : Rule) (p : Post) :=
  ∀ q, Relation.ReflTransGen (Follows n r) p q → q.turn = r.piece.color →
    next n q (r.play q) ∧ ¬mated n q

def exact (n : ℕ) (d : Color) (p : Post) (k : ℕ) :=
  bound n d p k ∧ ∀ G, Graph n d G → p ∈ G → k ≤ G.card

/-- The same two fixed one-test rules avoid their own mate after every compliant play. -/
theorem uniform (m : ℕ) :
    (Plays (side m) white (P m) ∧ Plays (side m) black (P m)) ∧
    (Plays (side m) white (Q m) ∧ Plays (side m) black (Q m)) := by
  sorry

/-- Both players can guarantee nonloss from the first diagram. -/
theorem drawnP (m : ℕ) : Holds (side m) .white (P m) ∧ Holds (side m) .black (P m) := by
  sorry

/-- Both players can guarantee nonloss from the second diagram for positive m. -/
theorem drawnQ {m : ℕ} (hm : 1 ≤ m) : Holds (side m) .white (Q m) ∧ Holds (side m) .black (Q m) := by
  sorry

/-- Every complete Black defense from P has at least the indicated number of vertices. -/
theorem lowerP {m : ℕ} {G : Finset Post} (ok : Graph (side m) .black G) (mem : P m ∈ G) :
    6 * (2*m+1).choose m ≤ G.card := by
  sorry

/-- Every complete Black defense from Q has at least the indicated number of vertices. -/
theorem lowerQ {m : ℕ} {G : Finset Post} (hm : 1 ≤ m) (ok : Graph (side m) .black G) (mem : Q m ∈ G) :
    4*m * (2*m+1).choose (m-1) ≤ G.card := by
  sorry

/-- Explicit graph upper bounds for both sides from P. -/
theorem upperP (m : ℕ) :
    bound (side m) .black (P m) (8*side m*(side m).choose (m+1)) ∧
    bound (side m) .white (P m) (4*side m*(side m-4)) := by
  sorry

/-- Explicit graph upper bounds for both sides from Q for positive m. -/
theorem upperQ {m : ℕ} (hm : 1 ≤ m) :
    bound (side m) .black (Q m) (8*side m*(side m).choose (m+1)) ∧
    bound (side m) .white (Q m) (4*side m*(side m-4)) := by
  sorry

/-- Matching squared integer bounds for the minimum Black graph, with uniform constants. -/
theorem sharp_growth {m : ℕ} (hm : 1 ≤ m) :
    (∃ G, Graph (side m) .black G ∧ Q m ∈ G ∧ G.card^2 ≤ 256 * (side m * 4^side m)) ∧
    (∀ G, Graph (side m) .black G → Q m ∈ G → side m * 4^side m ≤ 7168 * G.card^2) := by
  sorry

/-- The exact minimum White graph cardinality in both families for positive m. -/
theorem white_exact {m : ℕ} (hm : 1 ≤ m) :
    exact (side m) .white (P m) (4*side m*(side m-4)) ∧
    exact (side m) .white (Q m) (4*side m*(side m-4)) := by
  sorry

end Chess.Strip
