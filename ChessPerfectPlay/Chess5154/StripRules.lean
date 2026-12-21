module

public import ChessPerfectPlay.Chess5154.StripPrimitives

@[expose] public section

/-!
# Gardner rules on arbitrary square boards with the lower left corner at b2
-/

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

def CanHold (n : ℕ) (d : Color) (p : Post) :=
  ∃ G, Graph n d G ∧ p ∈ G

/-- Play following a defense must answer every opposing move.
Both infinite play and stalemate count as safe. -/
def Holds (n : ℕ) (d : Color) (p : Post) :=
  ∃ f : Post → Post,
    (∀ a, a.turn = d → active n a → next n a (f a)) ∧
    ∀ z, Relation.ReflTransGen
      (fun a b ↦ next n a b ∧ (a.turn = d → f a = b)) p z →
        z.turn = d → ¬mated n z

theorem CanHold.holds {n : ℕ} {d : Color} {p : Post} (h : CanHold n d p) :
    Holds n d p := by
  classical
  obtain ⟨G,ok,mem⟩ := h
  have step (a : Post) : ∃ q, a.turn = d → active n a → next n a q ∧ (a ∈ G → q ∈ G) := by
    by_cases t : a.turn = d ∧ active n a
    · by_cases ins : a ∈ G
      · obtain ⟨q,atQ,yes⟩ := ok.own _ ins t.1 t.2
        exact ⟨q,fun _ _ ↦ ⟨yes,fun _ ↦ atQ⟩⟩
      obtain ⟨q,yes⟩ := t.2
      exact ⟨q,fun _ _ ↦ ⟨yes,fun bad ↦ (ins bad).elim⟩⟩
    exact ⟨a,fun eq act ↦ (t ⟨eq,act⟩).elim⟩
  choose f pick using step
  refine ⟨f,fun a t live ↦ (pick a t live).1,?_⟩
  intro z path
  apply ok.safe
  induction path with
  | refl => exact mem
  | @tail x y _ e ih =>
    by_cases t : x.turn = d
    · rw [←e.2 t]
      exact (pick x t ⟨y,e.1⟩).2 ih
    exact ok.all x ih t y e.1

end Chess.Strip
