module

public import ChessPerfectPlay.Chess5154.StripFamilies

@[expose] public section

/-!
# Single occupancy test per move, uniform in the board size
-/

namespace Chess.Strip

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

/-- A literal program on the relevant histories. Off-policy histories outside
the invariant are not constrained by the program. -/
structure Executes (n : ℕ) (r : Rule) (p : Post) (G : Finset Post) : Prop where
  start : p ∈ G
  graph : Graph n r.piece.color G
  follows : ∀ q ∈ G, q.turn = r.piece.color → next n q (r.play q) ∧ r.play q ∈ G

def Follows (n : ℕ) (r : Rule) (a b : Post) :=
  next n a b ∧ (a.turn = r.piece.color → b = r.play a)

def Plays (n : ℕ) (r : Rule) (p : Post) :=
  ∀ q, Relation.ReflTransGen (Follows n r) p q → q.turn = r.piece.color →
    next n q (r.play q) ∧ ¬mated n q

variable {n k : ℕ} {w : Camp} {z : Cell} {r : Rule} {p : Post} {G : Finset Post}

theorem Executes.plays (h : Executes n r p G) : Plays n r p := by
  intro q trail t
  have inG : q ∈ G := by
    clear t
    induction trail with
    | refl => exact h.start
    | @tail a b _ e ih =>
      by_cases own : a.turn = r.piece.color
      · rw [e.2 own]
        exact (h.follows _ ih own).2
      exact h.graph.all _ ih own b e.1
  exact ⟨(h.follows _ inG t).1,h.graph.safe _ inG t⟩

theorem runB (large : 5 ≤ n) (g : Ready n w) (m : z ∈ pair) (d : Color) :
    Executes n black (state n w z d) (stage n (lounge n w.men.card) pair) := by
  refine ⟨enter (lounge_mem.mpr ⟨g,rfl⟩) m,defenseB large _,?_⟩
  intro q hit turn
  obtain ⟨u,a,y,b,c,rfl⟩ := unpack hit
  change c = .black at turn
  subst c
  have ready := (lounge_mem.mp a).1
  have atE : high n (5,6) := by simp [high,rangeOK]; omega
  have atF : high n (6,6) := by simp [high,rangeOK]; omega
  have dist : (5,6) ≠ ((6,6) : Cell) := by decide
  simp only [pair,Finset.mem_insert,Finset.mem_singleton] at b
  rcases b with rfl|rfl
  · have eq : black.play (state n u (5,6) .black) = state n u (6,6) .white := by
      refine Post.identify ?_ rfl
      simp only [black,Rule.play,Rule.take,state,on_black atE,ite_true]
      exact (newBlack atE atF dist u).symm
    rw [eq]
    exact ⟨blackStep ready atE atF (by simp [near,Nat.dist]),enter a (by decide)⟩
  have eq : black.play (state n u (6,6) .black) = state n u (5,6) .white := by
    refine Post.identify ?_ rfl
    simp only [black,Rule.play,Rule.take,state,emptyTop atE dist.symm,
      reduceCtorEq,ite_false]
    exact (newBlack atF atE dist.symm u).symm
  rw [eq]
  exact ⟨blackStep ready atF atE (by simp [near,Nat.dist]),enter a (by decide)⟩

theorem runW (large : 5 ≤ n) (g : Ready n w) (fixed : Fixed w)
    (step : Slide n w 3 2) (u : high n z) (d : Color) :
    Executes n white (state n w z d) (stage n {w,moveB w 3 2} (rect n)) := by
  refine ⟨enter (Finset.mem_insert_self ..) (rect_mem.mpr u),defenseW large (shuttle g fixed step),?_⟩
  intro q hit turn
  obtain ⟨v,a,y,b,c,rfl⟩ := unpack hit
  change c = .white at turn
  subst c
  have up := rect_mem.mp b
  rcases Finset.mem_insert.mp a with rfl|atV
  · have eq : white.play (state n v y .white) = state n (moveB v 3 2) y .black := by
      refine Post.identify ?_ rfl
      have onB : board n v y (slot 3) = some wb := on_slot g ⟨step.fromFile,rfl⟩ _
      simp only [white,Rule.play,Rule.take,state,onB,ite_true]
      exact (newBishop g step).symm
    rw [eq]
    exact ⟨bishopStep large g up step (by decide),enter (by simp) b⟩
  rw [Finset.mem_singleton.mp atV]
  obtain ⟨back,eq⟩ := step.undo g
  have play : white.play (state n (moveB w 3 2) y .white) = state n w y .black := by
    refine Post.identify ?_ rfl
    have free : board n (moveB w 3 2) y (slot 3) = none := by
      rw [newBishop g step]
      simp [update,slot]
    simp only [white,Rule.play,Rule.take,state,free,reduceCtorEq,ite_false]
    have e := newBishop (z := y) (step.ready g) back
    rw [eq] at e
    exact e.symm
  rw [play]
  have ret := bishopStep large (step.ready g) up back (by decide)
  rw [eq] at ret
  exact ⟨ret,enter (Finset.mem_insert_self ..) b⟩

theorem uniform (m : ℕ) :
    (Plays (side m) white (P m) ∧ Plays (side m) black (P m)) ∧
    (Plays (side m) white (Q m) ∧ Plays (side m) black (Q m)) := by
  have atE : (5,6) ∈ pair := by decide
  exact ⟨⟨(runW (big m) (first_ready m) (Or.inl rfl) (slide_first m) (highE m) .black).plays,
      (runB (big m) (first_ready m) atE .black).plays⟩,
    ⟨(runW (big m) (second_ready m) ((guard_anchor (big m)).locked _)
       (slide_second m) (highE m) .black).plays,
      (runB (big m) (second_ready m) atE .black).plays⟩⟩

end Chess.Strip
