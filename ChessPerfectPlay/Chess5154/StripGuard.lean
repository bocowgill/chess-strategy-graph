module

public import ChessPerfectPlay.Chess5154.StripShape

@[expose] public section

/-!
# A guarded cut blocks all diagonal crossings, including long rays
-/

namespace Chess.Strip

variable {n : ℕ} {w : Camp} {x y s z : Cell} {k : PieceKind}

theorem diag_color (tint : dark x) (h : slant x y) : dark y := by
  unfold dark at *
  unfold slant Nat.dist at h
  omega

theorem crossing (l : low n x) (tint : dark x) (inY : on n y)
    (diag : slant x y) (far : 4 < y.2) :
    ∃ s, between x y s ∧ wall n 4 s := by
  have a := l.2.2
  obtain ⟨a₁,b₁⟩ := l.1
  obtain ⟨a₂,b₂⟩ := inY.1
  have h := diag
  unfold slant Nat.dist at h
  unfold dark at tint
  by_cases dir : x.1 ≤ y.1
  · refine ⟨(x.1 + (4-x.2),4),.inr (.inr ⟨diag,?_,?_,?_⟩),?_⟩ <;>
      simp only [slant,Nat.dist,StrictlyBetween,wall,rangeOK,and_true] <;> omega
  refine ⟨(x.1 - (4-x.2),4),.inr (.inr ⟨diag,?_,?_,?_⟩),?_⟩ <;>
    simp only [slant,Nat.dist,StrictlyBetween,wall,rangeOK,and_true] <;> omega

theorem stops (g : Ready n w) (h : high n z) (start : bishop w x) (endPt : on n y)
    (attack : attacks (board n w z) wb x y) : y.2 ≤ 4 ∧ dark y := by
  have ray : x ≠ y ∧ slant x y ∧ free (board n w z) x y := attack
  refine ⟨?_,diag_color start.tint ray.2.1⟩
  by_contra! far
  obtain ⟨s,mid,white⟩ := crossing (g.lowB start) start.tint endPt ray.2.1 far
  have yes := ray.2.2 s mid
  rw [on_white_pawn h white] at yes
  contradiction

theorem Ready.white (g : Ready n w) (t : high n z) : ¬threat (board n w z) .white := by
  rintro ⟨u,king,x,⟨c,k⟩,src,col,hit⟩
  change c = Color.black at col
  subst c
  have e : u = w.king := by simpa using of_white king
  subst u
  have small := g.king.2.2
  rcases of_black src with ⟨rfl,rfl⟩|⟨r|rfl,rfl⟩
  · have big := t.2.1
    have d : Nat.dist x.2 w.king.2 ≤ 1 := hit.2.2
    unfold Nat.dist at d
    omega
  · have a : x.2 = w.king.2 + 1 := hit.2
    have := r.2.2
    omega
  have a : 4 = w.king.2 + 1 := hit.2
  have d : Nat.dist 5 w.king.1 = 1 := hit.1
  unfold Nat.dist at d
  exact g.clear (by unfold hazard; omega)

theorem Ready.black (g : Ready n w) (h : high n z) : ¬threat (board n w z) .black := by
  rintro ⟨u,king,x,⟨c,k⟩,src,col,hit⟩
  change c = Color.white at col
  subst c
  obtain rfl : u = z := by simpa using of_black king
  have big := h.2.1
  rcases of_white src with ⟨eq,rfl⟩|⟨b,rfl⟩|⟨r,rfl⟩
  · subst x
    have small := g.king.2.2
    have d : Nat.dist w.king.2 u.2 ≤ 1 := hit.2.2
    unfold Nat.dist at d
    omega
  · have := (stops g h b h.on hit).1
    omega
  have a := r.2.2
  have e : u.2 = x.2 + 1 := hit.2
  omega

theorem guarded (r : rangeOK n y.1) (odd : y.1%2 ≠ 0) (i : ℕ) :
    ∃ s, wall n i s ∧ Nat.dist s.1 y.1 = 1 := by
  refine ⟨(y.1-1,i),?_⟩
  have large : 3 ≤ y.1 := by have := r.1; omega
  simp only [wall,rangeOK,Nat.dist,and_true] at r ⊢
  omega

theorem no_touch {v : Piece} (ok : allowed (board n w z) v.color y)
    (own : board n w z y = some v) : False := by
  have h := (ok _ own).1
  cases e : v.color <;> rw [e] at h <;> contradiction

theorem low_open (l : low n y) (ok : allowed (board n w z) .white y) :
    board n w z y = none := by
  cases e : board n w z y with
  | none => rfl
  | some v =>
    have f := (ok v e).1
    simp only [board,ite_eq_left l.2.2,lower] at e
    split_ifs at e <;> cases e <;> contradiction

end Chess.Strip
