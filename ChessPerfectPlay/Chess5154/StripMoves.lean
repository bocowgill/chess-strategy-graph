module

public import ChessPerfectPlay.Chess5154.StripEffect

@[expose] public section

/-!
# The full universal move cases in the barrier families
-/

namespace Chess.Strip

variable {n i j : ℕ} {w : Camp} {x y z : Cell} {q : Post}

theorem Post.identify {a b : Post} (board : a.board = b.board) (turn : a.turn = b.turn) :
    a = b := by cases a; cases b; simp_all

theorem blackOnly (g : Ready n w) (fixed : Fixed w) (h : high n z)
    (step : next n (state n w z .black) q) :
    ∃ y, high n y ∧ near z y ∧ q = state n w y .white := by
  obtain ⟨x,y,⟨c,t⟩,k,_,endPt,ne,atX,col,dst,move,pr,e,u,safe⟩ := step
  change c = Color.black at col
  subst c
  simp only [state] at atX dst move pr e u safe
  rcases of_black atX with ⟨rfl,rfl⟩|⟨r,rfl⟩
  · simp only [validKind,reduceCtorEq,false_and,ite_false] at pr
    subst k
    have go : near x y := move
    rw [e] at safe
    have up := kingBlack h endPt dst go safe
    exact ⟨_,up,go,Post.identify (e.trans (newBlack h up ne _).symm) u⟩
  exact (pawnBlack g fixed h r dst move).elim

theorem whiteOnly (g : Ready n w) (h : high n z)
    (step : next n (state n w z .white) q) :
    ∃ a, Ready n a ∧ a.men.card = w.men.card ∧ q = state n a z .black := by
  obtain ⟨x,y,⟨c,t⟩,k,_,endPt,ne,atX,col,dst,move,pr,e,u,safe⟩ := step
  change c = Color.white at col
  subst c
  simp only [state] at atX dst move pr e u safe
  rcases of_white atX with ⟨eq,rfl⟩|⟨b,rfl⟩|⟨r,rfl⟩
  · subst x
    simp only [validKind,reduceCtorEq,false_and,ite_false] at pr
    subst k
    rw [e] at safe
    obtain ⟨l,off⟩ := kingWhite h g.king endPt dst move safe
    have no : ¬bishop w y := fun a ↦ no_touch (v := wb) dst (on_slot g a z)
    exact ⟨moveK w y,kingReady g l off no,rfl,
      Post.identify (e.trans (newKing g l ne).symm) u⟩
  · simp only [validKind,reduceCtorEq,false_and,ite_false] at pr
    subst k
    obtain ⟨l,slotY⟩ := bishopWhite g h b endPt dst move
    have slide : Slide n w x.1 y.1 := by
      refine ⟨b.1,l.1,fun yes ↦ no_touch (v := wb) dst (on_slot g ⟨yes,slotY⟩ z),?_⟩
      intro eq
      have same := eq.trans slotY.symm
      exact no_touch (v := wk) dst (by rw [←same,on_king g])
    have effect := newBishop (z := z) g slide
    rw [←b.2,←slotY] at effect
    exact ⟨_,slide.ready g,slide.count,Post.identify (e.trans effect.symm) u⟩
  exact (pawnWhite h r dst move).elim

theorem blackStep (g : Ready n w) (a : high n z) (h : high n y) (step : near z y) :
    next n (state n w z .black) (state n w y .white) :=
  ⟨z,y,bk,.king,a.on,h.on,step.1,on_black a w,rfl,
    by simp [state,allowed,emptyTop h step.1],step,by simp [validKind,bk],
    newBlack a h step.1 w,rfl,g.black h⟩

theorem whiteKing (large : 5 ≤ n) (g : Ready n w) (a : high n z)
    (l : low n y) (safe : ¬hazard y) (freeY : ¬bishop w y) (step : near w.king y) :
    next n (state n w z .white) (state n (moveK w y) z .black) := by
  have vacant : board n w z y = none := by simp [board,l.2.2,lower,step.1.symm,freeY]
  exact ⟨w.king,y,wk,.king,g.king.on large,l.on large,step.1,on_king g z,rfl,
    by simp [state,allowed,vacant],step,by simp [validKind,wk],
    newKing g l step.1,rfl,(kingReady g l safe freeY).white a⟩

theorem bishopStep (large : 5 ≤ n) (g : Ready n w) (a : high n z)
    (h : Slide n w i j) (adj : Nat.dist i j = 1) :
    next n (state n w z .white) (state n (moveB w i j) z .black) := by
  have fromSlot : bishop w (slot i) := ⟨h.fromFile,rfl⟩
  have toSlot : low n (slot j) := ⟨h.toFile,by simp only [slot]; omega,by simp only [slot]; omega⟩
  have diff : slot i ≠ slot j := fun e ↦ h.ne (congrArg Prod.fst e)
  have vacant : board n w z (slot j) = none := by
    have l := toSlot.2.2
    have miss : ¬bishop w (slot j) := fun b ↦ h.empty b.1
    simp only [board,ite_eq_left l,lower,ite_eq_right h.apart.symm,ite_eq_right miss]
  refine ⟨_,_,wb,.bishop,(g.lowB fromSlot).on large,toSlot.on large,diff,on_slot g fromSlot z,
    rfl,by simp [allowed,state,vacant],?_,by simp [validKind,wb],newBishop g h,rfl,
    (h.ready g).white a⟩
  change slot i ≠ slot j ∧ slant (slot i) (slot j) ∧ free (board n w z) (slot i) (slot j)
  refine ⟨diff,?_,?_⟩
  · simp only [slot,slant,Nat.dist] at adj ⊢; omega
  intro s seg
  simp only [between,slot,StrictlyBetween,Nat.dist] at adj seg
  rcases seg with e|e|e <;> exfalso <;> omega

end Chess.Strip
