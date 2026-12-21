module

public import ChessPerfectPlay.Chess5154.StripGuard

@[expose] public section

/-!
# No pawn crosses while e3 is occupied
-/

namespace Chess.Strip

variable {n : ℕ} {w : Camp} {x y s z : Cell}

theorem pawnWhite (h : high n z) (r : wall n 4 x)
    (dst : allowed (board n w z) .white y) (go : motion (board n w z) wp x y) : False := by
  have a := r.2.2
  simp only [motion,wp,ite_true,direction] at go
  obtain ⟨t,⟨e,empty⟩|⟨diag,full⟩⟩ := go
  · have wall' : wall n 5 y := ⟨e ▸ r.1,by rw [←e]; exact r.2.1,by omega⟩
    rw [on_black_pawn h (.inl wall')] at empty
    contradiction
  obtain ⟨⟨c,k⟩,on⟩ := Option.ne_none_iff_exists'.mp full
  have col : c = .black := (dst _ on).1
  subst c
  have f := r.2.1
  unfold Nat.dist at diag
  rcases of_black on with ⟨rfl,_⟩|⟨s|rfl,_⟩
  · have := h.2.1; omega
  · have := s.2.1; omega
  simp only [stopper] at t
  omega

theorem Fixed.occupied (g : Ready n w) (fixed : Fixed w) (z : Cell) :
    board n w z gate ≠ none := by
  rcases fixed with eq|b
  · rw [←eq,on_king g]; simp
  rw [on_slot g b]; simp

theorem pawnBlack (g : Ready n w) (fixed : Fixed w) (h : high n z)
    (r : wall n 5 x ∨ x = stopper)
    (dst : allowed (board n w z) .black y) (go : motion (board n w z) bp x y) : False := by
  simp only [motion,bp,ite_true,direction] at go
  obtain ⟨t,⟨e,empty⟩|⟨diag,full⟩⟩ := go
  · rcases r with s|rfl
    · have a := s.2.2
      have below : wall n 4 y := ⟨e ▸ s.1,by rw [←e]; exact s.2.1,by omega⟩
      rw [on_white_pawn h below] at empty
      contradiction
    have eq : y = gate := Prod.ext e.symm (by simp only [stopper] at t; simp [gate]; omega)
    exact fixed.occupied g z (eq ▸ empty)
  obtain ⟨⟨c,k⟩,on⟩ := Option.ne_none_iff_exists'.mp full
  have col : c = .white := (dst _ on).1
  subst c
  have info : (3 < y.2 ∧ y.1 % 2 ≠ 0) ∨ hazard y := by
    unfold hazard
    unfold Nat.dist at diag
    rcases r with s|rfl
    · have := s.2; omega
    simp only [stopper] at t diag
    omega
  rcases of_white on with ⟨rfl,_⟩|⟨b,_⟩|⟨r,_⟩
  · have := (info.resolve_right g.clear).1; have := g.king.2.2; omega
  · have := (info.resolve_right b.never).1; have := (g.lowB b).2.2; omega
  have := r.2
  unfold hazard at info
  omega

theorem kingWhite (h : high n z) (start : low n x)
    (endPt : on n y) (dst : allowed (board n w z) .white y)
    (step : near x y) (safe : ¬threat (update (board n w z) x y wk) .white) :
    low n y ∧ ¬hazard y := by
  have a := start.2.2
  have d := step.2.2
  unfold Nat.dist at d
  have l : low n y := by
    refine ⟨endPt.1,endPt.2.1,?_⟩
    by_contra! through
    have edge : y.2 = 4 := by omega
    by_cases even : y.1 % 2 = 0
    · exact (no_touch (v := wp) dst (on_white_pawn h ⟨endPt.1,even,edge⟩ _)).elim
    obtain ⟨u,pawn,f⟩ := guarded endPt.1 even 5
    have rank := pawn.2.2
    apply safe
    refine ⟨y,by simp [update,wk],u,bp,?_,rfl,f,by change u.2 = y.2+1; omega⟩
    have ne : u ≠ x := fun e ↦ by subst x; omega
    have diff : u ≠ y := fun e ↦ by subst y; omega
    simp [update,ne,diff,on_black_pawn h (.inl pawn)]
  refine ⟨l,?_⟩
  rintro ⟨level,f⟩
  have nx : stopper ≠ x := by rintro rfl; simp [stopper] at a
  have ny : stopper ≠ y := by rintro rfl; simp [stopper] at level
  apply safe
  refine ⟨y,by simp [update,wk],stopper,bp,?_,rfl,?_,?_⟩
  · simp [update,nx,ny,on_black_pawn h (.inr rfl)]
  · simp only [stopper,Nat.dist]; omega
  change 4 = y.2+1; omega


theorem kingBlack (h : high n z) (endPt : on n y)
    (dst : allowed (board n w z) .black y) (step : near z y)
    (safe : ¬threat (update (board n w z) z y bk) .black) :
    high n y := by
  have a := h.2.1
  have d := step.2.2
  unfold Nat.dist at d
  refine ⟨endPt.1,?_,endPt.2.2⟩
  by_contra! through
  have edge : y.2 = 5 := by omega
  by_cases even : y.1%2 = 0
  · exact no_touch (v := bp) dst (on_black_pawn h (.inl ⟨endPt.1,even,edge⟩) _)
  obtain ⟨u,pawn,f⟩ := guarded endPt.1 even 4
  have rank := pawn.2.2
  apply safe
  refine ⟨y,by simp [update,bk],u,wp,?_,rfl,f,by change y.2 = u.2+1; omega⟩
  have ne : u ≠ z := fun e ↦ by subst z; omega
  have diff : u ≠ y := fun e ↦ by subst y; omega
  simp [update,ne,diff,on_white_pawn h pawn]

theorem bishopWhite (g : Ready n w) (h : high n z)
    (start : bishop w x) (endPt : on n y) (dst : allowed (board n w z) .white y)
    (step : attacks (board n w z) wb x y) :
    low n y ∧ y = slot y.1 := by
  obtain ⟨edge,color⟩ := stops g h start endPt step
  have l : low n y := by
    refine ⟨endPt.1,endPt.2.1,?_⟩
    by_contra! through
    have row : y.2 = 4 := by omega
    have file : y.1%2 = 0 := by unfold dark at color; omega
    exact no_touch (v := wp) dst (on_white_pawn h ⟨endPt.1,file,row⟩ _)
  exact ⟨l,low_dark l color⟩

end Chess.Strip
