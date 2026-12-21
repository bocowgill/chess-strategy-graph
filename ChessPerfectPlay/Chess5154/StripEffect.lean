module

public import ChessPerfectPlay.Chess5154.StripPawn

@[expose] public section

/-!
# Effects of the three permitted kinds of quiet moves
-/

namespace Chess.Strip

variable {n i j : ℕ} {w : Camp} {x y z s : Cell}

def moveK (w : Camp) (y : Cell) : Camp := ⟨y,w.men⟩

def moveB (w : Camp) (i j : ℕ) : Camp := ⟨w.king,insert j (w.men.erase i)⟩

theorem kingReady (g : Ready n w) (l : low n y) (off : ¬hazard y) (openY : ¬bishop w y) :
    Ready n (moveK w y) := ⟨l,off,g.inside,openY⟩

theorem newKing (g : Ready n w) (l : low n y) (ne : w.king ≠ y) :
    board n (moveK w y) z = update (board n w z) w.king y wk := by
  funext u
  by_cases dst : u = y
  · simp [dst,board,lower,moveK,l.2.2,update]
  by_cases src : u = w.king
  · have no : ¬bishop (moveK w y) w.king := g.empty
    rw [src,board,ite_eq_left g.king.2.2,lower,ite_eq_right (show w.king ≠ (moveK w y).king from ne),
      ite_eq_right no,update,ite_eq_right ne,ite_eq_left rfl]
  rw [update,ite_eq_right dst,ite_eq_right src,board,board]
  have same : lower (moveK w y) u = lower w u := by
    rw [lower,lower,ite_eq_right (show u ≠ (moveK w y).king from dst),ite_eq_right src]
    rfl
  rw [same]

structure Slide (n : ℕ) (w : Camp) (i j : ℕ) : Prop where
  fromFile : i ∈ w.men
  toFile : rangeOK n j
  empty : j ∉ w.men
  apart : w.king ≠ slot j

theorem Slide.ne (h : Slide n w i j) : i ≠ j :=
  fun e ↦ h.empty (e ▸ h.fromFile)

theorem Slide.ready (h : Slide n w i j) (g : Ready n w) : Ready n (moveB w i j) := by
  constructor
  · exact g.king
  · exact g.clear
  · intro u h'
    rcases Finset.mem_insert.mp h' with rfl|old
    · exact h.toFile
    exact g.inside _ (Finset.mem_erase.mp old).2
  rintro ⟨mem,eq⟩
  change w.king = slot w.king.1 at eq
  rcases Finset.mem_insert.mp mem with new|old
  · exact h.apart (eq.trans (congrArg slot new))
  exact g.empty ⟨(Finset.mem_erase.mp old).2,eq⟩

theorem Slide.count (h : Slide n w i j) :
    (moveB w i j).men.card = w.men.card := by
  simp only [moveB]
  rw [Finset.card_insert_of_notMem (by simp [h.empty]),Finset.card_erase_of_mem h.fromFile]
  have := Finset.card_pos.mpr ⟨_,h.fromFile⟩
  omega

theorem newBishop (g : Ready n w) (h : Slide n w i j) :
    board n (moveB w i j) z = update (board n w z) (slot i) (slot j) wb := by
  funext u
  by_cases last : u = slot j
  · rw [last,on_slot (h.ready g) ⟨Finset.mem_insert_self ..,rfl⟩]
    simp [update]
  by_cases first : u = slot i
  · have different : slot i ≠ w.king := by
      intro eq
      have b : bishop w (slot i) := ⟨h.fromFile,rfl⟩
      exact g.empty (eq ▸ b)
    have a : ¬bishop (moveB w i j) (slot i) := by simp [bishop,slot,moveB,h.ne]
    have l : (slot i).2 ≤ 3 := by simp only [slot]; omega
    rw [update,ite_eq_right last,ite_eq_left first,first,board,ite_eq_left l,lower,ite_eq_right (show slot i ≠ (moveB w i j).king from different),ite_eq_right a]
  have same : bishop (moveB w i j) u ↔ bishop w u := by
    by_cases f : u = slot u.1
    · have a : u.1 ≠ i := fun t ↦ first (f.trans (congrArg slot t))
      have b : u.1 ≠ j := fun t ↦ last (f.trans (congrArg slot t))
      simp [bishop,moveB,a,b]
    simp [bishop,f]
  simp only [board,lower,same,update,ite_eq_right last,ite_eq_right first,show (moveB w i j).king = w.king from rfl]

theorem emptyTop (h : high n y) (ne : z ≠ y) (w : Camp) : board n w z y = none := by
  have level := h.2.1
  have a : ¬wall n 4 y := by unfold wall; omega
  have b : ¬wall n 5 y := by unfold wall; omega
  have c : y ≠ stopper := by rintro rfl; simp [stopper] at level
  simp [board,show ¬y.2 ≤ 3 by omega,ne.symm,pawns,a,b,c]

theorem newBlack (a : high n z) (h : high n y) (ne : z ≠ y) (w : Camp) :
    board n w y = update (board n w z) z y bk := by
  funext t
  by_cases finish : t = y
  · simp [finish,on_black h,update]
  by_cases first : t = z
  · simp [first,emptyTop a ne.symm,update,ne]
  simp [update,finish,first,board]

end Chess.Strip
