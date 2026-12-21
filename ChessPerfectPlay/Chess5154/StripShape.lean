module

public import ChessPerfectPlay.Chess5154.StripRules

@[expose] public section

/-!
# The separated pawn, king and bishop placements
-/

namespace Chess.Strip

def low (n : ℕ) (x : Cell) := rangeOK n x.1 ∧ 2 ≤ x.2 ∧ x.2 ≤ 3

def high (n : ℕ) (x : Cell) := rangeOK n x.1 ∧ 6 ≤ x.2 ∧ x.2 ≤ n+1

def dark (x : Cell) := x.1 % 2 = x.2 % 2

def slot (i : ℕ) : Cell := (i,2+i%2)
def light (i : ℕ) : Cell := (i,3-i%2)

def wall (n : ℕ) (r : ℕ) (s : Cell) := rangeOK n s.1 ∧ s.1%2 = 0 ∧ s.2 = r

def hazard (s : Cell) := s.2 = 3 ∧ (s.1 = 4 ∨ s.1 = 6)

def stopper : Cell := (5,4)
def gate : Cell := (5,3)

structure Camp where
  king : Cell
  men : Finset ℕ
  deriving DecidableEq

def bishop (w : Camp) (s : Cell) := s.1 ∈ w.men ∧ s = slot s.1

structure Ready (n : ℕ) (w : Camp) : Prop where
  king : low n w.king
  clear : ¬hazard w.king
  inside : ∀ i ∈ w.men, rangeOK n i
  empty : ¬bishop w w.king

def Fixed (w : Camp) := w.king = gate ∨ bishop w gate

instance (n i : ℕ) : Decidable (rangeOK n i) := by unfold rangeOK; infer_instance
instance (n : ℕ) (s : Cell) : Decidable (low n s) := by unfold low; infer_instance
instance (n : ℕ) (s : Cell) : Decidable (high n s) := by unfold high; infer_instance
instance (n r : ℕ) (s : Cell) : Decidable (wall n r s) := by unfold wall; infer_instance
instance (w : Camp) (s : Cell) : Decidable (bishop w s) := by unfold bishop; infer_instance
instance (s : Cell) : Decidable (hazard s) := by unfold hazard; infer_instance
instance (w : Camp) : Decidable (Fixed w) := by unfold Fixed; infer_instance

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

variable {n r i : ℕ} {w u : Camp} {s z x y : Cell} {v : Piece}

theorem low.on (h : low n s) (large : 5 ≤ n) : on n s :=
  ⟨h.1,h.2.1,by have := h.2.2; omega⟩
theorem high.on (h : high n s) : on n s :=
  ⟨h.1,by have := h.2.1; omega,h.2.2⟩
theorem low.diff (l : low n s) (h : high n z) : s ≠ z := by
  rintro rfl; have := l.2.2; have := h.2.1; omega

theorem bishop.place (h : bishop w s) : s.2 = 2+s.1%2 := congrArg Prod.snd h.2
theorem bishop.tint (h : bishop w s) : dark s := by unfold dark; have := h.place; omega
theorem bishop.never (h : bishop w s) : ¬hazard s := by
  have := h.place; unfold hazard; omega

theorem Ready.lowB (g : Ready n w) (h : bishop w s) : low n s := by
  have := h.place
  exact ⟨g.inside _ h.1,by omega,by omega⟩

theorem low_dark (l : low n s) (col : dark s) : s = slot s.1 := by
  have := l.2
  unfold dark at col
  exact Prod.ext rfl (by simp only [slot]; omega)

theorem on_slot (g : Ready n w) (h : bishop w s) (z : Cell) : board n w z s = some wb := by
  have ne : s ≠ w.king := fun e ↦ g.empty (e ▸ h)
  simp [board,(g.lowB h).2.2,lower,ne,h]

theorem on_king (g : Ready n w) (z : Cell) : board n w z w.king = some wk := by
  simp [board,g.king.2.2,lower]

theorem on_black (t : high n z) (w : Camp) : board n w z z = some bk := by
  have gt : ¬z.2 ≤ 3 := by have := t.2.1; omega
  simp [board,gt]

theorem on_white_pawn (t : high n z) (h : wall n 4 s) (w : Camp) :
    board n w z s = some wp := by
  have ne : s ≠ z := by rintro rfl; have := t.2.1; have := h.2.2; omega
  have gt : ¬s.2 ≤ 3 := by rw [h.2.2]; decide
  simp [board,gt,ne,pawns,h]

theorem on_black_pawn (t : high n z) (h : wall n 5 s ∨ s = stopper) (w : Camp) :
    board n w z s = some bp := by
  have info : 3 < s.2 ∧ s.2 ≤ 5 ∧ ¬wall n 4 s := by
    rcases h with h|rfl
    · have := h.2.2; unfold wall; omega
    simp [stopper,wall]
  have ne : s ≠ z := by rintro rfl; have := t.2.1; omega
  simp [board,not_le.mpr info.1,ne,pawns,h,info.2.2]

theorem classify (found : board n w z s = some v) :
    (s = w.king ∧ v = wk) ∨ (bishop w s ∧ v = wb) ∨ (s = z ∧ v = bk) ∨
    (wall n 4 s ∧ v = wp) ∨ ((wall n 5 s ∨ s = stopper) ∧ v = bp) := by
  unfold board at found
  split at found
  · unfold lower at found; split_ifs at found <;> simp_all
  split at found
  · simp_all
  unfold pawns at found
  split_ifs at found <;> simp_all

theorem of_white {k : PieceKind} (h : board n w z s = some ⟨.white,k⟩) :
    (s = w.king ∧ k = .king) ∨ (bishop w s ∧ k = .bishop) ∨
    (wall n 4 s ∧ k = .pawn) := by
  simpa [wk,wb,bk,wp,bp] using classify h

theorem of_black {k : PieceKind} (h : board n w z s = some ⟨.black,k⟩) :
    (s = z ∧ k = .king) ∨ ((wall n 5 s ∨ s = stopper) ∧ k = .pawn) := by
  simpa [wk,wb,bk,wp,bp] using classify h

theorem Ready.injective (g : Ready n w) (h : Ready n u) {z' : Cell} {d e : Color}
    (eq : state n w z d = state n u z' e) : w = u ∧ d = e := by
  have same : board n w z = board n u z' := congrArg Post.board eq
  have k : w.king = u.king := by
    have yes := on_king g z
    rw [same] at yes
    simpa using of_white yes
  have share {s : Camp} {t : Cell} (f : Ready n s) {s' : Camp} {t' : Cell}
      (h : board n s t = board n s' t') : s.men ⊆ s'.men := by
    intro j found
    have yes := on_slot f (s := slot j) ⟨found,rfl⟩ t
    rw [h] at yes
    have hit : bishop s' (slot j) := by simpa using of_white yes
    exact hit.1
  have e := Finset.Subset.antisymm (share g same) (share h same.symm)
  exact ⟨by cases w; cases u; simp_all,congrArg Post.turn eq⟩

end Chess.Strip
