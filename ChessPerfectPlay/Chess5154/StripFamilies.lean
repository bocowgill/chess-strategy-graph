module

public import ChessPerfectPlay.Chess5154.StripRight

@[expose] public section

/-!
# The two specified families and a uniform upper bound for each side
-/

namespace Chess.Strip

def left (i : ℕ) : Camp := ⟨gate,{i}⟩
def guard (a : Cell) : Camp := ⟨a,{3,5}⟩

def extras (start k : ℕ) := (Finset.range k).image fun j ↦ start+2*j

def first (m : ℕ) := add (left 3) (extras 6 m)
def second (m : ℕ) := add (guard (4,2)) (extras 8 (m-1))
def P (m : ℕ) := state (side m) (first m) (5,6) .black
def Q (m : ℕ) := state (side m) (second m) (5,6) .black

variable {m n i j : ℕ} {w : Camp} {s : Finset ℕ}

theorem big (m : ℕ) : 5 ≤ side m := by unfold side; omega
theorem highE (m : ℕ) : high (side m) (5,6) := by simp [high,rangeOK,side]
theorem highF (m : ℕ) : high (side m) (6,6) := by simp [high,rangeOK,side]

theorem extras_valid {a k : ℕ} (lo : 6 ≤ a) (hi : a+2*k ≤ n+3) :
    extras a k ∈ wing n k := by
  apply Finset.mem_powersetCard.mpr
  constructor
  · intro i h
    obtain ⟨j,v,rfl⟩ := Finset.mem_image.mp h
    have := Finset.mem_range.mp v
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  rw [extras,Finset.card_image_of_injective _ (by intro i j e; change a+2*i=a+2*j at e; omega),Finset.card_range]

theorem extrasP (m : ℕ) : extras 6 m ∈ wing (side m) m :=
  extras_valid le_rfl (by unfold side; omega)
theorem extrasQ (m : ℕ) : extras 8 (m-1) ∈ wing (side m) (m-1) :=
  extras_valid (by decide) (by unfold side; omega)

theorem left_anchor (large : 5 ≤ n) (lo : 2 ≤ i) (hi : i ≤ 4) :
    Anchor n (left i) := by
  constructor
  · constructor
    · simp [left,gate,low,rangeOK]; omega
    · simp [left,gate,hazard]
    · simp [left,rangeOK]; omega
    simp [left,gate,bishop]; omega
  · exact Or.inl rfl
  · simp [left]; omega
  intro j hj
  simp [left,gate,slot]; omega

theorem guard_anchor (large : 5 ≤ n) : Anchor n (guard (4,2)) := by
  constructor
  · constructor
    · simp [guard,low,rangeOK]; omega
    · simp [guard,hazard]
    · simp [guard,rangeOK]; omega
    simp [guard,bishop]
  · exact Or.inr ⟨by simp [gate,guard],rfl⟩
  · simp [guard]
  intro j hj
  simp [guard,slot]; omega

theorem first_anchor (m : ℕ) : Anchor (side m) (left 3) :=
  left_anchor (big m) (by decide) (by decide)

theorem first_ready (m : ℕ) : Ready (side m) (first m) := (first_anchor m).ok (extrasP m)
theorem second_ready (m : ℕ) : Ready (side m) (second m) :=
  (guard_anchor (big m)).ok (extrasQ m)

theorem first_count (m : ℕ) : (first m).men.card = m+1 := by
  rw [first,(first_anchor m).size (extrasP m)]
  simp [left,add_comm]

theorem second_count (hm : 1 ≤ m) : (second m).men.card = m+1 := by
  rw [second,(guard_anchor (big m)).size (extrasQ m)]
  rw [show (guard (4,2)).men.card = 2 by decide]
  omega

theorem Slide.undo (h : Slide n w i j) (g : Ready n w) :
    Slide n (moveB w i j) j i ∧ moveB (moveB w i j) j i = w := by
  refine ⟨⟨Finset.mem_insert_self ..,g.inside _ h.fromFile,by simp [moveB,h.ne],?_⟩,?_⟩
  · change w.king ≠ slot i
    intro e
    have atB : bishop w (slot i) := ⟨h.fromFile,rfl⟩
    exact g.empty (e.symm ▸ atB)
  simp only [moveB]
  rw [Finset.erase_insert (Tokens.available h.empty _),Finset.insert_erase h.fromFile]

theorem shuttle (g : Ready n w) (fixed : Fixed w) (h : Slide n w 3 2) :
    Waits n {w,moveB w 3 2} := by
  obtain ⟨back,eq⟩ := h.undo g
  constructor
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro _ (rfl|rfl)
    · exact g
    · exact h.ready g
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl|a
    · exact fixed
    rw [Finset.mem_singleton.mp a]
    rcases fixed with f|⟨i,e⟩
    · exact Or.inl f
    exact Or.inr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by decide,i⟩),e⟩
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl|a
  · exact ⟨_,by simp,3,2,h,by decide,rfl⟩
  rw [Finset.mem_singleton.mp a]
  exact ⟨_,Finset.mem_insert_self ..,2,3,back,by decide,eq⟩

theorem slide_first (m : ℕ) : Slide (side m) (first m) 3 2 := by
  have empty : 2 ∉ extras 6 m := fun a ↦ by have := wing_file (extrasP m) a; omega
  constructor
  · simp [first,add,left]
  · simp [side,rangeOK]
  · simp [first,add,left,empty]
  · simp [first,add,left,gate,slot]

theorem slide_second (m : ℕ) : Slide (side m) (second m) 3 2 := by
  have empty : 2 ∉ extras 8 (m-1) := fun a ↦ by have := wing_file (extrasQ m) a; omega
  constructor
  · simp [second,add,guard]
  · simp [side,rangeOK]
  · simp [second,add,guard,empty]
  · simp [second,add,guard,slot]

def bound (n : ℕ) (d : Color) (p : Post) (k : ℕ) :=
  ∃ G, Graph n d G ∧ p ∈ G ∧ G.card ≤ k

theorem bound.holds {k : ℕ} {p : Post} {d : Color} (b : bound n d p k) :
    Holds n d p := by
  obtain ⟨G,ok,mem,_⟩ := b
  exact CanHold.holds ⟨G,ok,mem⟩

theorem white_shuttle (g : Ready (side m) w) (f : Fixed w) (h : Slide (side m) w 3 2) :
    bound (side m) .white (state (side m) w (5,6) .black) (4*side m*(side m-4)) :=
  upperW (big m) (shuttle g f h)
    ((Finset.card_insert_le _ _).trans (by simp)) (Finset.mem_insert_self ..) (highE m) .black

theorem upperP (m : ℕ) :
    bound (side m) .black (P m) (8*side m*(side m).choose (m+1)) ∧
    bound (side m) .white (P m) (4*side m*(side m-4)) := by
  have h := upperB (big m) (first_ready m) (by decide : (5,6) ∈ pair) .black
  rw [first_count] at h
  exact ⟨h,white_shuttle (first_ready m) (Or.inl rfl) (slide_first m)⟩

theorem upperQ (hm : 1 ≤ m) :
    bound (side m) .black (Q m) (8*side m*(side m).choose (m+1)) ∧
    bound (side m) .white (Q m) (4*side m*(side m-4)) := by
  have h := upperB (big m) (second_ready m) (by decide : (5,6) ∈ pair) .black
  rw [second_count hm] at h
  exact ⟨h,white_shuttle (second_ready m)
    ((guard_anchor (big m)).locked _) (slide_second m)⟩

theorem drawnP (m : ℕ) : Holds (side m) .white (P m) ∧ Holds (side m) .black (P m) :=
  ⟨(upperP m).2.holds,(upperP m).1.holds⟩

theorem drawnQ (hm : 1 ≤ m) : Holds (side m) .white (Q m) ∧ Holds (side m) .black (Q m) :=
  ⟨(upperQ hm).2.holds,(upperQ hm).1.holds⟩

end Chess.Strip
