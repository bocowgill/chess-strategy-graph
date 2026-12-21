module

public import ChessPerfectPlay.Chess5154.StripUpper
public import ChessPerfectPlay.Chess5154.StripTokens

@[expose] public section

/-!
# Projecting any Black defense onto the space of lower placements
-/

namespace Chess.Strip

variable {n : ℕ} {w u : Camp} {z : Cell} {G : Finset Post}

theorem neighbor (h : high n z) : ∃ y, high n y ∧ near z y := by
  obtain ⟨a,b⟩ := z
  simp only [high,rangeOK] at h
  by_cases e : a = 2
  · exact ⟨(3,b),by simp [high,rangeOK]; omega,by simp [near,e,Nat.dist]⟩
  exact ⟨(a-1,b),by simp [high,rangeOK]; omega,by simp [near,Nat.dist]; omega⟩

def seen (n : ℕ) (G : Finset Post) (w : Camp) (d : Color) :=
  ∃ z, high n z ∧ state n w z d ∈ G

def charged (n : ℕ) (G : Finset Post) (w : Camp) := seen n G w .black

theorem charged.turn (ok : Graph n .black G) (g : Ready n w) (fixed : Fixed w)
    (mem : charged n G w) (d : Color) : seen n G w d := by
  cases d with
  | black => exact mem
  | white =>
    obtain ⟨z,up,atZ⟩ := mem
    obtain ⟨y,v,adj⟩ := neighbor up
    obtain ⟨q,inQ,step⟩ := ok.own _ atZ rfl ⟨_,blackStep g up v adj⟩
    obtain ⟨x,t,_,rfl⟩ := blackOnly g fixed up step
    exact ⟨x,t,inQ⟩

theorem charged.force (ok : Graph n .black G) (g : Ready n w) (fixed : Fixed w)
    (mem : charged n G w)
    (go : ∀ z, high n z → next n (state n w z .white) (state n u z .black)) :
    charged n G u := by
  obtain ⟨z,up,atZ⟩ := mem.turn ok g fixed .white
  exact ⟨z,up,ok.all _ atZ (by simp [state]) _ (go z up)⟩

theorem charged.walk {y : Cell} (ok : Graph n .black G) (large : 5 ≤ n)
    (g : Ready n w) (fixed : Fixed w) (mem : charged n G w)
    (l : low n y) (off : ¬hazard y) (vacant : ¬bishop w y) (adj : near w.king y) :
    charged n G (moveK w y) :=
  mem.force ok g fixed fun _ h ↦ whiteKing large g h l off vacant adj

theorem charged.slide {i j : ℕ} (ok : Graph n .black G) (large : 5 ≤ n)
    (g : Ready n w) (fixed : Fixed w) (mem : charged n G w)
    (s : Slide n w i j) (adj : Nat.dist i j = 1) :
    charged n G (moveB w i j) :=
  mem.force ok g fixed fun _ h ↦ bishopStep large g h s adj

/-- Black's king may depend on the whole play. Extract just one witness per pair
of lower placement and turn, and recover the pair from its labelled vertex. -/
theorem count {α : Type} (ok : Graph n .black G) (s : Finset α) (f : α → Camp)
    (inj : Set.InjOn f ↑s)
    (all : ∀ a ∈ s, Ready n (f a) ∧ Fixed (f a) ∧ charged n G (f a)) :
    2 * s.card ≤ G.card := by
  classical
  have each (v : ↥(s ×ˢ turns)) : ∃ z, state n (f v.val.1) z v.val.2 ∈ G := by
    obtain ⟨g,lock,atV⟩ := all _ (Finset.mem_product.mp v.property).1
    obtain ⟨z,_,h⟩ := atV.turn ok g lock v.val.2
    exact ⟨z,h⟩
  choose loc mem using each
  let record (v : ↥(s ×ˢ turns)) : ↥G := ⟨_,mem v⟩
  have inject : Function.Injective record := by
    intro a b eq
    have ai := (Finset.mem_product.mp a.property).1
    have bi := (Finset.mem_product.mp b.property).1
    obtain ⟨same,turn⟩ := (all _ ai).1.injective (all _ bi).1 (congrArg Subtype.val eq)
    exact Subtype.ext (Prod.ext (inj ai bi same) turn)
  have le := Finset.card_le_card_of_injective inject
  rwa [Finset.card_product,show turns.card = 2 by decide,mul_comm] at le

end Chess.Strip
