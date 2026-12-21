module

public import ChessPerfectPlay.Chess5154.StripSquares

@[expose] public section

/-!
# Counting White defenses locally with no assumptions on the chosen moves
-/

namespace Chess.Strip

open Classical

noncomputable def saved (n k : ℕ) (G : Finset Post) (d : Color) (z : Cell) :=
  (lounge n k).filter fun w ↦ state n w z d ∈ G

noncomputable def cost (n k : ℕ) (G : Finset Post) (z : Cell) :=
  (saved n k G .black z).card + (saved n k G .white z).card

structure Starts (n k : ℕ) (G : Finset Post) : Prop where
  large : 6 ≤ n
  ok : Graph n .white G
  one : 0 < k
  space : k+1 < n
  nonempty : (saved n k G .black (5,6)).Nonempty

variable {n k : ℕ} {G : Finset Post} {w : Camp} {z y : Cell} {d : Color}

theorem stored : w ∈ saved n k G d z ↔
    (Ready n w ∧ w.men.card = k) ∧ state n w z d ∈ G := by
  rw [saved,Finset.mem_filter,lounge_mem]

theorem Starts.send (h : Starts n k G) (a : high n z) (b : high n y)
    (p : w ∈ saved n k G .black z) (move : near z y) : w ∈ saved n k G .white y := by
  obtain ⟨info,t⟩ := stored.mp p
  exact stored.mpr ⟨info,h.ok.all _ t (by simp [state]) _ (blackStep info.1 a b move)⟩

theorem Starts.answer (h : Starts n k G) (b : high n y)
    (p : w ∈ saved n k G .white y) : ∃ u, u ≠ w ∧ u ∈ saved n k G .black y := by
  obtain ⟨⟨g,sz⟩,t⟩ := stored.mp p
  have live := available (Nat.le_trans (by decide) h.large) g (sz.symm ▸ h.one)
    (by rw [sz]; exact h.space) b
  obtain ⟨q,inQ,e⟩ := h.ok.own _ t rfl live
  obtain ⟨u,r,same,rfl⟩ := whiteOnly g b e
  refine ⟨u,?_,stored.mpr ⟨⟨r,same.trans sz⟩,inQ⟩⟩
  rintro rfl
  exact changes e rfl

theorem Starts.go (h : Starts n k G) (a : high n z) (b : high n y)
    (p : (saved n k G .black z).Nonempty) (move : near z y) :
    (saved n k G .black y).Nonempty := by
  obtain ⟨w,s⟩ := p
  obtain ⟨u,_,m⟩ := h.answer b (h.send a b s move)
  exact ⟨u,m⟩

theorem Starts.arrive (h : Starts n k G) (b : high n y) :
    (saved n k G .black y).Nonempty := by
  have large := h.large
  obtain ⟨x,r⟩ := y
  obtain ⟨⟨xl,xh⟩,rl,rh⟩ := b
  have row : ∀ i, 2 ≤ i → i ≤ n+1 → high n (i,6) ∧ (saved n k G .black (i,6)).Nonempty := by
    intro i l u
    apply interval (P := fun v ↦ high n (v,6) ∧ (saved n k G .black (v,6)).Nonempty)
      (i := 5) (by decide) (by omega) ⟨by simp [high,rangeOK]; omega,h.nonempty⟩ _ l u
    intro a m v lo hi d
    have up : high n (v,6) := ⟨⟨lo,hi⟩,le_rfl,by omega⟩
    exact ⟨up,h.go m.1 up m.2 (by simp [near,d]; unfold Nat.dist at d; omega)⟩
  suffices high n (x,r) ∧ (saved n k G .black (x,r)).Nonempty from this.2
  apply interval (P := fun v ↦ high n (x,v) ∧ (saved n k G .black (x,v)).Nonempty)
    (i := 6) le_rfl (by omega) (row x xl xh) _ rl rh
  intro a m v lo hi d
  have up : high n (x,v) := ⟨⟨xl,xh⟩,lo,hi⟩
  exact ⟨up,h.go m.1 up m.2 (by simp [near,d]; unfold Nat.dist at d; omega)⟩

theorem Starts.pair (h : Starts n k G) (a : high n z) (b : high n y)
    (adj : near z y) : 8 ≤ cost n k G z + cost n k G y := by
  obtain ⟨f,i,j,good,ne,rfl,rfl⟩ := beside h.large a b adj
  let X := fun i ↦ saved n k G .black (f i)
  let Y := fun i ↦ saved n k G .white (f i)
  let window : FourSites.Window X Y :=
    { seen := fun _ t v ↦ v ∈ X t
      start := fun t ↦ h.arrive (good.1 t)
      stored := id
      send := fun _ p d ↦ h.send (good.1 _) (good.1 _) p (good.2 _ _ d)
      change := fun _ p d ↦ h.answer (good.1 _) (h.send (good.1 _) (good.1 _) p (good.2 _ _ d)) }
  exact window.pair i j ne

theorem sum_cost (n k : ℕ) (G : Finset Post) :
    ∑ z ∈ rect n, cost n k G z ≤ G.card := by
  let family := fun v : Cell × Color ↦ saved n k G v.2 v.1
  let labels := (rect n ×ˢ turns).sigma family
  let place (i : (v : Cell × Color) × Camp) := state n i.snd i.fst.1 i.fst.2
  have sub : labels.card ≤ G.card := by
    apply Finset.card_le_card_of_injOn place
    · intro a ha
      exact (stored.mp (Finset.mem_sigma.mp ha).2).2
    intro a ha b hb e
    obtain ⟨⟨z,d⟩,u⟩ := a
    obtain ⟨⟨y,c⟩,v⟩ := b
    obtain ⟨za,ua⟩ := Finset.mem_sigma.mp ha
    obtain ⟨_,va⟩ := Finset.mem_sigma.mp hb
    have q : state n u z d = state n v y c := e
    have zz : z = y := distinct_top (rect_mem.mp (Finset.mem_product.mp za).1) q
    obtain ⟨rfl,rfl⟩ := (stored.mp ua).1.1.injective (stored.mp va).1.1 q
    rw [zz]
  dsimp only [labels] at sub
  rw [Finset.card_sigma,Finset.sum_product] at sub
  simpa [family,turns,cost,add_comm] using sub

end Chess.Strip
