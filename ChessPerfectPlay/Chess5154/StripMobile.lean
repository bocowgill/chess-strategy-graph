module

public import ChessPerfectPlay.Chess5154.StripFamilies

@[expose] public section

/-!
# No early stalemate on a partially occupied bishop path
-/

namespace Chess.Strip

variable {n k : ℕ} {w : Camp} {z : Cell}

theorem interval {l r i j : ℕ} {P : ℕ → Prop} (lo : l ≤ i) (hi : i ≤ r)
    (start : P i) (step : ∀ x, P x → ∀ y, l ≤ y → y ≤ r → Nat.dist x y = 1 → P y)
    (a : l ≤ j) (b : j ≤ r) : P j := by
  rcases Nat.le_total j i with h|h
  · exact Nat.decreasingInduction' (P := P)
      (fun x xlt jx u ↦ step _ u x (by omega) (by omega) (by simp [Nat.dist])) h start
  induction j,h using Nat.le_induction with
  | base => exact start
  | succ x hx ih =>
    exact step x (ih (by omega) (by omega)) (x+1) (by omega) b (by simp [Nat.dist])

theorem adjacent_slot {i j : ℕ} (e : Nat.dist i j = 1) : near (slot i) (slot j) := by
  unfold Nat.dist at e
  simp only [near,slot,Nat.dist,ne_eq,Prod.mk.injEq]
  omega

theorem available (large : 5 ≤ n) (g : Ready n w) (one : 0 < w.men.card)
    (room : w.men.card + 1 < n) (a : high n z) :
    active n (state n w z .white) := by
  by_contra no
  obtain ⟨i,mi⟩ := Finset.card_pos.mp one
  let P (j : ℕ) := j ∈ w.men ∨ w.king = slot j
  have keep (x : ℕ) (m : P x) (y : ℕ) (l : 2 ≤ y) (r : y ≤ n+1) (e : Nat.dist x y = 1) :
      P y := by
    by_contra free
    have miss := not_or.mp free
    rcases m with b|t
    · exact no ⟨_,bishopStep large g a (i := x) (j := y) ⟨b,⟨l,r⟩,miss.1,miss.2⟩ e⟩
    have onY : low n (slot y) := ⟨⟨l,r⟩,by simp [slot],by simp only [slot]; omega⟩
    have safe : ¬hazard (slot y) := by simp only [slot,hazard]; omega
    have adj := adjacent_slot e
    rw [←t] at adj
    exact no ⟨_,whiteKing large g a onY safe (fun hit ↦ miss.1 hit.1) adj⟩
  have sub : Finset.Icc 2 (n+1) ⊆ insert w.king.1 w.men := by
    intro j hj
    have v := Finset.mem_Icc.mp hj
    have u := g.inside i mi
    rcases interval u.1 u.2 (show P i from Or.inl mi) keep v.1 v.2 with m|t
    · exact Finset.mem_insert_of_mem m
    exact Finset.mem_insert.mpr (Or.inl (congrArg Prod.fst t).symm)
  have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [Nat.card_Icc] at bound
  omega

theorem changes {p q : Post} (step : next n p q) : p.board ≠ q.board := by
  obtain ⟨x,y,v,k,_,_,ne,src,_,_,_,_,eq,_,_⟩ := step
  intro same
  rw [same,eq,update,ite_eq_right ne,ite_eq_left rfl] at src
  contradiction

theorem distinct_top {u : Camp} {y : Cell} (h : high n z)
    {d e : Color} (eq : state n w z d = state n u y e) : z = y := by
  have boardEq := congrArg Post.board eq
  have bkAt := on_black h w
  rw [show board n w z = board n u y from boardEq] at bkAt
  simpa using of_black bkAt

end Chess.Strip
