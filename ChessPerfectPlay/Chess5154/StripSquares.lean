module

public import ChessPerfectPlay.Chess5154.StripMobile
public import ChessPerfectPlay.Chess5154.FourSites

@[expose] public section

/-!
# Any two touching upper sites can be compared using a four-site window
-/

namespace Chess.Strip

def Sites (n : ℕ) (f : Fin 4 → Cell) :=
  (∀ i, high n (f i)) ∧ ∀ i j, i ≠ j → near (f i) (f j)

def block (x y : ℕ) : Fin 4 → Cell := ![(x,y),(x+1,y),(x,y+1),(x+1,y+1)]

theorem block_ok {n x y : ℕ} (a : 2 ≤ x) (b : x ≤ n) (c : 6 ≤ y) (d : y ≤ n) :
    Sites n (block x y) := by
  constructor
  · intro i
    fin_cases i <;> simp [high,rangeOK,block] <;> omega
  intro i j ne
  fin_cases i <;> fin_cases j <;>
    simp [block,near,Nat.dist] at ne ⊢

theorem block_mem {x y : ℕ} {z : Cell} (a : x ≤ z.1) (b : z.1 ≤ x+1)
    (c : y ≤ z.2) (d : z.2 ≤ y+1) : ∃ i, block x y i = z := by
  rcases (show z.1 = x ∨ z.1 = x+1 by omega) with h|h <;>
  rcases (show z.2 = y ∨ z.2 = y+1 by omega) with f|f
  · exact ⟨0,Prod.ext h.symm f.symm⟩
  · exact ⟨2,Prod.ext h.symm f.symm⟩
  · exact ⟨1,Prod.ext h.symm f.symm⟩
  · exact ⟨3,Prod.ext h.symm f.symm⟩

theorem beside {n : ℕ} {z y : Cell} (large : 6 ≤ n)
    (a : high n z) (b : high n y) (adj : near z y) :
    ∃ f i j, Sites n f ∧ i ≠ j ∧ f i = z ∧ f j = y := by
  let l := min n (min z.1 y.1)
  let r := min n (min z.2 y.2)
  simp only [high,rangeOK,near,Nat.dist] at a b adj
  have g : Sites n (block l r) := block_ok (by unfold l; omega) (min_le_left ..)
    (by unfold r; omega) (min_le_left ..)
  obtain ⟨i,v⟩ := block_mem (x := l) (y := r) (z := z)
    (by unfold l; omega) (by unfold l; omega) (by unfold r; omega) (by unfold r; omega)
  obtain ⟨j,u⟩ := block_mem (x := l) (y := r) (z := y)
    (by unfold l; omega) (by unfold l; omega) (by unfold r; omega) (by unfold r; omega)
  exact ⟨_,i,j,g,fun e ↦ adj.1 (v.symm.trans ((congrArg (block l r) e).trans u)),v,u⟩

end Chess.Strip
