module

public import ChessPerfectPlay.Chess5154.StripWindow

@[expose] public section

/-!
# A triangle and pairs give exact accounting on odd rectangles
-/

namespace Chess.Strip

def Pairing (f : ℕ → ℕ → ℕ) (a b : ℕ) :=
  ∀ i < a, ∀ j < b, ∀ u < a, ∀ v < b, near (i,j) (u,v) → 8 ≤ f i j + f u v

variable {f : ℕ → ℕ → ℕ} {a b : ℕ}

theorem Pairing.smaller {a' b' : ℕ} (h : Pairing f a b) (x : a' ≤ a) (y : b' ≤ b) :
    Pairing f a' b' :=
  fun i m j n u p v q ↦ h i (m.trans_le x) j (n.trans_le y) u (p.trans_le x) v (q.trans_le y)

theorem Pairing.flip (h : Pairing f a b) : Pairing (fun i j ↦ f j i) b a := by
  intro i hi j hj u hu v hv adj
  apply h j hj i hi v hv u hu
  exact ⟨fun e ↦ adj.1 (congrArg Prod.swap e),adj.2.2,adj.2.1⟩

def area (f : ℕ → ℕ → ℕ) (a b : ℕ) :=
  ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f i j

theorem transpose (f : ℕ → ℕ → ℕ) (a b : ℕ) :
    area (fun i j ↦ f j i) b a = area f a b := by
  unfold area
  rw [Finset.sum_comm]

theorem corner (h : Pairing f 3 3) : 4*3*3 ≤ area f 3 3 := by
  have a := h 0 (by decide) 0 (by decide) 0 (by decide) 1 (by decide) (by simp [near,Nat.dist])
  have b := h 0 (by decide) 0 (by decide) 1 (by decide) 0 (by decide) (by simp [near,Nat.dist])
  have c := h 1 (by decide) 0 (by decide) 0 (by decide) 1 (by decide) (by simp [near,Nat.dist])
  have d := h 0 (by decide) 2 (by decide) 1 (by decide) 2 (by decide) (by simp [near,Nat.dist])
  have e := h 2 (by decide) 0 (by decide) 2 (by decide) 1 (by decide) (by simp [near,Nat.dist])
  have g := h 1 (by decide) 1 (by decide) 2 (by decide) 2 (by decide) (by simp [near,Nat.dist])
  simp only [area,Finset.sum_range_succ,Finset.sum_range_zero]
  omega

theorem expand (h : Pairing f (a+2) b) (ih : 4*a*b ≤ area f a b) :
    4*(a+2)*b ≤ area f (a+2) b := by
  have add : 8*b ≤ (∑ j ∈ Finset.range b, f a j) + (∑ j ∈ Finset.range b, f (a+1) j) := by
    rw [←Finset.sum_add_distrib]
    have bound : (∑ _ ∈ Finset.range b, 8) ≤ ∑ j ∈ Finset.range b, (f a j + f (a+1) j) := by
      apply Finset.sum_le_sum
      intro j hj
      have v := Finset.mem_range.mp hj
      exact h a (by omega) j v (a+1) (by omega) j v (by simp [near,Nat.dist])
    simpa [mul_comm] using bound
  unfold area at ih ⊢
  rw [Finset.sum_range_succ,Finset.sum_range_succ,show 4*(a+2)*b = 4*a*b + 8*b by ring]
  omega

theorem tile (x y : ℕ) (h : Pairing f (3+2*x) (3+2*y)) :
    4*(3+2*x)*(3+2*y) ≤ area f (3+2*x) (3+2*y) := by
  induction x with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at h ⊢
    induction y with
    | zero => exact corner h
    | succ y ih =>
      rw [show 3+2*(y+1) = 3+2*y+2 by omega] at h ⊢
      have u := ih (h.smaller le_rfl (by omega))
      rw [←transpose,mul_right_comm] at u ⊢
      exact expand h.flip u
  | succ x ih =>
    rw [show 3+2*(x+1) = 3+2*x+2 by omega] at h ⊢
    exact expand h (ih (h.smaller (by omega) le_rfl))


theorem Starts.tiled {n k m : ℕ} {G : Finset Post} (h : Starts n k G)
    (hm : 1 ≤ m) (eq : n = side m) : 4*n*(n-4) ≤ G.card := by
  let price := fun i j ↦ cost n k G (2+i,6+j)
  have t : Pairing price n (n-4) := by
    intro i hi j hj u hu v hv step
    refine h.pair ?_ ?_ ?_
    · simp [high,rangeOK]; omega
    · simp [high,rangeOK]; omega
    simp only [near,Nat.dist,ne_eq,Prod.mk.injEq] at step ⊢
    omega
  have cover : 4*n*(n-4) ≤ area price n (n-4) := by
    have a : 3 + 2*(m+1) = n := by rw [eq,side]; omega
    have b : 3 + 2*(m-1) = n-4 := by rw [eq,side]; omega
    rw [←b,←a] at t ⊢
    exact tile _ _ t
  apply cover.trans
  have bound := sum_cost n k G
  rw [rect,Finset.sum_product] at bound
  simp only [←Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range,
    show n+1+1-2 = n by omega,show n+1+1-6 = n-4 by omega] at bound
  exact bound

theorem white_lower {m : ℕ} {G : Finset Post} {w : Camp} (hm : 1 ≤ m)
    (g : Ready (side m) w) (sz : w.men.card = m+1)
    (ok : Graph (side m) .white G) (mem : state (side m) w (5,6) .black ∈ G) :
    4*side m*(side m-4) ≤ G.card := by
  have h : Starts (side m) (m+1) G :=
    ⟨by unfold side; omega,ok,by omega,by unfold side; omega,⟨w,stored.mpr ⟨⟨g,sz⟩,mem⟩⟩⟩
  exact h.tiled hm rfl

def exact (n : ℕ) (d : Color) (p : Post) (k : ℕ) :=
  bound n d p k ∧ ∀ G, Graph n d G → p ∈ G → k ≤ G.card

theorem white_exact {m : ℕ} (hm : 1 ≤ m) :
    exact (side m) .white (P m) (4*side m*(side m-4)) ∧
    exact (side m) .white (Q m) (4*side m*(side m-4)) :=
  ⟨⟨(upperP m).2,fun _ ↦ white_lower hm (first_ready m) (first_count m)⟩,
   ⟨(upperQ hm).2,fun _ ↦ white_lower hm (second_ready m) (second_count hm)⟩⟩

end Chess.Strip
