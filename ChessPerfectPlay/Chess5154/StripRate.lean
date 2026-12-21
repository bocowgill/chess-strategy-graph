module

public import ChessPerfectPlay.Chess5154.StripGrowth

@[expose] public section

/-!
# Matching exponential rates without a Stirling approximation
-/

namespace Chess.Strip

open Nat

theorem central_hi (m : ℕ) : (3*m+1) * (centralBinom m)^2 ≤ 16^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    apply Nat.le_of_mul_le_mul_left (c := (m+1)^2) _ (by positivity)
    calc
      _ = (3*(m+1)+1) * ((m+1)*centralBinom (m+1))^2 := by ring
      _ = (3*(m+1)+1) * (2*(2*m+1))^2 * (centralBinom m)^2 := by
        rw [succ_mul_centralBinom_succ]; ring
      _ ≤ (m+1)^2 * 16 * (3*m+1) * (centralBinom m)^2 := by
        apply Nat.mul_le_mul_right
        ring_nf
        omega
      _ = (m+1)^2 * 16 * ((3*m+1) * (centralBinom m)^2) := by ring
      _ ≤ (m+1)^2 * 16 * 16^m := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem central_lo {m : ℕ} (hm : 1 ≤ m) : 16^m ≤ 4*m*(centralBinom m)^2 := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    apply Nat.le_of_mul_le_mul_left (c := (m+1)^2) _ (by positivity)
    calc
      _ = (m+1)^2 * 16 * 16^m := by ring
      _ ≤ (m+1)^2 * 16 * (4*m*(centralBinom m)^2) := Nat.mul_le_mul_left _ ih
      _ = (m+1)^2 * 16 * (4*m) * (centralBinom m)^2 := by ring
      _ ≤ (4*(m+1)) * (2*(2*m+1))^2 * (centralBinom m)^2 := by
        apply Nat.mul_le_mul_right
        ring_nf
        omega
      _ = 4*(m+1) * ((m+1)*centralBinom (m+1))^2 := by
        rw [succ_mul_centralBinom_succ]; ring
      _ = _ := by ring

theorem wing_lo {m : ℕ} (hm : 1 ≤ m) :
    centralBinom m ≤ 2 * (2*m+1).choose (m-1) := by
  rw [centralBinom_eq_two_mul_choose]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (choose_le_succ (2*m) (m-1)))
  apply Nat.le_of_mul_le_mul_right (c := m) _ hm
  have eq := choose_succ_right_eq (2*m) (m-1)
  rw [show m-1+1 = m by omega,show 2*m-(m-1) = m+1 by omega] at eq
  rw [eq,mul_assoc,mul_left_comm]
  gcongr
  omega

theorem wing_hi (m : ℕ) : (side m).choose (m+1) ≤ centralBinom (m+3) :=
  (choose_le_choose (m+1) (by unfold side; omega : side m ≤ 2*(m+3))).trans
    (choose_le_centralBinom (m+1) (m+3))

theorem pow_side (m : ℕ) : 4^side m = 1024 * 16^m := by
  rw [side,pow_add,pow_mul]
  ring

/-- Explicit constants independent of the end position and of the strategy. -/
theorem rate_lower {m : ℕ} {G : Finset Post} (hm : 1 ≤ m)
    (ok : Graph (side m) .black G) (mem : Q m ∈ G) :
    side m * 4^side m ≤ 7168 * G.card^2 := by
  have bound : 2*m*centralBinom m ≤ G.card := calc
    _ ≤ 2*m*(2*(2*m+1).choose (m-1)) := Nat.mul_le_mul_left _ (wing_lo hm)
    _ = 4*m*(2*m+1).choose (m-1) := by ring
    _ ≤ _ := lowerQ hm ok mem
  rw [pow_side]
  calc
    _ ≤ 7*m * (1024*(4*m*(centralBinom m)^2)) := by
      exact Nat.mul_le_mul (by unfold side; omega) (Nat.mul_le_mul_left _ (central_lo hm))
    _ = 7168 * (2*m*centralBinom m)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound 2)

theorem rate_upper (m : ℕ) :
    (8*side m*(side m).choose (m+1))^2 ≤ 256 * (side m * 4^side m) := by
  have le : side m * ((side m).choose (m+1))^2 ≤ 16^(m+3) :=
    (Nat.mul_le_mul (show side m ≤ 3*(m+3)+1 by unfold side; omega)
      (Nat.pow_le_pow_left (wing_hi m) 2)).trans (central_hi (m+3))
  calc
    _ = (64*side m) * (side m * ((side m).choose (m+1))^2) := by ring
    _ ≤ (64*side m) * 16^(m+3) := Nat.mul_le_mul_left _ le
    _ = _ := by rw [pow_side]; ring

theorem sharp_growth {m : ℕ} (hm : 1 ≤ m) :
    (∃ G, Graph (side m) .black G ∧ Q m ∈ G ∧ G.card^2 ≤ 256 * (side m * 4^side m)) ∧
    (∀ G, Graph (side m) .black G → Q m ∈ G → side m * 4^side m ≤ 7168 * G.card^2) := by
  obtain ⟨G,ok,mem,le⟩ := (upperQ hm).1
  exact ⟨⟨G,ok,mem,(Nat.pow_le_pow_left le 2).trans (rate_upper m)⟩,fun _ ↦ rate_lower hm⟩

end Chess.Strip
