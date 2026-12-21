module

public import ChessPerfectPlay.Chess5154.StripRules

@[expose] public section

/-!
# Arbitrary equal-size subsets of an interval communicate by steps to empty neighbors
-/

namespace Chess.Strip

namespace Tokens

abbrev Pool (l r k : ℕ) := (Finset.Icc l r).powersetCard k

def Stable (l r k : ℕ) (P : Finset ℕ → Prop) :=
  ∀ s ∈ Pool l r k, P s → ∀ i ∈ s, ∀ j ∈ Finset.Icc l r, j ∉ s → Nat.dist i j = 1 →
    P (insert j (s.erase i))

variable {l r k i j : ℕ} {s : Finset ℕ} {P : Finset ℕ → Prop}

theorem available (h : j ∉ s) (i : ℕ) : j ∉ s.erase i :=
  fun hit ↦ h (Finset.mem_erase.mp hit).2

theorem step (mem : s ∈ Pool l r k) (hi : i ∈ s) (hj : j ∈ Finset.Icc l r)
    (gap : j ∉ s) : insert j (s.erase i) ∈ Pool l r k := by
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp mem
  refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hj ((Finset.erase_subset _ _).trans sub),?_⟩
  rw [Finset.card_insert_of_notMem (available gap _),Finset.card_erase_add_one hi,card]

theorem negative (h : Stable l r k P) : Stable l r k (fun s ↦ ¬P s) := by
  intro s mem no i hi j hj gap dist yes
  have ne : i ≠ j := fun e ↦ gap (e ▸ hi)
  have back := h _ (step mem hi hj gap) yes j (Finset.mem_insert_self _ _)
    i ((Finset.mem_powersetCard.mp mem).1 hi) (by simp [ne]) (by rw [Nat.dist_comm,dist])
  rw [Finset.erase_insert (available gap _),Finset.insert_erase hi] at back
  exact no back

theorem packed (h : Stable l r k P) (mem : s ∈ Pool l r k) (yes : P s) :
    P (Finset.Ico l (l+k)) := by
  classical
  obtain ⟨t,ht,minimal⟩ := Finset.exists_min_image ((Pool l r k).filter P)
    (fun u ↦ ∑ x ∈ u, x) ⟨s,Finset.mem_filter.mpr ⟨mem,yes⟩⟩
  obtain ⟨ok,pt⟩ := Finset.mem_filter.mp ht
  obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp ok
  have down (b : ℕ) (hb : b+1 ∈ t) (lo : l ≤ b) : b ∈ t := by
    by_contra gap
    have right := (Finset.mem_Icc.mp (sub hb)).2
    have atB : b ∈ Finset.Icc l r := Finset.mem_Icc.mpr ⟨lo,by omega⟩
    have smaller := h t ok pt _ hb b atB gap (by simp [Nat.dist])
    have le := minimal _ (Finset.mem_filter.mpr ⟨step ok hb atB gap,smaller⟩)
    rw [Finset.sum_insert (available gap _)] at le
    have := t.sum_erase_add (fun a ↦ a) hb
    omega
  have eq : t = Finset.Ico l (l+k) := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Nat.card_Ico,sz]; omega)
    intro a ha
    have lo := (Finset.mem_Icc.mp (sub ha)).1
    have all : Finset.Icc l a ⊆ t := by
      intro b hb
      obtain ⟨lb,ba⟩ := Finset.mem_Icc.mp hb
      exact Nat.decreasingInduction' (P := fun x ↦ x ∈ t)
        (fun i _ bi v ↦ down i v (lb.trans bi)) ba ha
    have bound := Finset.card_le_card all
    rw [Nat.card_Icc,sz] at bound
    exact Finset.mem_Ico.mpr ⟨lo,by omega⟩
  exact eq ▸ pt

theorem fill (h : Stable l r k P) (mem : s ∈ Pool l r k) (yes : P s) :
    ∀ t ∈ Pool l r k, P t := by
  intro t ht
  by_contra fail
  exact packed (negative h) ht fail (packed h mem yes)

end Tokens

end Chess.Strip
