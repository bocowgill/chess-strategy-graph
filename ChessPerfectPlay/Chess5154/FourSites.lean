module

public import Mathlib

@[expose] public section

/-!
# A local count for four mutually accessible sites

The first player can change site without touching a second coordinate.
The other player must change that coordinate. Three rounds from entry
and one final delivery suffice. No stationarity or infinite play is
assumed. This makes the bound useful for games with early draw rules.
-/

namespace Chess.FourSites

variable {V : Type} [DecidableEq V]

structure Window (X Y : Fin 4 → Finset V) where
  seen : ℕ → Fin 4 → V → Prop
  start : ∀ i, ∃ a, seen 1 i a
  stored : ∀ {n i a}, seen n i a → a ∈ X i
  send : ∀ {n i j a}, n ≤ 3 → seen n i a → i ≠ j → a ∈ Y j
  change : ∀ {n i j a}, n ≤ 2 → seen n i a → i ≠ j →
    ∃ b, b ≠ a ∧ seen (n+1) j b

def size (X Y : Fin 4 → Finset V) (i : Fin 4) := (X i).card + (Y i).card

variable {X Y : Fin 4 → Finset V}

private theorem other_two (i j : Fin 4) (ne : i ≠ j) :
    ∃ k l, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by
  revert i j
  decide

private theorem two {s : Finset V} {a b : V} (x : a ∈ s) (y : b ∈ s) (ne : a ≠ b) :
    2 ≤ s.card := by
  have sub : ({a,b} : Finset V) ⊆ s := by simp [Finset.insert_subset_iff,x,y]
  simpa [ne] using Finset.card_le_card sub

private theorem three {s : Finset V} {a b c : V} (x : a ∈ s) (y : b ∈ s) (z : c ∈ s)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : 3 ≤ s.card := by
  have sub : ({a,b,c} : Finset V) ⊆ s := by simp [Finset.insert_subset_iff,x,y,z]
  simpa [ab,ac,bc] using Finset.card_le_card sub

/-- Each site costs three or more. A three-unit site forces each
of its three neighbors to cost at least five. -/
theorem Window.account (w : Window X Y) (i j : Fin 4) (ne : i ≠ j) :
    3 ≤ size X Y i ∧ (size X Y i ≤ 3 → 5 ≤ size X Y j) := by
  obtain ⟨k,l,ki,kj,li,lj,kl⟩ := other_two i j ne
  obtain ⟨b,hb⟩ := w.start i
  obtain ⟨a,ha⟩ := w.start k
  obtain ⟨c,ca,hc⟩ := w.change (by decide) ha kl
  have iA := w.send (by decide) ha ki
  have iC := w.send (by decide) hc li
  have inX := w.stored hb
  have one := Finset.card_pos.mpr ⟨b,inX⟩
  have lower := two iC iA ca
  constructor
  · unfold size; omega
  intro small
  unfold size at small ⊢
  have one_out {n : ℕ} {u : V} {t : Fin 4}
      (le : n ≤ 2) (atT : w.seen n t u) (diff : t ≠ i) : b ≠ u := by
    obtain ⟨v,no,next⟩ := w.change le atT diff
    have eq : b = v := by
      by_contra h
      have := two inX (w.stored next) h
      omega
    exact eq ▸ no
  have ba := one_out (by decide) ha ki
  have bc := one_out (by decide) hc li
  have y := three (w.send (by decide) hb ne) (w.send (by decide) hc lj)
    (w.send (by decide) ha kj) bc ba ca
  obtain ⟨u,ua,hu⟩ := w.change (by decide) ha kj
  obtain ⟨v,vc,hv⟩ := w.change (by decide) hc lj
  have uv : u ≠ v := by
    rintro rfl
    have := three (w.send (by decide) hu ne.symm) iA iC ua vc ca.symm
    omega
  have := two (w.stored hu) (w.stored hv) uv
  omega

theorem Window.pair (w : Window X Y) (i j : Fin 4) (ne : i ≠ j) :
    8 ≤ size X Y i + size X Y j := by
  have ⟨_,_⟩ := w.account i j ne
  have ⟨_,_⟩ := w.account j i ne.symm
  omega

end Chess.FourSites
