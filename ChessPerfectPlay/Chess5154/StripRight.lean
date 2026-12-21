module

public import ChessPerfectPlay.Chess5154.StripCharge

@[expose] public section

/-!
# All right-wing configurations at any unobstructed king location
-/

namespace Chess.Strip

abbrev wing (n k : ℕ) := Tokens.Pool 6 (n+1) k

def add (b : Camp) (s : Finset ℕ) : Camp := ⟨b.king,b.men ∪ s⟩

structure Anchor (n : ℕ) (b : Camp) : Prop where
  ready : Ready n b
  fixed : Fixed b
  left : ∀ i ∈ b.men, i < 6
  away : ∀ i, 6 ≤ i → b.king ≠ slot i

variable {n k i j : ℕ} {b c : Camp} {s t : Finset ℕ} {G : Finset Post}

theorem wing_size (n k : ℕ) : (wing n k).card = (n-4).choose k := by
  rw [wing,Tokens.Pool,Finset.card_powersetCard,Nat.card_Icc]
  congr 1

theorem wing_file (m : s ∈ wing n k) (hit : i ∈ s) : 6 ≤ i ∧ i ≤ n+1 :=
  Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp m).1 hit)

theorem Anchor.ok (h : Anchor n b) (m : s ∈ wing n k) : Ready n (add b s) := by
  refine ⟨h.ready.king,h.ready.clear,?_,?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with l|r
    · exact h.ready.inside _ l
    have := wing_file m r
    exact ⟨by omega,this.2⟩
  rintro ⟨mem,eq⟩
  rcases Finset.mem_union.mp mem with l|r
  · exact h.ready.empty ⟨l,eq⟩
  exact h.away _ (wing_file m r).1 eq

theorem Anchor.locked (h : Anchor n b) (s : Finset ℕ) : Fixed (add b s) := by
  rcases h.fixed with q|⟨r,u⟩
  · exact Or.inl q
  exact Or.inr ⟨Finset.mem_union_left _ r,u⟩

theorem Anchor.size (h : Anchor n b) (m : s ∈ wing n k) :
    (add b s).men.card = b.men.card + k := by
  have disj : Disjoint b.men s := Finset.disjoint_left.mpr fun i l r ↦
    (h.left i l).not_ge (wing_file m r).1
  rw [add,Finset.card_union_of_disjoint disj,(Finset.mem_powersetCard.mp m).2]

theorem recover (hb : Anchor n b) (hc : Anchor n c)
    (ms : s ∈ wing n k) (mt : t ∈ wing n k) (e : add b s = add c t) :
    b = c ∧ s = t := by
  have pass (b c : Camp) (s t : Finset ℕ) (x : Anchor n b) (y : Anchor n c)
      (u : s ∈ wing n k) (v : t ∈ wing n k) (a : add b s = add c t) :
      b.men ⊆ c.men ∧ s ⊆ t := by
    have union : b.men ∪ s = c.men ∪ t := congrArg Camp.men a
    constructor
    · intro i hi
      have hit : i ∈ b.men ∪ s := Finset.mem_union_left _ hi
      rw [union] at hit
      exact (Finset.mem_union.mp hit).resolve_right fun r ↦
        (x.left i hi).not_ge (wing_file v r).1
    intro i hi
    have hit : i ∈ b.men ∪ s := Finset.mem_union_right _ hi
    rw [union] at hit
    exact (Finset.mem_union.mp hit).resolve_left fun l ↦
      (y.left i l).not_ge (wing_file u hi).1
  obtain ⟨x,y⟩ := pass _ _ _ _ hb hc ms mt e
  obtain ⟨x',y'⟩ := pass _ _ _ _ hc hb mt ms e.symm
  have eqK := congrArg Camp.king e
  change b.king = c.king at eqK
  have eqB := x.antisymm x'
  exact ⟨by cases b; cases c; simp_all,y.antisymm y'⟩

theorem Anchor.rearrange (h : Anchor n b) (ok : Graph n .black G)
    (large : 5 ≤ n) (mem : s ∈ wing n k) (atS : charged n G (add b s)) :
    ∀ t ∈ wing n k, charged n G (add b t) := by
  refine Tokens.fill (P := fun a ↦ charged n G (add b a)) ?_ mem atS
  intro a ha seenA i hi j hj gap dist
  have lo := Finset.mem_Icc.mp hj
  have l : i ∉ b.men := fun e ↦ (h.left _ e).not_ge (wing_file ha hi).1
  have r : j ∉ b.men := fun e ↦ (h.left _ e).not_ge lo.1
  have step : Slide n (add b a) i j :=
    ⟨Finset.mem_union_right _ hi,⟨by omega,lo.2⟩,by simp [add,r,gap],h.away _ lo.1⟩
  have eq : moveB (add b a) i j = add b (insert j (a.erase i)) := by
    simp [moveB,add,Finset.erase_union_distrib,Finset.erase_eq_of_notMem l]
  rw [←eq]
  exact seenA.slide ok large (h.ok ha) (h.locked a) step dist


/-- Every available king or left bishop choice can be combined with every
right-hand subset. Distinctness follows by splitting off the files below six. -/
theorem product_lower (ok : Graph n .black G) (large : 5 ≤ n)
    (mem : s ∈ wing n k) (choices : Finset ℕ) (f : ℕ → Camp)
    (inj : Function.Injective f)
    (can : ∀ i ∈ choices, Anchor n (f i) ∧ charged n G (add (f i) s)) :
    2 * (choices.card * (n-4).choose k) ≤ G.card := by
  let F (v : ℕ × Finset ℕ) := add (f v.1) v.2
  rw [←wing_size,←Finset.card_product]
  apply count ok _ F
  · intro a ha b hb eq
    obtain ⟨ia,ma⟩ := Finset.mem_product.mp ha
    obtain ⟨ib,mb⟩ := Finset.mem_product.mp hb
    obtain ⟨left,right⟩ := recover (can _ ia).1 (can _ ib).1 ma mb eq
    exact Prod.ext (inj left) right
  intro a ha
  obtain ⟨i,m⟩ := Finset.mem_product.mp ha
  obtain ⟨anchor,hit⟩ := can _ i
  exact ⟨anchor.ok m,anchor.locked _,anchor.rearrange ok large mem hit _ m⟩

end Chess.Strip
