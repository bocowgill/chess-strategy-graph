module

public import ChessPerfectPlay.Chess5154.StripMoves

@[expose] public section

/-!
# Two constant waiting policies, with sizes of their explicit presentations
-/

namespace Chess.Strip

noncomputable section

open Classical

def turns : Finset Color := {.white,.black}
def pair : Finset Cell := {(5,6),(6,6)}
def rect (n : ℕ) := Finset.Icc 2 (n+1) ×ˢ Finset.Icc 6 (n+1)
def lounge (n k : ℕ) : Finset Camp :=
  (((Finset.Icc 2 (n+1) ×ˢ {2,3}) ×ˢ (Finset.Icc 2 (n+1)).powersetCard k).image
    (fun x ↦ (⟨x.1,x.2⟩ : Camp))).filter (Ready n)

def stage (n : ℕ) (s : Finset Camp) (t : Finset Cell) :=
  ((s ×ˢ t) ×ˢ turns).image fun x ↦ state n x.1.1 x.1.2 x.2

theorem both (c : Color) : c ∈ turns := by cases c <;> decide

variable {n k : ℕ} {w u : Camp} {z : Cell} {p : Post} {s : Finset Camp} {t : Finset Cell}

theorem enter {d : Color} (a : w ∈ s) (b : z ∈ t) : state n w z d ∈ stage n s t :=
  Finset.mem_image.mpr ⟨((w,z),d),Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨a,b⟩,both d⟩,rfl⟩

theorem unpack (h : p ∈ stage n s t) :
    ∃ w ∈ s, ∃ z ∈ t, ∃ d, p = state n w z d := by
  obtain ⟨⟨⟨w,z⟩,d⟩,inS,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨a,b⟩ := Finset.mem_product.mp (Finset.mem_product.mp inS).1
  exact ⟨_,a,_,b,d,rfl⟩

theorem stage_bound : (stage n s t).card ≤ s.card * t.card * 2 := by
  have v : turns.card = 2 := by decide
  apply Finset.card_image_le.trans
  rw [Finset.card_product,Finset.card_product,v]

theorem lounge_mem : w ∈ lounge n k ↔ Ready n w ∧ w.men.card = k := by
  refine ⟨fun h ↦ ?_,fun h ↦ ?_⟩
  · obtain ⟨i,r⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨a,m⟩,hx,rfl⟩ := Finset.mem_image.mp i
    exact ⟨r,(Finset.mem_powersetCard.mp (Finset.mem_product.mp hx).2).2⟩
  obtain ⟨g,sz⟩ := h
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(w.king,w.men),?_,rfl⟩,g⟩
  refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr g.king.1,?_⟩,
    Finset.mem_powersetCard.mpr ⟨fun j h ↦ Finset.mem_Icc.mpr (g.inside j h),sz⟩⟩
  have := g.king.2
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

theorem lounge_bound : (lounge n k).card ≤ 2 * n * n.choose k := by
  apply (Finset.card_filter_le _ _).trans
  apply Finset.card_image_le.trans
  rw [Finset.card_product,Finset.card_product,Finset.card_powersetCard,
    Nat.card_Icc,show n + 1 + 1 - 2 = n by omega,
    show ({2,3} : Finset ℕ).card = 2 by decide,mul_comm n 2]

theorem rect_mem : z ∈ rect n ↔ high n z := by
  rw [rect,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  rfl

theorem rect_size : (rect n).card = n * (n-4) := by
  rw [rect,Finset.card_product,Nat.card_Icc,Nat.card_Icc]
  congr 1

theorem alternate (large : 5 ≤ n) (mem : z ∈ pair) :
    high n z ∧ ∃ y ∈ pair, high n y ∧ near z y := by
  have a : high n (5,6) := by simp [high,rangeOK]; omega
  have b : high n (6,6) := by simp [high,rangeOK]; omega
  simp only [pair,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact ⟨a,(6,6),by decide,b,by simp [near,Nat.dist]⟩
  exact ⟨b,(5,6),by decide,a,by simp [near,Nat.dist]⟩

theorem defenseB (large : 5 ≤ n) (k : ℕ) :
    Graph n .black (stage n (lounge n k) pair) := by
  constructor
  · intro p h t
    obtain ⟨w,a,z,b,d,rfl⟩ := unpack h
    change d = .black at t
    subst d
    exact fun loss ↦ (lounge_mem.mp a).1.black (alternate large b).1 loss.1
  · intro p h t _
    obtain ⟨w,a,z,b,d,rfl⟩ := unpack h
    change d = .black at t
    subst d
    obtain ⟨up,y,m,up',go⟩ := alternate large b
    exact ⟨_,enter a m,blackStep (lounge_mem.mp a).1 up up' go⟩
  intro p h t q e
  obtain ⟨w,a,z,b,d,rfl⟩ := unpack h
  cases d with
  | black => exact (t rfl).elim
  | white =>
    obtain ⟨g,sz⟩ := lounge_mem.mp a
    obtain ⟨u,r,eq,rfl⟩ := whiteOnly g (alternate large b).1 e
    exact enter (lounge_mem.mpr ⟨r,eq.trans sz⟩) b

theorem upperB (large : 5 ≤ n) (g : Ready n w) (b : z ∈ pair) (d : Color) :
    ∃ G, Graph n .black G ∧ state n w z d ∈ G ∧ G.card ≤ 8*n*n.choose w.men.card := by
  refine ⟨_,defenseB large w.men.card,enter (lounge_mem.mpr ⟨g,rfl⟩) b,stage_bound.trans ?_⟩
  rw [show pair.card = 2 by decide]
  have h := lounge_bound (n := n) (k := w.men.card)
  nlinarith

structure Waits (n : ℕ) (s : Finset Camp) : Prop where
  ready : ∀ a ∈ s, Ready n a
  fixed : ∀ a ∈ s, Fixed a
  move : ∀ a ∈ s, ∃ b ∈ s, ∃ i j, Slide n a i j ∧ Nat.dist i j = 1 ∧ moveB a i j = b

theorem defenseW (large : 5 ≤ n) (h : Waits n s) :
    Graph n .white (stage n s (rect n)) := by
  constructor
  · intro p m t
    obtain ⟨w,a,z,b,d,rfl⟩ := unpack m
    change d = .white at t
    subst d
    exact fun loss ↦ (h.ready _ a).white (rect_mem.mp b) loss.1
  · intro p m t _
    obtain ⟨w,a,z,b,d,rfl⟩ := unpack m
    change d = .white at t
    subst d
    obtain ⟨_,u,i,j,slide,e,rfl⟩ := h.move _ a
    exact ⟨_,enter u b,bishopStep large (h.ready _ a) (rect_mem.mp b) slide e⟩
  intro p m t q e
  obtain ⟨w,a,z,b,d,rfl⟩ := unpack m
  cases d with
  | white => exact (t rfl).elim
  | black =>
    obtain ⟨y,up,_,rfl⟩ := blackOnly (h.ready _ a) (h.fixed _ a) (rect_mem.mp b) e
    exact enter a (rect_mem.mpr up)

theorem upperW (large : 5 ≤ n) (h : Waits n s) (sz : s.card ≤ 2)
    (a : w ∈ s) (u : high n z) (d : Color) :
    ∃ G, Graph n .white G ∧ state n w z d ∈ G ∧ G.card ≤ 4*n*(n-4) := by
  refine ⟨_,defenseW large h,enter a (rect_mem.mpr u),stage_bound.trans ?_⟩
  rw [rect_size]
  calc
    _ ≤ 2 * (n * (n-4)) * 2 := by gcongr
    _ = _ := by ring

end

end Chess.Strip
