module

public import ChessPerfectPlay.Chess5154.StripFamilies

@[expose] public section

/-!
# Binomial lower bounds for every legal Black strategy in the full-placement graph model
-/

namespace Chess.Strip

variable {m n i : ℕ} {G : Finset Post}

theorem left_reach (ok : Graph (side m) .black G) (mem : P m ∈ G)
    (lo : 2 ≤ i) (hi : i ≤ 4) : charged (side m) G (add (left i) (extras 6 m)) := by
  have start : charged (side m) G (first m) := ⟨(5,6),highE m,mem⟩
  by_cases eq : i = 3
  · subst i; exact start
  have freeI : i ∉ extras 6 m := fun a ↦ by have := wing_file (extrasP m) a; omega
  have adj : Nat.dist 3 i = 1 := by unfold Nat.dist; omega
  have step : Slide (side m) (first m) 3 i := by
    refine ⟨by simp [first,add,left],⟨lo,by unfold side; omega⟩,?_,?_⟩
    · simp [first,add,left,eq,freeI]
    simp [first,add,left,gate,slot]; omega
  have no : 3 ∉ extras 6 m := fun a ↦ by have := wing_file (extrasP m) a; omega
  have move : moveB (first m) 3 i = add (left i) (extras 6 m) := by
    simp [moveB,first,add,left,no]
  rw [←move]
  exact start.slide ok (big m) (first_ready m) (Or.inl rfl) step adj

theorem lowerP (ok : Graph (side m) .black G) (mem : P m ∈ G) :
    6 * (2*m+1).choose m ≤ G.card := by
  have inj : Function.Injective left := by intro i j e; simpa [left] using e
  have h := product_lower ok (big m) (extrasP m) (Finset.Icc 2 4) left inj (by
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hi
    exact ⟨left_anchor (big m) a b,left_reach ok mem a b⟩)
  rw [show (Finset.Icc (2 : ℕ) 4).card = 3 by decide,show side m - 4 = 2*m+1 by
    unfold side; omega] at h
  omega

def shelter (i : ℕ) := guard (light i)

theorem light_good (lo : 7 ≤ i) (hi : i ≤ n+1) :
    low n (light i) ∧ ¬hazard (light i) ∧ ∀ j, light i ≠ slot j := by
  refine ⟨?_,?_,?_⟩
  · simp only [low,light,rangeOK]; omega
  · simp only [hazard,light]; omega
  intro j e
  simp only [light,slot,Prod.mk.injEq] at e
  omega

theorem shelter_anchor (lo : 7 ≤ i) (hi : i ≤ n+1) : Anchor n (shelter i) := by
  obtain ⟨l,g,a⟩ := light_good lo hi
  constructor
  · refine ⟨l,g,?_,fun b ↦ a _ b.2⟩
    simp [shelter,guard,rangeOK]; omega
  · exact Or.inr ⟨by simp [shelter,guard,gate],rfl⟩
  · simp [shelter,guard]
  exact fun j _ ↦ a j

theorem cross (hm : 1 ≤ m) (ok : Graph (side m) .black G) (mem : Q m ∈ G) :
    charged (side m) G (add (shelter 7) (extras 8 (m-1))) := by
  let s := extras 8 (m-1)
  have bigN : 7 ≤ side m := by unfold side; omega
  have free (i : ℕ) (hi : i < 8) : i ∉ s := by
    intro h
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
    omega
  have start : charged (side m) G (second m) := ⟨(5,6),highE m,mem⟩
  have unit (i : ℕ) (l : 5 ≤ i) (r : i ≤ 7) :
      charged (side m) G (add (guard (i-1,2)) s) → charged (side m) G (add (guard (i,2)) s) := by
    intro seenI
    have a : low (side m) (i-1,2) := by simp [low,rangeOK]; omega
    have b : low (side m) (i,2) := by simp [low,rangeOK]; omega
    have openI (j : ℕ) (jl : 4 ≤ j) (jh : j ≤ 7) :
        ¬bishop (second m) (j,2) := by
      change ¬bishop (add (guard (4,2)) s) (j,2)
      rintro ⟨here,eq⟩
      simp [add,guard,free j (by omega)] at here
      simp [slot] at eq
      omega
    have g := kingReady (second_ready m) a (by simp [hazard]) (openI _ (by omega) (by omega))
    have block : Fixed (moveK (second m) (i-1,2)) :=
      Or.inr ⟨by simp [moveK,second,add,guard,gate],rfl⟩
    have aStep : near (i-1,2) (i,2) := by simp [near,Nat.dist]; omega
    exact charged.walk (w := add (guard (i-1,2)) s) (y := (i,2))
      ok (big m) g block seenI b (by simp [hazard]) (openI i (by omega) r) aStep
  exact unit 7 (by decide) le_rfl (unit 6 (by decide) (by decide) (unit 5 le_rfl (by decide) start))

set_option maxHeartbeats 1000000 in
theorem visit (hm : 1 ≤ m) (ok : Graph (side m) .black G) (mem : Q m ∈ G)
    (lo : 7 ≤ i) (hi : i ≤ side m+1) :
    charged (side m) G (add (shelter i) (extras 8 (m-1))) := by
  induction i,lo using Nat.le_induction with
  | base => exact cross hm ok mem
  | succ j h step =>
    have a := shelter_anchor h (Nat.le_of_succ_le hi)
    obtain ⟨l,g,f⟩ := light_good (Nat.le_succ_of_le h) hi
    exact (step (Nat.le_of_succ_le hi)).walk ok (big m) (a.ok (extrasQ m))
      (a.locked _) l g (fun x ↦ f _ x.2) (by simp [near,add,shelter,guard,light,Nat.dist]; omega)

theorem lowerQ (hm : 1 ≤ m) (ok : Graph (side m) .black G) (mem : Q m ∈ G) :
    4*m * (2*m+1).choose (m-1) ≤ G.card := by
  have inj : Function.Injective shelter := by
    intro i j e
    exact congrArg (fun c ↦ c.king.1) e
  have h := product_lower ok (big m) (extrasQ m) (Finset.Icc 7 (side m+1)) shelter inj (by
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hi
    exact ⟨shelter_anchor a b,visit hm ok mem a b⟩)
  rw [Nat.card_Icc,show side m+1+1-7 = 2*m by unfold side; omega,
    show side m-4 = 2*m+1 by unfold side; omega] at h
  calc
    _ = 2 * (2 * m * (2*m+1).choose (m-1)) := by ring
    _ ≤ _ := h

end Chess.Strip
