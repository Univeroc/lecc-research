import Mathlib.Data.Finset.Card

/-!
Independent reservations on the neighbours of one matching edge.
The two sides of that edge have distinct neighbouring matching edges
across each port. The geometric hypotheses are checked in the note.
-/

namespace LECC.DelayLimit
open Finset
abbrev Palette := Finset ℕ

def Compatible (A U W : Palette) : Prop :=
  ∀ x ∈ U, ∀ y ∈ W, x ∈ A → y ∈ A → x = y

/-- U is the offer on the middle matching edge, W the opposite offer.
    A is the intervening edge list. -/
theorem mustCharge {A U W : Palette} {k : ℕ}
    (wide : 2 ≤ (A ∩ U).card) (other : W.Nonempty) (subset : W ⊆ A)
    (first : Prop) (late : ¬first → Compatible A U W)
    (B : Palette) (core : B ⊆ A)
    (big : first → k - 1 ≤ B.card) (size : A.card = k) :
    first ∧ (B ∩ U).Nonempty := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp wide
  obtain ⟨u,v⟩ := mem_inter.mp hx
  obtain ⟨s,t⟩ := mem_inter.mp hy
  obtain ⟨z,hz⟩ := other
  have f : first := by
    by_contra h
    exact ne ((late h x v z hz u (subset hz)).trans (late h y t z hz s (subset hz)).symm)
  refine ⟨f,?_⟩
  by_contra hn
  have dx : x ∉ B := fun h => hn ⟨x,mem_inter.mpr ⟨h,v⟩⟩
  have dy : y ∉ B := fun h => hn ⟨y,mem_inter.mpr ⟨h,t⟩⟩
  have dy' : y ∉ insert x B := by simp [ne.symm,dy]
  have sub : insert y (insert x B) ⊆ A :=
    insert_subset s (insert_subset u core)
  have le := card_le_card sub
  rw [card_insert_of_notMem dy',card_insert_of_notMem dx] at le
  have := big f
  omega

variable {I : Type}

/-- k-1 identical-list neighbours and k neighbours with overlap
    at least two force the offer to be a singleton. -/
theorem forcedSingle {k : ℕ} (P U : Palette) (A B W : I → Palette)
    (first : I → Prop) (near dual bill : Finset I)
    (sub : U ⊆ P) (psize : P.card = k) (nonempty : U.Nonempty)
    (enough : k ≤ near.card) (both : k-1 ≤ dual.card) (incl : dual ⊆ near)
    (equal : ∀ i ∈ dual, A i = P)
    (meet : ∀ i ∈ near, 2 ≤ (A i ∩ P).card)
    (sizes : ∀ i ∈ near, (A i).card = k)
    (opposite : ∀ i ∈ near, (W i).Nonempty ∧ W i ⊆ A i)
    (early : ∀ i ∈ near, first i → B i ⊆ A i ∧ k-1 ≤ (B i).card)
    (late : ∀ i ∈ near, ¬first i → Compatible (A i) U (W i))
    (charge : ∀ i ∈ near, first i → (B i ∩ U).Nonempty → i ∈ bill)
    (budget : 2 ≤ U.card → bill.card + 1 ≤ U.card) :
    U.card = 1 := by
  have pos := card_pos.mpr nonempty
  have le := card_le_card sub
  have take : ∀ i ∈ near, 2 ≤ (A i ∩ U).card → i ∈ bill := by
    intro i hi wide
    by_cases hf : first i
    · obtain ⟨sb,bg⟩ := early i hi hf
      obtain ⟨w,m⟩ := opposite i hi
      obtain ⟨_,hit⟩ := mustCharge wide w m (first i) (late i hi) (B i) sb
        (fun _ => bg) (sizes i hi)
      exact charge i hi hf hit
    · obtain ⟨w,m⟩ := opposite i hi
      exact (hf (mustCharge wide w m (first i) (late i hi) (A i)
        (fun _ h => h) (fun _ => by rw [sizes i hi]; omega) (sizes i hi)).1).elim
  by_contra hn
  have bi : 2 ≤ U.card := by omega
  have lim := budget bi
  have db : dual ⊆ bill := by
    intro i hi
    apply take i (incl hi)
    rw [equal i hi,inter_eq_right.mpr sub]
    exact bi
  have := card_le_card db
  have full : U = P := eq_of_subset_of_card_le sub (by omega)
  have nb : near ⊆ bill := by
    intro i hi
    apply take i hi
    rw [full]
    exact meet i hi
  have := card_le_card nb
  omega

/-- One eight-position block, colours numbered 0 to 3, missing h. -/
def ok (a b h : ℕ) : Prop := a = b ∨ a = h ∨ b = h

theorem eight (a b c d e f g h : ℕ)
    (ha : a < 4 ∧ a ≠ 3) (hb : b < 4 ∧ b ≠ 3)
    (hc : c < 4 ∧ c ≠ 0) (hd : d < 4 ∧ d ≠ 2)
    (he : e < 4 ∧ e ≠ 1) (hf : f < 4 ∧ f ≠ 0)
    (hg : g < 4 ∧ g ≠ 3) (hh : h < 4 ∧ h ≠ 3)
    (ab : ok a b 3) (ac : ok a c 0) (bc : ok b c 3)
    (bd : ok b d 2) (cd : ok c d 2) (ce : ok c e 0)
    (de : ok d e 1) (df : ok d f 0) (ef : ok e f 1)
    (eg : ok e g 3) (fg : ok f g 0) (fh : ok f h 3)
    (gh : ok g h 3) : False := by
  unfold ok at *
  grind

/-- Accounting after extracting the exceptional row edges and projecting
    the bad complementary edges back through their two ports. -/
theorem lossCount (n x y f d lift : ℕ)
    (sites : f ≤ x + 2*y) (bad : d ≤ y + 4*f)
    (projected : lift ≤ d) (required : n ≤ lift) :
    n ≤ 4*x + 9*y := by omega

theorem lossCountGeneral (n x y f d lift arms : ℕ)
    (sites : f ≤ x + 2*y) (bad : d ≤ y + arms*f)
    (projected : lift ≤ d) (required : n ≤ lift) :
    n ≤ arms*x + (arms*2+1)*y := by
  have bound := Nat.mul_le_mul_left arms sites
  rw [Nat.mul_add,← Nat.mul_assoc] at bound
  rw [Nat.add_mul, Nat.one_mul]
  omega

#print axioms mustCharge
#print axioms forcedSingle
#print axioms eight
#print axioms lossCount
#print axioms lossCountGeneral
end LECC.DelayLimit
