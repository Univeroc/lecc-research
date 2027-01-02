import Mathlib.Data.Finset.Card

/-!
Offline completion of chains of adjacent edge pairs.
Each pair has a common set of colours to avoid at its middle vertex.
The obstruction relation uses just the original lists.
-/

namespace LECC.Delayed
open Finset
abbrev Palette := Finset ℕ
abbrev Pair := Palette × Palette

def Ban (b : Pair) (p q : ℕ) : Prop :=
  ∃ C : Palette, p ∉ C ∧ q ∉ C ∧ b.1 = insert p C ∧ b.2 = insert q C

def Room (b : Pair) (s : Palette) : Prop :=
  s.card + 2 ≤ b.1.card ∧ s.card + 2 ≤ b.2.card

def Fill (b : Pair) (s : Palette) (p q : ℕ) : Prop :=
  ∃ a ∈ b.1, ∃ d ∈ b.2, a ∉ s ∧ d ∉ s ∧ a ≠ p ∧ d ≠ q ∧ a ≠ d

variable {b : Pair} {s A : Palette} {p q r t : ℕ}

private theorem fresh (h : s.card + 2 ≤ A.card) (p : ℕ) :
    ∃ a ∈ A, a ∉ s ∧ a ≠ p := by
  by_contra hn
  have sub : A ⊆ insert p s := by
    intro a ha
    rw [mem_insert]
    by_contra hh
    exact hn ⟨a,ha,fun h' => hh (.inr h'),fun he => hh (.inl he)⟩
  have := card_le_card sub
  have := card_insert_le p s
  omega

private theorem tight (h : s.card + 2 ≤ A.card)
    (unique : ∀ a ∈ A, a ∉ s → a ≠ p → a = r) :
    p ∉ insert r s ∧ A = insert p (insert r s) := by
  have sub : A ⊆ insert p (insert r s) := by
    intro a ha
    simp only [mem_insert]
    by_cases hp : a = p
    · exact .inl hp
    by_cases hs : a ∈ s
    · exact .inr (.inr hs)
    exact .inr (.inl (unique a ha hs hp))
  have le := card_le_card sub
  have hr := card_insert_le r s
  have hp := card_insert_le p (insert r s)
  refine ⟨?_,eq_of_subset_of_card_le sub (by omega)⟩
  intro hmem
  rw [insert_eq_of_mem hmem] at le
  omega

theorem fillPair (room : Room b s) (good : ¬Ban b p q) : Fill b s p q := by
  by_contra hn
  obtain ⟨a,ha,sa,pa⟩ := fresh room.1 p
  obtain ⟨d,hd,sd,qd⟩ := fresh room.2 q
  have eq : a = d := by
    by_contra ne
    exact hn ⟨a,ha,d,hd,sa,sd,pa,qd,ne⟩
  subst d
  obtain ⟨hp,e⟩ := tight (r := a) (p := p) room.1 (by
    intro x hx sx px
    by_contra ne
    exact hn ⟨x,hx,a,hd,sx,sd,px,qd,ne⟩)
  obtain ⟨hq,f⟩ := tight (r := a) (p := q) room.2 (by
    intro x hx sx qx
    by_contra ne
    exact hn ⟨a,ha,x,hx,sa,sx,pa,qx,Ne.symm ne⟩)
  exact good ⟨_,hp,hq,e,f⟩

theorem banShape (b : Pair) :
    (∀ p q, Ban b p q → p = q) ∨
    (∀ p q r t, Ban b p q → Ban b r t → p = r ∧ q = t) := by
  by_cases same : b.1 = b.2
  · left
    rintro p q ⟨C,hp,_,e,f⟩
    have m : p ∈ b.2 := by rw [← same,e]; exact mem_insert_self _ _
    rw [f,mem_insert] at m
    exact m.resolve_right hp
  right
  rintro p q r t ⟨C,hp,hq,e,f⟩ ⟨D,_,_,g,h⟩
  have ne : p ≠ q := fun he => same (by rw [e,f,he])
  have pno : p ∉ b.2 := by simp [f,ne,hp]
  have qno : q ∉ b.1 := by simp [e,Ne.symm ne,hq]
  have pm : p ∈ b.1 := by rw [e]; exact mem_insert_self _ _
  have qm : q ∈ b.2 := by rw [f]; exact mem_insert_self _ _
  rw [g,mem_insert] at pm qno
  rw [h,mem_insert] at qm pno
  exact ⟨pm.resolve_right fun m => pno (.inr m),
    qm.resolve_right fun m => qno (.inr m)⟩

def Obstruction : List Pair → ℕ → ℕ → Prop
  | [], p, q => p = q
  | b :: bs, p, q => ∃ r, Ban b p r ∧ Obstruction bs r q

theorem shape (bs : List Pair) :
    (∀ p q, Obstruction bs p q → p = q) ∨
    (∀ p q r t, Obstruction bs p q → Obstruction bs r t → p = r ∧ q = t) := by
  induction bs with
  | nil => exact .inl fun _ _ h => h
  | cons b bs ih =>
    rcases banShape b with diag|single <;> rcases ih with tail|one
    · left
      rintro p q ⟨x,a,d⟩
      exact (diag p x a).trans (tail x q d)
    · right
      rintro p q r t ⟨x,a,d⟩ ⟨y,f,g⟩
      obtain ⟨e,h⟩ := one x q y t d g
      exact ⟨(diag p x a).trans (e.trans (diag r y f).symm),h⟩
    · right
      rintro p q r t ⟨x,a,d⟩ ⟨y,f,g⟩
      obtain ⟨e,h⟩ := single p x r y a f
      exact ⟨e,(tail x q d).symm.trans (h.trans (tail y t g))⟩
    · right
      rintro p q r t ⟨x,a,d⟩ ⟨y,f,g⟩
      exact ⟨(single p x r y a f).1,(one x q y t d g).2⟩

def Extend : List Pair → List Palette → ℕ → ℕ → Prop
  | [], [], p, q => p ≠ q
  | b :: bs, s :: ss, p, q =>
    ∃ a ∈ b.1, ∃ d ∈ b.2, a ∉ s ∧ d ∉ s ∧ a ≠ p ∧ a ≠ d ∧ Extend bs ss d q
  | _, _, _, _ => False

theorem fillChain {bs : List Pair} {ss : List Palette}
    (good : ¬Obstruction bs p q) (room : List.Forall₂ Room bs ss) :
    Extend bs ss p q := by
  induction room generalizing p with
  | nil => exact good
  | @cons b s bs ss hs _ ih =>
    by_cases bad : ∃ r, Obstruction bs r q
    · obtain ⟨r,hr⟩ := bad
      obtain ⟨a,ha,d,hd,sa,sd,pa,dr,ad⟩ := fillPair (p := p) (q := r) hs
        (fun h => good ⟨r,h,hr⟩)
      refine ⟨a,ha,d,hd,sa,sd,pa,ad,ih ?_⟩
      intro clash
      apply dr
      rcases shape bs with diag|one
      · exact (diag d q clash).trans (diag r q hr).symm
      · exact (one d q r q clash hr).1
    · obtain ⟨a,ha,sa,pa⟩ := fresh hs.1 p
      obtain ⟨d,hd,sd,da⟩ := fresh hs.2 a
      exact ⟨a,ha,d,hd,sa,sd,pa,Ne.symm da,ih (fun h => bad ⟨d,h⟩)⟩

#print axioms fillPair
#print axioms shape
#print axioms fillChain

/- A step passes a chain and then chooses one colour at an ordinary edge.
   The last chain leads back to the starting edge. -/
abbrev Step := List Pair × Palette

def Can : List Step → List Pair → ℕ → ℕ → Prop
  | [], last, p, q => ¬Obstruction last p q
  | (gap,A) :: ds, last, p, q =>
    ∃ x ∈ A, ¬Obstruction gap p x ∧ Can ds last x q

theorem doubleFailure {ds : List Step} {last : List Pair}
    (wide : ∀ d ∈ ds, 2 ≤ d.2.card)
    (ne : p ≠ r) (f : ¬Can ds last p q) (g : ¬Can ds last r t) :
    q ≠ t ∧ (if ds.length % 2 = 0 then q = p ∧ t = r else q = r ∧ t = p) := by
  classical
  induction ds generalizing p r q t with
  | nil =>
    have a : Obstruction last p q := Classical.byContradiction fun h => f h
    have b' : Obstruction last r t := Classical.byContradiction fun h => g h
    rcases shape last with diag|one
    · obtain rfl := diag p q a
      obtain rfl := diag r t b'
      exact ⟨ne,by simp⟩
    · exact (ne (one p q r t a b').1).elim
  | cons z ds ih =>
    obtain ⟨gap,A⟩ := z
    have hA : 1 < A.card := wide (gap,A) (by simp)
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp hA
    have wi : ∀ d ∈ ds, 2 ≤ d.2.card := fun d hd => wide d (by simp [hd])
    have forced : ∀ a b, ¬Can ((gap,A)::ds) last a b →
        Obstruction gap a x ∨ Obstruction gap a y := by
      intro a b bad
      by_cases ax : Obstruction gap a x
      · exact Or.inl ax
      right
      by_contra ay
      exact (ih wi xy (q := b) (t := b)
        (fun h => bad ⟨x,hx,ax,h⟩) (fun h => bad ⟨y,hy,ay,h⟩)).1 rfl
    have bp := forced p q f
    have br := forced r t g
    have diag : ∀ a b, Obstruction gap a b → a = b := by
      rcases shape gap with d|one
      · exact d
      exfalso
      rcases bp with u|u <;> rcases br with v|v <;> exact ne (one _ _ _ _ u v).1
    have member : ∀ a, Obstruction gap a x ∨ Obstruction gap a y → a ∈ A := by
      intro a h
      rcases h with h|h
      · rwa [diag _ _ h]
      · rwa [diag _ _ h]
    have fq : ¬Can ds last r q :=
      fun h => f ⟨r,member r br,fun o => ne (diag _ _ o),h⟩
    have gt : ¬Can ds last p t :=
      fun h => g ⟨p,member p bp,fun o => ne (diag _ _ o).symm,h⟩
    obtain ⟨d,h⟩ := ih wi ne.symm fq gt
    refine ⟨d,?_⟩
    rw [List.length_cons]
    split <;> split at h <;> omega

/-- No list of future forbidden colours is needed to fix the ordinary edges. -/
theorem chooseCycle {ds : List Step} (last : List Pair) (start : Palette)
    (big : 2 ≤ start.card) (wide : ∀ d ∈ ds, 2 ≤ d.2.card)
    (even : (ds.length + 1) % 2 = 0) :
    ∃ p ∈ start, Can ds last p p := by
  obtain ⟨p,hp,r,hr,ne⟩ := one_lt_card.mp big
  by_contra bad
  have h := (doubleFailure (last := last) wide ne (q := p) (t := r)
    (fun f => bad ⟨p,hp,f⟩) (fun g => bad ⟨r,hr,g⟩)).2
  split at h
  · omega
  · exact ne h.1

#print axioms chooseCycle

def Prepared : List Step → List Pair → ℕ → ℕ → List ℕ → Prop
  | [], last, p, q, [] => ¬Obstruction last p q
  | (gap,A) :: ds, last, p, q, x :: xs =>
    x ∈ A ∧ ¬Obstruction gap p x ∧ Prepared ds last x q xs
  | _, _, _, _, _ => False

def Fits : List Step → List Pair → List (List Palette) → Prop
  | [], last, [ss] => List.Forall₂ Room last ss
  | (gap,_) :: ds, last, ss :: rest => List.Forall₂ Room gap ss ∧ Fits ds last rest
  | _, _, _ => False

def Completed : List Step → List Pair → ℕ → ℕ → List ℕ → List (List Palette) → Prop
  | [], last, p, q, [], [ss] => Extend last ss p q
  | (gap,A) :: ds, last, p, q, x :: xs, ss :: rest =>
    x ∈ A ∧ Extend gap ss p x ∧ Completed ds last x q xs rest
  | _, _, _, _, _, _ => False

theorem reserve {ds : List Step} {last : List Pair} (c : Can ds last p q) :
    ∃ xs, Prepared ds last p q xs := by
  induction ds generalizing p with
  | nil => exact ⟨[],c⟩
  | cons d ds ih =>
    obtain ⟨x,hx,g,next⟩ := c
    obtain ⟨xs,w⟩ := ih next
    exact ⟨x::xs,hx,g,w⟩

theorem recover {ds : List Step} {last : List Pair} {xs : List ℕ}
    {future : List (List Palette)}
    (w : Prepared ds last p q xs) (size : Fits ds last future) :
    Completed ds last p q xs future := by
  induction ds generalizing p xs future with
  | nil =>
    cases xs with
    | cons => exact False.elim w
    | nil =>
      cases future with
      | nil => exact False.elim size
      | cons ss rest =>
        cases rest with
        | nil => exact fillChain (bs := last) (ss := ss) (p := p) (q := q) w size
        | cons => exact False.elim size
  | cons d ds ih =>
    obtain ⟨gap,A⟩ := d
    cases xs with
    | nil => exact False.elim w
    | cons x xs =>
      cases future with
      | nil => exact False.elim size
      | cons ss rest =>
        obtain ⟨hx,g,t⟩ := w
        obtain ⟨s,u⟩ := size
        exact ⟨hx,fillChain g s,ih t u⟩

theorem delayedCycle {ds : List Step} (last : List Pair) (start : Palette)
    (big : 2 ≤ start.card) (wide : ∀ d ∈ ds, 2 ≤ d.2.card)
    (even : (ds.length + 1) % 2 = 0) :
    ∃ p ∈ start, ∃ xs, Prepared ds last p p xs ∧
      ∀ future, Fits ds last future → Completed ds last p p xs future := by
  obtain ⟨p,hp,c⟩ := chooseCycle last start big wide even
  obtain ⟨xs,w⟩ := reserve c
  exact ⟨p,hp,xs,w,fun _ size => recover w size⟩

#print axioms delayedCycle
end LECC.Delayed
