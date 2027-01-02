import LECC_HOLE_SHOREFOUR
import LECC_HOLE_JOINSIZE

/-! # Choosing the two endpoints of each interior edge in its fixed bipartition -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop}
namespace Stripe

structure Ends (g : E → Sym2 V) (T : Finset E) (B : V → Prop) (l r : E → V) : Prop where
  cut : Bipartition g T B
  eq : ∀ ⦃i⦄, i ∈ T → g i = s(l i,r i)
  left : ∀ ⦃i⦄, i ∈ T → B (l i)
  right : ∀ ⦃i⦄, i ∈ T → ¬ B (r i)

variable {l r : E → V}

omit [Fintype E] in
theorem getEnds (cut : Bipartition g T B) (ne : T.Nonempty) : ∃ l r, Ends g T B l r := by
  obtain ⟨h,hh⟩ := ne
  have all (i : E) : ∃ u v, i ∈ T → g i = s(u,v) ∧ B u ∧ ¬ B v := by
    by_cases hi : i ∈ T
    · obtain ⟨u,v,ok⟩ := cut hi
      exact ⟨u,v,fun _ => ok⟩
    obtain ⟨u,v,_⟩ := cut hh
    exact ⟨u,v,fun he => (hi he).elim⟩
  choose l r p using all
  exact ⟨l,r,cut,fun i h => (p i h).1,fun i h => (p i h).2.1,fun i h => (p i h).2.2⟩

namespace Ends

omit [Fintype E]

theorem swap (D : Ends g T B l r) : Ends g T (fun x => ¬ B x) r l :=
  ⟨D.cut.swap,fun _ hi => (D.eq hi).trans Sym2.eq_swap,D.right,fun _ hi => not_not.mpr (D.left hi)⟩

theorem inc (D : Ends g T B l r) (hi : i ∈ T) : l i ∈ g i := by simp [D.eq hi]

theorem same (D : Ends g T B l r) (hi : i ∈ T) (bu : B u) (ui : u ∈ g i) : l i = u :=
  D.cut.unique hi (D.inc hi) ui (D.left hi) bu

theorem side (D : Ends g T B l r) : T.image l = bank g T B := by
  ext u
  rw [mem_image,bankMem]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi,D.inc hi⟩,D.left hi⟩
  rintro ⟨⟨i,hi,ui⟩,bu⟩
  exact ⟨i,hi,D.same hi bu ui⟩

theorem piles (D : Ends g T B l r) (hu : u ∈ bank g T B) :
    Splice.pile l T u = arms g T u := by
  ext i
  rw [Splice.atPile,arm]
  exact ⟨fun ⟨hi,eq⟩ => ⟨hi,eq ▸ D.inc hi⟩,fun ⟨hi,ui⟩ =>
    ⟨hi,D.same hi (bankMem.mp hu).2 ui⟩⟩

theorem tipsEq (D : Ends g T B l r) : Splice.tips l T = tips g T B := by
  ext u
  rw [Splice.tipMem,tipMem,D.side]
  by_cases hu : u ∈ bank g T B
  · rw [D.piles hu]
  simp [hu]

theorem common (D : Ends g T B l r) (hi : i ∈ T) (hj : j ∈ T) (adj : Adj g i j) :
    l i = l j ∨ r i = r j := by
  obtain ⟨_,x,xi,xj⟩ := adj
  by_cases bx : B x
  · exact .inl ((D.same hi bx xi).trans (D.same hj bx xj).symm)
  exact .inr ((D.swap.same hi bx xi).trans (D.swap.same hj bx xj).symm)

end Ends

#print axioms getEnds
#print axioms Ends.tipsEq

end Stripe

end
end LECC.Hole
