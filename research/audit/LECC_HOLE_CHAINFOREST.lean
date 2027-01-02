import LECC_HOLE_CHAINENDS

/-! # Strict Hall expansion for every nonempty set of degree-two vertices -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {D Z : Finset V} {m : E} {o : E → ℕ}
namespace Stripe

def neighbours (g : E → Sym2 V) (T : Finset E) (B : V → Prop) (Z : Finset V) :=
  bank g (chosen g T Z) (fun x => ¬ B x)

omit [Fintype E] in
theorem groupLeft (cut : Bipartition g T B) (sel : Z ⊆ bank g T B) :
    bank g (chosen g T Z) B = Z := by
  ext x
  rw [bankMem]
  constructor
  · rintro ⟨⟨j,hj,xj⟩,bx⟩
    obtain ⟨jr,y,yz,yj⟩ := chosenMem.mp hj
    exact (cut.unique jr xj yj bx (bankMem.mp (sel yz)).2).symm ▸ yz
  intro xz
  obtain ⟨⟨j,hj,xj⟩,bx⟩ := bankMem.mp (sel xz)
  exact ⟨⟨j,chosenMem.mpr ⟨hj,x,xz,xj⟩,xj⟩,bx⟩

omit [Fintype E] in
theorem groupAll (cut : Bipartition g T B) (sel : Z ⊆ bank g T B)
    (x) (hx : x ∈ bank g (chosen g T Z) B) :
    arms g (chosen g T Z) x = arms g T x := by
  rw [groupLeft cut sel] at hx
  apply Subset.antisymm (armsSub _ chosenSub)
  intro i hi
  obtain ⟨ht,xi⟩ := arm.mp hi
  exact arm.mpr ⟨chosenMem.mpr ⟨ht,x,hx,xi⟩,xi⟩

theorem Bank.forest (H : Bank g L k e c a P B)
    (sel : Z ⊆ tips g (region g L e c) B) (ne : Z.Nonempty) :
    Z.card < (neighbours g (region g L e c) B Z).card := by
  have sub : Z ⊆ bank g (region g L e c) B := fun _ h => (tipMem.mp (sel h)).1
  obtain ⟨u,uz⟩ := ne
  obtain ⟨⟨m,mr,um⟩,bu⟩ := bankMem.mp (sub uz)
  obtain ⟨o,tr⟩ := regionMem.mp mr
  have F : Strip g L k e c a P B Z m o u := ⟨H,sel,tr,uz,um⟩
  have two := (F.terminals.1.ge.trans (card_le_card F.frozenEnds))
  have ct := H.census tr um bu (chosenMem.mpr ⟨tr.here,u,uz,um⟩) chosenSub
    (groupAll H.cut sub)
  rw [groupLeft H.cut sub] at ct
  unfold neighbours
  omega

theorem Bank.extra (H : Bank g L k e c a P B)
    (sel : Z ⊆ tips g (region g L e c) B) (ne : Z.Nonempty)
    (v : V) :
    Z.card ≤ ((neighbours g (region g L e c) B Z).erase v).card := by
  have := H.forest sel ne
  have := pred_card_le_card_erase (s := neighbours g (region g L e c) B Z) (a := v)
  omega

#print axioms Bank.forest
#print axioms Bank.extra

end Stripe

end
end LECC.Hole
