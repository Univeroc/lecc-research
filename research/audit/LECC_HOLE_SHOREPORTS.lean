import LECC_HOLE_SHORESHAPE

/-! # Actual outside edges and their three different ordinary rows -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {l r : E → V}
namespace Stripe

/-- One actual external edge at each indicated vertex. -/
structure PortsAt (g : E → Sym2 V) (T : Finset E) (Z : Finset V) (J : Z → E) : Prop where
  ext : ∀ i, J i ∉ T
  atTip : ∀ i, i.val ∈ g (J i)
  only : ∀ i h, h ∉ T → i.val ∈ g h → h = J i

theorem Shore.ports (A : Shore g L e c a P B) :
    ∃ J, PortsAt g (region g L e c) (tips g (region g L e c) B) J := by
  have all (i : tips g (region g L e c) B) := A.outside i.property
  choose J out atTip using all
  exact ⟨J,out,atTip,fun i _ oh ih =>
    A.justOne (tipMem.mp i.property).1 oh ih (out i) (atTip i)⟩

theorem Shore.different (A : Shore g L e c a P B)
    {J : tips g (region g L e c) B → E}
    (port : PortsAt g (region g L e c) (tips g (region g L e c) B) J)
    (pr : Proper g s) (bd : ∀ h, s h < 3) : Function.Injective (fun i => s (J i)) := by
  let F := fun i => s (J i)
  have sub : range 3 ⊆ univ.image F := by
    intro t ht
    obtain ⟨x,hx,j,oj,xj,eq⟩ := A.loses.rowOutside A.cut A.big pr bd (mem_range.mp ht)
    let i : tips g (region g L e c) B := ⟨x,A.outAtTip hx oj xj⟩
    exact mem_image.mpr ⟨i,mem_univ _,(congrArg s (port.only i j oj xj)).symm.trans eq⟩
  have inj : Set.InjOn F ↑(univ : Finset (↥(tips g (region g L e c) B))) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    rw [card_univ,Fintype.card_coe,A.three,← card_range 3]
    exact card_le_card sub
  exact fun _ _ eq => inj (mem_univ _) (mem_univ _) eq

theorem Ends.ports (D : Ends g (region g L e c) B l r) (A : Shore g L e c a P B)
    (pr : Proper g s) (bd : ∀ h, s h < 3) :
    ∃ J, PortsAt g (region g L e c) (Splice.tips l (region g L e c)) J ∧
      Function.Injective (fun i => s (J i)) := by
  rw [D.tipsEq]
  obtain ⟨J,pt⟩ := A.ports
  exact ⟨J,pt,A.different pt pr bd⟩

#print axioms Ends.ports

end Stripe

end
end LECC.Hole
