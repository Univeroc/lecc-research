import LECC_HOLE_SHOREMEET

/-! # A solution on the smaller graph supplies the outside colours and their signals -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {l r : E → V} {Z : Finset V}
namespace Stripe

open Splice.Tree (Edge net spoke)

omit [Fintype E] in
theorem PortsAt.rows {J : Z → E} (M : PortsAt g T Z J)
    (pr : Proper g s) (bd : ∀ h, s h < 3) (diff : Function.Injective (fun i => s (J i))) :
    ∃ d, Proper (replace g T Z) d ∧ ∀ h, d h < 3 := by
  let z : Ex T → ℕ := fun i => s i.val
  have ok : Proper (outside g T) z := by
    rintro i j ⟨ne,v,vi,vj⟩
    exact pr _ _ ⟨fun eq => ne (Subtype.ext eq),v,vi,vj⟩
  have ord := Splice.Tree.ordinary diff (fun i => bd _)
  refine ⟨_,M.merge ok ord,?_⟩
  rintro (h|p)
  · exact bd _
  exact Splice.Tree.bound (fun i => s (J i)) p

theorem PortsAt.solve {J : Z → E} (M : PortsAt g T Z J)
    (nl : ∀ i, ¬ (g i).IsDiag) (size : Z.card = 3) (hi : 9 < T.card)
    (small : LECC.Ports.Smaller 3 (Fintype.card E)) (ins : Instance g L 3)
    (pr : Proper g s) (bd : ∀ h, s h < 3) (diff : Function.Injective (fun i => s (J i)))
    (F : V → Finset ℕ) (Q : Finset ℕ)
    (length : ∀ i : Z, (F i.val).card = 3) (q3 : Q.card = 3) :
    ∃ d : Ex T → ℕ, Proper (outside g T) d ∧ (∀ h, d h ∈ L h.val) ∧
      ∃ y : Z → ℕ, Function.Injective y ∧ (∀ i, y i ∈ Q) ∧
      ∀ i, d (M.edge i) ∈ F i.val → y i ∈ F i.val → d (M.edge i) = y i := by
  obtain ⟨row,pd,rd⟩ := M.rows pr bd diff
  let K := Splice.Tree.list (fun i : Z => F i.val) Q
  let W := Sum.elim (fun h : Ex T => L h.val) K
  have big : ∀ i, 3 ≤ (W i).card := by
    rintro (h|⟨i,k⟩)
    · exact (ins.size _).ge
    change 3 ≤ (if k = 0 then Q else F i.val).card
    split
    · exact q3.ge
    exact (length _).ge
  obtain ⟨b,ok,bk⟩ := small _ _ (short size hi) _ (noLoop nl T Z) row pd rd W big
  obtain ⟨ext,fit⟩ := M.split ok
  have read := Splice.Tree.read (L := fun i : Z => F i.val) (Q := Q)
    fit (fun p => bk (.inr p)) length
  exact ⟨_,ext,fun h => bk (.inl h),_,read⟩

#print axioms PortsAt.rows
#print axioms PortsAt.solve

end Stripe

end
end LECC.Hole
