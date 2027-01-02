import LECC_HOLE_SHOREMEET

/-! # Putting the interior solution and the exterior solution on the original edge type -/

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

theorem Ends.install (D : Ends g (region g L e c) B l r) (A : Shore g L e c a P B)
    {J : Splice.tips l (region g L e c) → E}
    (M : PortsAt g (region g L e c) (Splice.tips l (region g L e c)) J)
    {F : V → Finset ℕ} (same : ∀ i ∈ region g L e c, L i = F (l i))
    {z : Ex (region g L e c) → ℕ} (ok : Proper (outside g (region g L e c)) z)
    (allow : ∀ h, z h ∈ L h.val)
    (inside : Splice.Avoid l r (region g L e c) F (fun i => z (M.edge i)) d) :
    Sol g L := by
  let m (i : E) := if hi : i ∈ region g L e c then d i else z ⟨i,hi⟩
  have mix ⦃i j⦄ (hi : i ∈ region g L e c) (nj : j ∉ region g L e c) (adj : Adj g i j) :
      m i ≠ m j := by
    obtain ⟨_,x,xi,xj⟩ := adj
    have bx : B x := by
      by_contra nx
      exact nj (A.inside (bankMem.mpr ⟨⟨i,hi,xi⟩,nx⟩) xj)
    have xt := A.outAtTip (bankMem.mpr ⟨⟨i,hi,xi⟩,bx⟩) nj xj
    let p : Splice.tips l (region g L e c) := ⟨x,D.tipsEq.symm ▸ xt⟩
    have eq : (⟨j,nj⟩ : Ex (region g L e c)) = M.edge p := Subtype.ext (M.only p j nj xj)
    simp only [m,dite_eq_left hi,dite_eq_right nj,eq]
    exact (inside.2 p i hi (D.same hi bx xi)).symm
  refine ⟨m,?_,?_⟩
  · intro i j adj
    by_cases hi : i ∈ region g L e c
    · by_cases hj : j ∈ region g L e c
      · simp only [m,dite_eq_left hi,dite_eq_left hj]
        intro eq
        apply adj.1
        rcases D.common hi hj adj with same|same
        · exact inside.1.left hi hj same eq
        exact inside.1.plain hi hj same eq
      exact mix hi hj adj
    by_cases hj : j ∈ region g L e c
    · exact (mix hj hi (flip adj)).symm
    simp only [m,dite_eq_right hi,dite_eq_right hj]
    obtain ⟨n,x,xi,xj⟩ := adj
    exact ok _ _ ⟨fun eq => n (congrArg Subtype.val eq),x,xi,xj⟩
  intro i
  by_cases hi : i ∈ region g L e c
  · simp only [m,dite_eq_left hi,same i hi]
    exact inside.1.listed hi
  simp only [m,dite_eq_right hi]
  exact allow ⟨i,hi⟩

#print axioms Ends.install

end Stripe

end
end LECC.Hole
