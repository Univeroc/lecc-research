import LECC_HOLE_SHOREENDS

/-! # Turning the actual orbit into a connected shape with one list at each left star -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {l r : E → V}
namespace Stripe

theorem Ends.shape (D : Ends g (region g L e c) B l r)
    (A : Shore g L e c a P B) : Splice.Shape l r (region g L e c) := by
  refine ⟨?_,?_,D.tipsEq.symm ▸ A.three,?_⟩
  · intro u hu
    rw [D.side] at hu
    rw [D.piles hu]
    have lo := A.lower hu
    have hi := A.small u
    omega
  · intro v hv
    rw [D.swap.side] at hv
    rw [D.swap.piles hv]
    exact A.full v hv
  intro Z sub ne closed
  have pass ⦃i d⦄ (tr : Travel g L e c i d) : l e ∈ Z ↔ l i ∈ Z := by
    induction tr with
    | start => rfl
    | @step i j b old adj mv ih =>
      refine ih.trans ?_
      have hj := old.there adj mv
      rcases D.common old.here hj adj with eq|eq
      · rw [eq]
      exact ⟨fun h => closed old.here hj h eq,fun h => closed hj old.here h eq.symm⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨i,hi,eq⟩ := mem_image.mp (sub hx)
  obtain ⟨d,tr⟩ := regionMem.mp hi
  have seed := (pass tr).mpr (eq.symm ▸ hx)
  apply Subset.antisymm sub
  intro y hy
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
  obtain ⟨b,t⟩ := regionMem.mp hf
  exact (pass t).mp seed

theorem Ends.list (D : Ends g (region g L e c) B l r)
    (A : Shore g L e c a P B) :
    ∃ F : V → Finset ℕ, (∀ i ∈ region g L e c, L i = F (l i)) ∧
    ∀ u ∈ (region g L e c).image l, a ∈ F u ∧ (F u).card = 3 := by
  let F := fun u => insert a (rim g e c u)
  have same : ∀ i ∈ region g L e c, L i = F (l i) :=
    fun _ hi => (A.loses.bankList A.cut A.big (D.left hi) hi (D.inc hi)).2.1
  refine ⟨F,same,?_⟩
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact ⟨mem_insert_self ..,(congrArg Finset.card (same i hi)).symm.trans (A.loses.ins.size _)⟩

#print axioms Ends.shape
#print axioms Ends.list

end Stripe

end
end LECC.Hole
