import LECC_HOLE_CHAINCOUNT

/-! # Two simultaneous endpoints supplied from outside the chosen group -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {D Z : Finset V} {m : E} {o : E → ℕ}
namespace Stripe

namespace Strip

theorem terminals (F : Strip g L k e c a P B Z m o u) :
    (openRight g (spanOf g L e c Z m o) B m o a).card = 2 ∧
    (bank g (spanOf g L e c Z m o) (fun x => ¬ B x)).card =
       (bank g (spanOf g L e c Z m o) B).card + 1 := by
  let H := spanOf g L e c Z m o
  let U := bank g H B
  let R := bank g H (fun x => ¬ B x)
  let O := openRight g H B m o a
  have bu := (bankMem.mp (tipMem.mp (F.sel F.uz)).1).2
  have c₁ : R.card + 1 = U.card + O.card :=
    F.banked.census F.base F.um bu F.first sub (fun _ h => (F.left h).2)
  have two (x) (hx : x ∈ U) : (arms g H x).card = 2 :=
    (congrArg Finset.card (F.left hx).2).trans (tipMem.mp (F.sel (F.left hx).1)).2
  have c₂ := edgeCount F.cut
  rw [sum_congr (s₂ := U) rfl two,sum_const,smul_eq_mul] at c₂
  have eq (v) (hv : v ∈ R) :
      (arms g H v).card + (if ¬ Hit g H m o a v then 1 else 0) = 2 := by
    have st : (arms g H v).card = if Hit g H m o a v then 2 else 1 := F.status hv
    rw [st]
    by_cases h : Hit g H m o a v <;> simp [h]
  have c₃ := sum_congr (s₂ := R) rfl eq
  rw [sum_add_distrib,edgeCount F.cut.swap,← sum_filter,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul,mul_one] at c₃
  change U.card * 2 = H.card at c₂
  change H.card + O.card = R.card * 2 at c₃
  change O.card = 2 ∧ R.card = U.card + 1
  omega

theorem frozenEnds (F : Strip g L k e c a P B Z m o u) :
    openRight g (spanOf g L e c Z m o) B m o a ⊆
    openRight g (chosen g (region g L e c) Z) B m o a := by
  intro v hv
  obtain ⟨vb,no⟩ := openMem.mp hv
  obtain ⟨⟨i,hi,vi⟩,bv⟩ := bankMem.mp vb
  have ic := (mem_filter.mp hi).1
  obtain ⟨d,p⟩ := chainMem.mp hi
  have tr := F.base.append p.travel
  refine openMem.mpr ⟨bankMem.mpr ⟨⟨i,ic,vi⟩,bv⟩,?_⟩
  rintro ⟨j,hj,jm,vj,ja⟩
  have out : j ∉ spanOf g L e c Z m o := fun h => no ⟨j,h,jm,vj,ja⟩
  have ij : i ≠ j := fun h => out (h ▸ hi)
  have mv : d j ∈ moves g L i d := by rw [p.frozen out,ja]; exact F.banked.loses.free tr
  exact out (chainMem.mpr ⟨_,p.step hj ⟨ij,v,vi,vj⟩ mv⟩)

end Strip

#print axioms Strip.terminals
#print axioms Strip.frozenEnds

end Stripe

end
end LECC.Hole
