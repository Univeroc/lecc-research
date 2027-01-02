import LECC_HOLE_CHAINSTATUS

/-! # Counting unmatched right vertices in a union of complete left stars -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {D Z : Finset V} {m : E} {o : E → ℕ}
namespace Stripe

def openRight (g : E → Sym2 V) (T : Finset E) (B : V → Prop) (m : E) (o : E → ℕ) (a : ℕ) :=
  (bank g T (fun x => ¬ B x)).filter fun v => ¬ Hit g T m o a v

omit [Fintype E] in
theorem openMem : v ∈ openRight g T B m o a ↔
    v ∈ bank g T (fun x => ¬ B x) ∧ ¬ Hit g T m o a v := mem_filter

theorem Bank.census (H : Bank g L k e c a P B) (base : Travel g L e c m o)
    (um : u ∈ g m) (bu : B u) (mt : m ∈ T) (sub : T ⊆ region g L e c)
    (all : ∀ x ∈ bank g T B, arms g T x = arms g (region g L e c) x) :
    (bank g T (fun x => ¬ B x)).card + 1 =
      (bank g T B).card + (openRight g T B m o a).card := by
  let M := mono T m o a
  have inc : M ⊆ T := fun _ h => (inMono.mp h).1
  have sep := (H.cut.restrict sub).restrict inc
  have matching : Matching g M := Near.matching (base.near H.loses.base)
  have leftEq : bank g T B = insert u (bank g M B) := by
    ext x
    rw [mem_insert]
    constructor
    · intro h
      obtain ⟨⟨j,hj,xj⟩,bx⟩ := bankMem.mp h
      by_cases xu : x = u
      · exact .inl xu
      have xm : x ∉ g m := fun y => xu (H.cut.unique base.here y um bx bu)
      obtain ⟨p,hp,pm,xp,pa⟩ := H.loses.off base ⟨j,sub hj,xj⟩ xm
      have pt := (arm.mp ((all _ h).symm ▸ arm.mpr ⟨hp,xp⟩ : p ∈ arms g T x)).1
      exact .inr (bankMem.mpr ⟨⟨p,inMono.mpr ⟨pt,pm,pa⟩,xp⟩,bx⟩)
    rintro (rfl|h)
    · exact bankMem.mpr ⟨⟨m,mt,um⟩,bu⟩
    obtain ⟨⟨j,hj,xj⟩,bx⟩ := bankMem.mp h
    exact bankMem.mpr ⟨⟨j,inc hj,xj⟩,bx⟩
  have nu : u ∉ bank g M B := by
    intro h
    obtain ⟨⟨j,hj,uj⟩,_⟩ := bankMem.mp h
    obtain ⟨jt,jm,ja⟩ := inMono.mp hj
    exact (H.loses.which H.cut H.big base um bu).2 ⟨j,sub jt,jm,uj,ja⟩
  have rightEq : (bank g T (fun x => ¬ B x)).filter (Hit g T m o a) =
      bank g M (fun x => ¬ B x) := by
    ext x
    rw [mem_filter,bankMem,bankMem]
    constructor
    · rintro ⟨⟨_,bx⟩,h⟩
      exact ⟨atVertex.mp (hitMono.mpr h),bx⟩
    rintro ⟨⟨j,hj,xj⟩,bx⟩
    exact ⟨⟨⟨j,inc hj,xj⟩,bx⟩,hitMono.mp (atVertex.mpr ⟨j,hj,xj⟩)⟩
  have ct := card_filter_add_card_filter_not (s := bank g T (fun x => ¬ B x)) (Hit g T m o a)
  rw [rightEq,sep.swap.count matching] at ct
  rw [leftEq,card_insert_of_notMem nu,sep.count matching]
  unfold openRight
  omega

#print axioms Bank.census

end Stripe

end
end LECC.Hole
