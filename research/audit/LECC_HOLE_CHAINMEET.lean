import LECC_HOLE_CHAINCOMPARE

/-! # Meeting at a vertex where at most one selected edge is incident -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {D Z : Finset V} {m n : E} {o o' : E → ℕ}
namespace Stripe

namespace Places

theorem distinct (R : Places g L k e c a P B Z i j d v w)
    (bx : B x) (xi : x ∈ g i) (xj : x ∈ g j) : False :=
  (R.duo.good.loses.which R.duo.good.cut R.duo.good.big R.tr xi bx).2
    ⟨j,R.hj,R.ji,xj,R.ja⟩

theorem noTriangle (R : Places g L k e c a P B Z i j d v w)
    (S : Places g L k e c a P B Z j f b w x)
    (T : Places g L k e c a P B Z i f s v y) : False := by
  obtain ⟨p,hp,pi⟩ := R.duo.side R.tr.here R.ni
  obtain ⟨q,hq,qj⟩ := R.duo.side R.hj R.nj
  obtain ⟨r,hr,rf⟩ := R.duo.side S.hj S.nj
  have bp := (bankMem.mp (mem_sdiff.mp hp).1).2
  have bq := (bankMem.mp (mem_sdiff.mp hq).1).2
  have pq : p ≠ q := fun e => R.distinct bp pi (e.symm ▸ qj)
  have qr : q ≠ r := fun e => S.distinct bq qj (e.symm ▸ rf)
  have pr : p ≠ r := fun e => T.distinct bp pi (e.symm ▸ rf)
  have sub : ({p,q,r} : Finset V) ⊆ bank g (region g L e c) B \ Z :=
    insert_subset hp (insert_subset hq (singleton_subset_iff.mpr hr))
  have bd := (card_le_card sub).trans R.duo.few
  rw [card_insert_of_notMem (by simp [pq,pr]),card_pair qr] at bd
  omega

theorem adjacent (R : Places g L k e c a P B Z i j d v w)
    (sparse : (arms g (chosen g (region g L e c) Z) v).card ≤ 1) :
    ∃ p q s, Places g L k e c a P B Z p q s v v := by
  by_cases vw : v = w
  · subst w
    exact ⟨_,_,_,R⟩
  obtain ⟨b,F,_⟩ := R.swap
  obtain ⟨f,x,xw,_,_,_,_,C⟩ := F.turn
  obtain ⟨s,S,_⟩ := C.swap
  have vx : v = x := by
    by_contra n
    exact xw (R.compare vw S n sparse).1.symm
  subst x
  exact ⟨_,_,_,S⟩

end Places

#print axioms Places.noTriangle
#print axioms Places.adjacent

end Stripe

end
end LECC.Hole
