import LECC_HOLE_BANK

/-! # The larger side has full degree and a single list at each star -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {P Q : V → Prop}

variable {B : V → Prop}

theorem rimOther (ui : u ∉ g i) (uj : u ∉ g j) :
    rim g j (Function.update d i (d j)) u = rim g i d u := by
  ext t
  rw [rimMem,rimMem]
  constructor
  · rintro ⟨f,_,uf,eq⟩
    have fi : f ≠ i := fun h => ui (h ▸ uf)
    rw [Function.update_of_ne fi] at eq
    exact ⟨f,fi,uf,eq⟩
  rintro ⟨f,fi,uf,rfl⟩
  exact ⟨f,fun h => uj (h ▸ uf),uf,Function.update_of_ne fi ..⟩

theorem rimWith (eq : d j = a) (u : V) :
    insert a (rim g j (Function.update d i (d j)) u) = insert a (rim g i d u) := by
  ext t
  by_cases ta : t = a
  · simp [ta]
  simp only [mem_insert,ta,false_or,rimMem]
  constructor
  · rintro ⟨f,fj,uf,ft⟩
    have fi : f ≠ i := by
      rintro rfl
      exact ta (ft.symm.trans ((Function.update_self ..).trans eq))
    rw [Function.update_of_ne fi] at ft
    exact ⟨f,fi,uf,ft⟩
  rintro ⟨f,fi,uf,ft⟩
  have fj : f ≠ j := fun h => ta (ft.symm.trans ((congrArg d h).trans eq))
  exact ⟨f,fj,uf,(Function.update_of_ne fi ..).trans ft⟩

theorem Shortage.preserved (A : Shortage g L k e c a P)
    (cut : Bipartition g (region g L e c) B) (big : Larger g (region g L e c) B)
    (bu : B u) (tr : Travel g L e c i d) :
    insert a (rim g i d u) = insert a (rim g e c u) := by
  induction tr with
  | start => rfl
  | @step i j d prev adj mv ih =>
    apply Eq.trans _ ih
    by_cases h : d j = a
    · exact rimWith h u
    obtain ⟨x,xi,px,nx⟩ := A.lacks prev
    have bx : B x := not_not.mp fun n => big.notSwap (A.larger cut.swap prev xi nx n)
    have xj : x ∈ g j := not_not.mp fun n => h (A.req.force prev px nx adj mv n)
    by_cases ux : u = x
    · subst u
      rw [rimSlide xi xj adj.1]
    have ui : u ∉ g i := fun hi => ux (cut.unique prev.here hi xi bu bx)
    have uj : u ∉ g j := fun hj => ux (cut.unique (prev.there adj mv) hj xj bu bx)
    rw [rimOther ui uj]

theorem Shortage.bankList (A : Shortage g L k e c a P)
    (cut : Bipartition g (region g L e c) B) (big : Larger g (region g L e c) B)
    (bu : B u) (hi : i ∈ region g L e c) (ui : u ∈ g i) :
    P u ∧ L i = insert a (rim g e c u) ∧ (starAt g u).card = k := by
  obtain ⟨d,tr⟩ := regionMem.mp hi
  obtain ⟨pu,miss⟩ := A.which cut big tr ui bu
  have h := A.req.fullRim A.ins A.base tr ui pu miss
  refine ⟨pu,h.trans (A.preserved cut big bu tr),?_⟩
  obtain ⟨z,pr,bd⟩ := A.ins.rows
  refine le_antisymm (sizeStar pr bd u) ?_
  rw [← A.ins.size i,h]
  have hi' : i ∈ starAt g u := mem_filter.mpr ⟨mem_univ _,ui⟩
  exact (card_insert_le ..).trans
    ((Nat.add_le_add_right card_image_le 1).trans (card_erase_add_one hi').le)

theorem Shortage.bankUniform (A : Shortage g L k e c a P)
    (cut : Bipartition g (region g L e c) B) (big : Larger g (region g L e c) B)
    (bu : B u) (hi : i ∈ region g L e c) (hj : j ∈ region g L e c)
    (ui : u ∈ g i) (uj : u ∈ g j) : L i = L j :=
  (A.bankList cut big bu hi ui).2.1.trans (A.bankList cut big bu hj uj).2.1.symm

#print axioms Shortage.preserved
#print axioms Shortage.bankList
#print axioms Shortage.bankUniform

end
end LECC.Hole
