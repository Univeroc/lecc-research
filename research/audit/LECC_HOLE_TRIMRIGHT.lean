import LECC_HOLE_TRIMBASIN

/-! # The number of incidences counted from the right -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {R R' : V → Prop} {d : ℕ}
variable {B : Finset V} {A : Finset U}


def marked (r : E → V) (T : Finset E) (P : E → Finset ℕ) (C : Finset ℕ) (B : Finset V) :=
  T.filter fun e => r e ∈ B ∧ P e = C

theorem markedMem : e ∈ marked r T P C B ↔ e ∈ T ∧ r e ∈ B ∧ P e = C := mem_filter

theorem Diagram.single (w : Case l r T P X Y p q s) (bx : X ∈ B) :
    (pile r (marked r T P {p,s} B) X).card = 1 := by
  have h : pile r (marked r T P {p,s} B) X = {w.k} := by
    ext e
    rw [atPile,markedMem,mem_singleton]
    constructor
    · rintro ⟨⟨te,_,pe⟩,ex⟩
      rcases w.abc.mem.mp (atPile.mpr ⟨te,ex⟩) with eq|eq|eq
      · rw [eq,w.left] at pe
        exact (w.sep.pq_ps pe).elim
      · exact eq
      rw [eq,w.first'] at pe
      exact (w.sep.ps_qs pe.symm).elim
    rintro rfl
    obtain ⟨te,ex⟩ := atPile.mp w.abc.second
    exact ⟨⟨te,ex.symm ▸ bx,w.first⟩,ex⟩
  rw [h,card_singleton]

theorem Basin.mid (w : Basin l r G T P X Y C B) (a : Trim l r G T X Y)
    (v) (hv : v ∈ B \ {X,Y}) : (pile r (marked r T P C B) v).card = 2 := by
  obtain ⟨bv,nv⟩ := mem_sdiff.mp hv
  simp only [mem_insert,mem_singleton] at nv
  have same : pile r (marked r T P C B) v = pile r T v := by
    apply Subset.antisymm (pileSub r _ (filter_subset ..))
    intro e he
    obtain ⟨te,ev⟩ := atPile.mp he
    exact atPile.mpr ⟨markedMem.mpr ⟨te,ev.symm ▸ bv,w.pure v bv (not_or.mp nv).1
      (not_or.mp nv).2 (a.sub te) ev⟩,ev⟩
  rw [same,a.right _ (w.sub bv),ite_eq_right nv]

theorem Basin.number (w : Basin l r G T P X Y {p,s} B) (a : Trim l r G T X Y)
    (o : Case l r T P X Y p q s) :
    (marked r T P {p,s} B).card = (B \ {X,Y}).card * 2 + 2 := by
  let D := marked r T P {p,s} B
  have maps : Set.MapsTo r ↑D ↑B := fun _ h => (markedMem.mp h).2.1
  have c : D.card = ∑ v ∈ B, (pile r D v).card := card_eq_sum_card_fiberwise maps
  have sub := twoSub w.first w.last
  have sum : ∑ v ∈ B \ {X,Y}, (pile r D v).card = (B \ {X,Y}).card * 2 :=
    sum_const_nat (w.mid a)
  have ends : ∑ v ∈ ({X,Y} : Finset V), (pile r D v).card = 2 := by
    rw [sum_insert (by simp [a.ne]),sum_singleton,o.single w.first,
      (o.reverse a.mesh).single w.last]
  change D.card = _
  rw [c,← sum_sdiff sub,ends,sum]

#print axioms Basin.number

end
end LECC.Splice

