import LECC_HOLE_SWITCHCOLOR

/-! # An unserved colour is a near-perfect matching on all incident vertices -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {P Q : V → Prop}

def Incident (g : E → Sym2 V) (T : Finset E) (v : V) : Prop :=
  ∃ j ∈ T, v ∈ g j

theorem Shortage.oneEnd (A : Shortage g L k e c a P) (tr : Travel g L e c i d)
    (ui : u ∈ g i) (vi : v ∈ g i) (ne : u ≠ v)
    (miss : ¬ Hit g (region g L e c) i d a u) : Hit g (region g L e c) i d a v := by
  obtain ⟨x,xi,px,mx⟩ := A.lacks tr
  obtain ⟨y,ends⟩ := Sym2.mem_iff_exists.mp xi
  have hy := (A.req.witness A.ins A.base tr ends px mx).2.2
  rw [ends,Sym2.mem_iff] at ui vi
  have ux : u = x := ui.resolve_right (fun h => miss (h.symm ▸ hy))
  exact (vi.resolve_left fun h => ne (ux.trans h.symm)).symm ▸ hy

theorem Shortage.nextOff (A : Shortage g L k e c a P) (tr : Travel g L e c i d)
    (out : u ∉ g i) (miss : ¬ Hit g (region g L e c) i d a u)
    (adj : Adj g i j) (mv : d j ∈ moves g L i d) :
    u ∉ g j ∧ ¬ Hit g (region g L e c) j (Function.update d i (d j)) a u := by
  have after : ¬ Hit g (region g L e c) j (Function.update d i (d j)) a u := by
    rintro ⟨f,hf,_,uf,eq⟩
    have fi : f ≠ i := fun h => out (h ▸ uf)
    rw [Function.update_of_ne fi] at eq
    exact miss ⟨f,hf,fi,uf,eq⟩
  refine ⟨?_,after⟩
  intro uj
  have ne : d j ≠ a := fun eq => miss ⟨j,tr.there adj mv,adj.1.symm,uj,eq⟩
  obtain ⟨x,xi,px,mx⟩ := A.lacks tr
  have xj : x ∈ g j := not_not.mp fun n => ne (A.req.force tr px mx adj mv n)
  exact noHitSlide mx ne (A.oneEnd (tr.step adj mv) uj xj (fun h => out (h.symm ▸ xi)) after)

theorem Shortage.off (A : Shortage g L k e c a P) (tr : Travel g L e c i d)
    (hu : Incident g (region g L e c) u) (out : u ∉ g i) :
    Hit g (region g L e c) i d a u := by
  by_contra miss
  have stays ⦃j b⦄ (r : Travel g L i d j b) :
      u ∉ g j ∧ ¬ Hit g (region g L e c) j b a u := by
    induction r with
    | start => exact ⟨out,miss⟩
    | step prev adj mv ih => exact A.nextOff (tr.append prev) ih.1 ih.2 adj mv
  obtain ⟨j,hj,uj⟩ := hu
  rw [← tr.regionEq A.base] at hj
  obtain ⟨b,r⟩ := regionMem.mp hj
  exact (stays r).1 uj

theorem Shortage.allButOne (A : Shortage g L k e c a P) (tr : Travel g L e c i d) :
    ∃ u ∈ g i, P u ∧ ¬ Hit g (region g L e c) i d a u ∧
      ∀ v, Incident g (region g L e c) v → v ≠ u → Hit g (region g L e c) i d a v := by
  obtain ⟨u,ui,pu,miss⟩ := A.lacks tr
  refine ⟨u,ui,pu,miss,?_⟩
  intro v hv vu
  by_cases vi : v ∈ g i
  · exact A.oneEnd tr ui vi vu.symm miss
  exact A.off tr hv vi

#print axioms Shortage.oneEnd
#print axioms Shortage.off
#print axioms Shortage.allButOne

end
end LECC.Hole
