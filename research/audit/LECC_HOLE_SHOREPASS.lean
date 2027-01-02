import LECC_HOLE_SHOREROWS

/-! # A matching edge between two exposed tips forces the same outside colour -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop}
namespace Stripe

theorem Start.pass (A : Start g L e c a P B u v w i f j d)
    (hh : h ∈ region g L e c) (vh : v ∈ g h) (hi : h ≠ i) (col : d h = a)
    (bx : B x) (xh : x ∈ g h) (out : q ∉ region g L e c) (xq : x ∈ g q) :
    c q = c j := by
  have adj : Adj g i h := ⟨hi.symm,v,A.vi,vh⟩
  have after := A.tr.step adj (col.symm ▸ A.shore.loses.free A.tr)
  have ends : g h = s(x,v) := by
    obtain ⟨r,y,eq,br,byy⟩ := A.shore.cut hh
    have xr := A.shore.cut.unique hh xh (by simp [eq]) bx br
    have vy := A.shore.cut.swap.unique hh vh (by simp [eq]) A.bv byy
    rwa [xr,vy]
  obtain ⟨ne,z,_,zh,vz,ez⟩ := A.shore.loses.repeatOutside A.shore.cut A.shore.big
    bx out xq after ends
  have zi : z ≠ i := by
    rintro rfl
    rw [Function.update_self,col] at ez
    exact ne ez.symm
  rw [Function.update_of_ne zi] at ez
  have hz := A.shore.inside (bankMem.mpr ⟨⟨i,A.tr.here,A.vi⟩,A.bv⟩) vz
  have nu : u ∉ g z := fun uz => A.nf (A.tipOnly hz uz zi ▸ vz)
  obtain ⟨p,hp,vp,ep⟩ := A.block
  have zp := thin A.one (bandMem.mpr ⟨hz,nu,fun h => ne (ez.symm.trans h)⟩) vz hp vp
  exact ez.symm.trans (zp.symm ▸ ep)

theorem Start.atEither (A : Start g L e c a P B u v w i f j d)
    (hh : h ∈ region g L e c) (loc : v ∈ g h ∨ w ∈ g h) (hi : h ≠ i) (col : d h = a)
    (bx : B x) (xh : x ∈ g h) (out : q ∉ region g L e c) (xq : x ∈ g q) :
    c q = c j := by
  rcases loc with vh|wh
  · exact A.pass hh vh hi col bx xh out xq
  exact A.swap.pass hh wh (fun eq => A.notA (eq ▸ col))
    ((Function.update_of_ne hi ..).trans col) bx xh out xq

#print axioms Start.pass
#print axioms Start.atEither

end Stripe

end
end LECC.Hole
