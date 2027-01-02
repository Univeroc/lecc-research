import LECC_HOLE_SHORESTART
import LECC_HOLE_STRIPGUARD

/-! # Removing the matching and the two incident edges at the starting tip -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {B : V → Prop} {D Z : Finset V}

namespace Stripe

variable {P : V → Prop}

def below (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ) (a : ℕ) (i : E) :=
  (room g L e c i).erase a

theorem Shore.transfer (A : Shore g L e c a P B) (hi : i ∈ region g L e c)
    (hf : f ∈ region g L e c) (bu : B u) (ui : u ∈ g i) (uf : u ∈ g f) :
    room g L e c i ⊆ room g L e c f := by
  intro t ht
  obtain ⟨tm,safe⟩ := roomMem.mp ht
  have eq := A.loses.bankUniform A.cut A.big bu hi hf ui uf
  refine roomMem.mpr ⟨eq ▸ tm,?_⟩
  rintro j ⟨_,x,xf,xj⟩ jc
  by_cases bx : B x
  · have xu := A.cut.unique hf xf uf bx bu
    by_cases ji : j = i
    · exact ji.symm ▸ hi
    exact safe _ ⟨Ne.symm ji,u,ui,xu ▸ xj⟩ jc
  exact A.inside (bankMem.mpr ⟨⟨f,hf,xf⟩,bx⟩) xj

theorem Start.bandGood (A : Start g L e c a P B u v w i f j d) :
    PathData g (below g L e c a) B (band g (region g L e c) u d a) d := by
  refine ⟨A.shore.cut.restrict bandSub,A.two,?_,?_,?_⟩
  · intro z h x hz hh bx xz xh
    have eq := Subset.antisymm
      (A.shore.transfer (bandSub hz) (bandSub hh) bx xz xh)
      (A.shore.transfer (bandSub hh) (bandSub hz) bx xh xz)
    unfold below
    rw [eq]
  · intro z hz
    have zi : z ≠ i := fun h => (bandMem.mp hz).2.1 (h.symm ▸ A.ui)
    exact mem_erase.mpr ⟨(bandMem.mp hz).2.2,A.tr.legal A.shore.loses.base zi⟩
  intro z hz h hh
  have zi : z ≠ i := fun he => (bandMem.mp hz).2.1 (he.symm ▸ A.ui)
  have hi : h ≠ i := fun he => (bandMem.mp hh).2.1 (he.symm ▸ A.ui)
  exact A.tr.ne A.shore.loses.base zi hi

theorem Start.extInfo (A : Start g L e c a P B u v w i f j d) : c j ∈ L i ∧ c j ≠ a := by
  obtain ⟨_,W,_,_,same,out⟩ :=
    A.shore.loses.uniform A.shore.cut A.shore.big (tipMem.mp A.tip).1
  rw [same i A.tr.here A.ui]
  exact out j A.ext A.uj

theorem Start.notOut (A : Start g L e c a P B u v w i f j d) : d f ≠ c j :=
  fun eq => A.tr.ne A.shore.loses.base A.other.symm A.nji
    ⟨fun h => A.ext (h ▸ A.hf),u,A.uf,A.uj⟩ (eq.trans (A.tr.away A.ext).symm)

theorem Start.tipOnly (A : Start g L e c a P B u v w i f j d)
    (hz : z ∈ region g L e c) (uz : u ∈ g z) (zi : z ≠ i) : z = f :=
  (armChoice (tipMem.mp A.tip).2.le A.tr.here A.ui A.hf A.uf A.other hz uz).resolve_left zi

theorem Start.block (A : Start g L e c a P B u v w i f j d) :
    ∃ z ∈ band g (region g L e c) u d a, v ∈ g z ∧ d z = c j := by
  obtain ⟨ne,z,_,zi,vz,eq⟩ :=
    A.shore.loses.repeatOutside A.shore.cut A.shore.big A.bu A.ext A.uj A.tr A.ei
  have hz := A.shore.inside (bankMem.mpr ⟨⟨i,A.tr.here,A.vi⟩,A.bv⟩) vz
  have nz : u ∉ g z := fun uz => A.nf ((A.tipOnly hz uz zi) ▸ vz)
  exact ⟨z,bandMem.mpr ⟨hz,nz,fun h => ne (eq.symm.trans h)⟩,vz,eq⟩

theorem Start.otherBlock (A : Start g L e c a P B u v w i f j d) :
    ∃ z ∈ band g (region g L e c) u d a, w ∈ g z ∧ d z = c j := by
  obtain ⟨z,hz,wz,eq⟩ := A.swap.block
  rw [bandMoved A.ui] at hz
  have zi : z ≠ i := fun h => (bandMem.mp hz).2.1 (h.symm ▸ A.ui)
  rw [Function.update_of_ne zi] at eq
  exact ⟨z,hz,wz,eq⟩

theorem Start.otherOne (A : Start g L e c a P B u v w i f j d) :
    (arms g (band g (region g L e c) u d a) w).card ≤ 1 := by
  have h := A.swap.one
  rwa [bandMoved A.ui] at h

#print axioms Start.bandGood
#print axioms Start.block
#print axioms Start.otherBlock

end Stripe

end
end LECC.Hole
