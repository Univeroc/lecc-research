import LECC_HOLE_SHOREBAND

/-! # Repaint the remainder with the special colour fixed and expose a specified outside edge -/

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

def joinColors (X : Finset E) (b d : E → ℕ) (i : E) := if i ∈ X then b i else d i

def Reopen (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ) (a : ℕ) (j : E) : Prop :=
  ∃ i d s, Travel g L e c i d ∧ Near g L i s ∧
    (∀ h, h ∉ region g L e c → s h = c h) ∧
    mono (region g L e c) i s a = mono (region g L e c) i d a ∧
    Adj g i j ∧ s j ∈ moves g L i s

theorem Start.crossSafe (A : Start g L e c a P B u v w i f j d) (ok : Valid g (band g (region g L e c) u d a) (below g L e c a) b)
    (hold : ∀ h ∈ band g (region g L e c) u d a, w ∈ g h → b h = c j)
    (hx : p ∈ band g (region g L e c) u d a) (hy : q ∉ band g (region g L e c) u d a)
    (qi : q ≠ i) (adj : Adj g p q) : b p ≠ d q := by
  obtain ⟨nz,rm⟩ := mem_erase.mp (ok.1 p hx)
  by_cases hq : q ∈ region g L e c
  · by_cases eq : d q = a
    · exact eq.symm ▸ nz
    have uq : u ∈ g q := not_not.mp fun n => hy (bandMem.mpr ⟨hq,n,eq⟩)
    have qf := A.tipOnly hq uq qi
    subst q
    obtain ⟨_,z,zp,zf⟩ := adj
    rw [A.ef,Sym2.mem_iff] at zf
    have zw := zf.resolve_left (fun h => (bandMem.mp hx).2.1 (h ▸ zp))
    rw [hold p hx (zw ▸ zp)]
    exact A.notOut.symm
  exact fun he => hq ((roomMem.mp rm).2 q adj ((A.tr.away hq).symm.trans he.symm))

theorem Start.join (A : Start g L e c a P B u v w i f j d) (ok : Valid g (band g (region g L e c) u d a) (below g L e c a) b)
    (hold : ∀ h ∈ band g (region g L e c) u d a, w ∈ g h → b h = c j) :
    Near g L i (joinColors (band g (region g L e c) u d a) b d) := by
  constructor
  · intro p hp
    unfold joinColors
    split
    next hx => exact (roomMem.mp (mem_erase.mp (ok.1 p hx)).2).1
    exact A.near.1 p hp
  intro p hp q hq adj
  unfold joinColors
  split_ifs with hx hy hy
  · exact ok.2 p hx q hy adj
  · exact A.crossSafe ok hold hx hy (mem_erase.mp hq).1 adj
  · exact (A.crossSafe ok hold hy hx (mem_erase.mp hp).1 (flip adj)).symm
  exact A.near.2 p hp q hq adj

theorem monoJoin (i : E) (ok : Valid g (band g (region g L e c) u d a) (below g L e c a) b) :
    mono (region g L e c) i (joinColors (band g (region g L e c) u d a) b d) a =
      mono (region g L e c) i d a := by
  ext h
  rw [inMono,inMono]
  unfold joinColors
  split
  next hx =>
    have one := (bandMem.mp hx).2.2
    have two := (mem_erase.mp (ok.1 h hx)).1
    simp [one,two]
  rfl

theorem Start.reopen (A : Start g L e c a P B u v w i f j d) (ok : Valid g (band g (region g L e c) u d a) (below g L e c a) b)
    (free : Avoid g (band g (region g L e c) u d a) b (c j) v)
    (hold : ∀ h ∈ band g (region g L e c) u d a, w ∈ g h → b h = c j) :
    Reopen g L e c a j := by
  let s := joinColors (band g (region g L e c) u d a) b d
  have out (h) (hh : h ∉ region g L e c) : s h = c h := by
    have nh : h ∉ band g (region g L e c) u d a := fun hz => hh (bandSub hz)
    simp [s,joinColors,nh,A.tr.away hh]
  have adj : Adj g i j := ⟨A.nji.symm,u,A.ui,A.uj⟩
  refine ⟨i,d,s,A.tr,A.join ok hold,out,monoJoin i ok,adj,?_⟩
  rw [out j A.ext]
  refine mem_filter.mpr ⟨A.extInfo.1,card_eq_one.mpr ⟨j,?_⟩⟩
  ext z
  rw [blockerMem,mem_singleton]
  constructor
  · rintro ⟨⟨iz,x,xi,xz⟩,eq⟩
    rw [A.ei,Sym2.mem_iff] at xi
    rcases xi with rfl|rfl
    · by_contra zj
      exact (A.join ok hold).2 z (by simp [iz.symm]) j (by simp [A.nji])
        ⟨zj,x,xz,A.uj⟩ (eq.trans (out j A.ext).symm)
    have hz := A.shore.inside (bankMem.mpr ⟨⟨i,A.tr.here,A.vi⟩,A.bv⟩) xz
    have uz : u ∉ g z := fun hit => A.nf (A.tipOnly hz hit iz.symm ▸ xz)
    by_cases r : z ∈ band g (region g L e c) u d a
    · exact (free z r xz (by simpa [s,joinColors,r] using eq)).elim
    have zt : d z = c j := by simpa [s,joinColors,r] using eq
    exact (r (bandMem.mpr ⟨hz,uz,fun h => A.extInfo.2 (zt.symm.trans h)⟩)).elim
  rintro rfl
  exact ⟨adj,out _ A.ext⟩

#print axioms Start.join
#print axioms Start.reopen

end Stripe

end
end LECC.Hole
