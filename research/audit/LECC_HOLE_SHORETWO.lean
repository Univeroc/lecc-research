import LECC_HOLE_SHOREFORCE

/-! # At least two of the three outside positions are available after repainting -/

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

theorem Shore.separate (A : Shore g L e c a P B)
    (hu : u ∈ tips g (region g L e c) B) (hv : v ∈ tips g (region g L e c) B)
    (uv : u ≠ v) (oj : j ∉ region g L e c) (uj : u ∈ g j)
    (of₁ : f ∉ region g L e c) (vf : v ∈ g f) :
    Reopen g L e c a j ∨ Reopen g L e c a f := by
  by_cases yes : Reopen g L e c a j
  · exact .inl yes
  right
  by_contra no
  have extra : ∃ x ∈ tips g (region g L e c) B, x ≠ u ∧ x ≠ v := by
    by_contra none
    have sub : tips g (region g L e c) B ⊆ {u,v} := by
      intro x hx
      by_cases xu : x = u
      · simp [xu]
      have xv : x = v := not_not.mp fun h => none ⟨x,hx,xu,h⟩
      simp [xv]
    have le := card_le_card sub
    rw [A.three,card_pair uv] at le
    omega
  obtain ⟨x,hx,xu,xv⟩ := extra
  have eq := A.coinUnique hx (A.sameOthers hu oj uj yes hx xu) (A.sameOthers hv of₁ vf no hx xv)
  exact (A.sameOthers hu oj uj yes hv uv.symm).other A.loses.base of₁ vf eq

def usable (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ)
    (a : ℕ) (B : V → Prop) :=
  (tips g (region g L e c) B).filter fun u =>
    ∀ j, j ∉ region g L e c → u ∈ g j → Reopen g L e c a j

theorem Shore.two (A : Shore g L e c a P B) :
    2 ≤ (usable g L e c a B).card := by
  have one : ((tips g (region g L e c) B) \ usable g L e c a B).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨ut,nu⟩ := mem_sdiff.mp hu
    obtain ⟨vt,nv⟩ := mem_sdiff.mp hv
    by_contra uv
    apply nu
    refine mem_filter.mpr ⟨ut,?_⟩
    intro j oj uj
    by_contra nj
    apply nv
    refine mem_filter.mpr ⟨vt,?_⟩
    intro f of₁ vf
    exact (A.separate ut vt uv oj uj of₁ vf).resolve_left nj
  have sub : usable g L e c a B ⊆ tips g (region g L e c) B := filter_subset ..
  have eq := card_sdiff_add_card_eq_card sub
  rw [A.three] at eq
  omega

/-- There is a legal repainting of the interior followed by one genuine slide.
The interior repainting need not be a walk of slides. -/
def Outward (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ)
    (a : ℕ) (j : E) : Prop :=
  j ∉ region g L e c ∧ ∃ i d s b, Travel g L e c i d ∧ Near g L i s ∧ Near g L j b ∧
    (∀ h, h ∉ region g L e c → s h = c h ∧ b h = c h) ∧
    mono (region g L e c) i d a = mono (region g L e c) i s a ∧
    mono (region g L e c) i s a = mono (region g L e c) j b a ∧
    Adj g i j ∧ s j ∈ moves g L i s ∧ b = Function.update s i (s j)

theorem Reopen.outward (h : Reopen g L e c a j) (out : j ∉ region g L e c)
    (ne : c j ≠ a) : Outward g L e c a j := by
  obtain ⟨i,d,s,tr,good,fix,monoEq,adj,mv⟩ := h
  refine ⟨out,i,d,s,_,tr,good,slide good adj mv,?_,monoEq.symm,?_,adj,mv,rfl⟩
  · intro f hf
    exact ⟨fix f hf,(Function.update_of_ne (show f ≠ i from fun h => hf (h.symm ▸ tr.here)) ..).trans
      (fix f hf)⟩
  ext f
  rw [inMono,inMono]
  by_cases fi : f = i
  · simp [fi,fix j out,ne]
  by_cases fj : f = j
  · simp [fj,out]
  simp [fi,fj]

theorem Shore.available (A : Shore g L e c a P B) (hu : u ∈ usable g L e c a B) :
    ∃ j, u ∈ g j ∧ Outward g L e c a j := by
  obtain ⟨ut,all⟩ := mem_filter.mp hu
  obtain ⟨j,oj,uj⟩ := A.outside ut
  obtain ⟨_,_,_,_,_,start⟩ := A.start ut oj uj
  exact ⟨j,uj,(all j oj uj).outward oj start.extInfo.2⟩

#print axioms Shore.separate
#print axioms Shore.two
#print axioms Reopen.outward
#print axioms Shore.available

end Stripe

end
end LECC.Hole
