import LECC_HOLE_SHORECOIN

/-! # Two interchangeable starting positions at a tip and their common remainder -/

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

theorem Start.ui (A : Start g L e c a P B u v w i f j d) : u ∈ g i := by simp [A.ei]
theorem Start.vi (A : Start g L e c a P B u v w i f j d) : v ∈ g i := by simp [A.ei]
theorem Start.uf (A : Start g L e c a P B u v w i f j d) : u ∈ g f := by simp [A.ef]
theorem Start.wf (A : Start g L e c a P B u v w i f j d) : w ∈ g f := by simp [A.ef]
theorem Start.bu (A : Start g L e c a P B u v w i f j d) : B u := (bankMem.mp (tipMem.mp A.tip).1).2
theorem Start.vw (A : Start g L e c a P B u v w i f j d) : v ≠ w := fun h => A.nf (h.symm ▸ A.wf)
theorem Start.near (A : Start g L e c a P B u v w i f j d) : Near g L i d := A.tr.near A.shore.loses.base
theorem Start.link (A : Start g L e c a P B u v w i f j d) : Adj g i f := ⟨A.other,u,A.ui,A.uf⟩
theorem Start.hf (A : Start g L e c a P B u v w i f j d) : f ∈ region g L e c := A.tr.there A.link A.mv
theorem Start.nji (A : Start g L e c a P B u v w i f j d) : j ≠ i := fun h => A.ext (h.symm ▸ A.tr.here)
theorem Start.notA (A : Start g L e c a P B u v w i f j d) : d f ≠ a := by
  have miss := (A.shore.loses.which A.shore.cut A.shore.big A.tr A.ui A.bu).2
  exact fun eq => miss ⟨f,A.hf,A.other.symm,A.uf,eq⟩

theorem Start.swap (A : Start g L e c a P B u v w i f j d) :
    Start g L e c a P B u w v f i j (Function.update d i (d f)) := by
  refine ⟨A.shore,A.tip,A.ext,A.uj,A.tr.step A.link A.mv,A.ef,A.ei,A.other.symm,?_,
    A.bw,A.bv,?_⟩
  · intro wi
    exact A.vw (A.shore.cut.swap.unique A.tr.here A.vi wi A.bv A.bw)
  rw [Function.update_self]
  exact slideBack A.near A.link

def band (g : E → Sym2 V) (T : Finset E) (u : V) (d : E → ℕ) (a : ℕ) :=
  T.filter fun h => u ∉ g h ∧ d h ≠ a

omit [Fintype E] in
theorem bandMem : h ∈ band g T u d a ↔ h ∈ T ∧ u ∉ g h ∧ d h ≠ a := mem_filter

omit [Fintype E] in
theorem bandSub : band g T u d a ⊆ T := filter_subset ..

omit [Fintype E] in
theorem bandMoved (ui : u ∈ g i) :
    band g T u (Function.update d i t) a = band g T u d a := by
  ext h
  by_cases hi : h = i
  · simp [bandMem,hi,ui]
  simp [bandMem,Function.update_of_ne hi]

theorem Start.hit (A : Start g L e c a P B u v w i f j d)
    (hx : Incident g (region g L e c) x) (xu : x ≠ u) :
    Hit g (region g L e c) i d a x := by
  by_cases xi : x ∈ g i
  · exact A.shore.loses.oneEnd A.tr A.ui xi xu.symm
      (A.shore.loses.which A.shore.cut A.shore.big A.tr A.ui A.bu).2
  exact A.shore.loses.off A.tr hx xi

theorem Start.two (A : Start g L e c a P B u v w i f j d) (x : V) :
    (arms g (band g (region g L e c) u d a) x).card ≤ 2 := by
  by_cases hx : Incident g (region g L e c) x
  · by_cases xu : x = u
    · subst x
      exact decArm (A.shore.small u) A.tr.here A.ui bandSub
        (fun h => (bandMem.mp h).2.1 A.ui)
    obtain ⟨h,ht,_,xh,eq⟩ := A.hit hx xu
    exact decArm (A.shore.small x) ht xh bandSub (fun p => (bandMem.mp p).2.2 eq)
  have emp : arms g (band g (region g L e c) u d a) x = ∅ := by
    ext h
    exact iff_of_false (fun p => hx ⟨h,bandSub (arm.mp p).1,(arm.mp p).2⟩) (notMem_empty _)
  simp [emp]

theorem Start.one (A : Start g L e c a P B u v w i f j d) :
    (arms g (band g (region g L e c) u d a) v).card ≤ 1 := by
  have vu : v ≠ u := fun h => A.bv (h.symm ▸ A.bu)
  obtain ⟨h,ht,hi,vh,eq⟩ := A.hit ⟨i,A.tr.here,A.vi⟩ vu
  have s := decArm (k := 2) (A.shore.small v) A.tr.here A.vi
    (erase_subset i (region g L e c)) (notMem_erase _ _)
  have sub : band g (region g L e c) u d a ⊆ (region g L e c).erase i := by
    intro z hz
    exact mem_erase.mpr ⟨fun e => (bandMem.mp hz).2.1 (e.symm ▸ A.ui),bandSub hz⟩
  exact decArm (k := 1) s (mem_erase.mpr ⟨hi,ht⟩) vh sub
    (fun p => (bandMem.mp p).2.2 eq)

#print axioms Start.swap
#print axioms Start.two
#print axioms Start.one

end Stripe

end
end LECC.Hole
