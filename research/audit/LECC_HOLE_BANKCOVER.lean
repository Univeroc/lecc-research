import LECC_HOLE_BANKLIST

/-! # When separate one-colour matching coverage is enough to realise requests on the orbit -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {P Q : V → Prop}

variable {B : V → Prop}

def CanCover (g : E → Sym2 V) (T : Finset E) (P : V → Prop) : Prop :=
  ∃ M ⊆ T, Matching g M ∧ ∀ u, P u → Incident g M u

def ColorCover (g : E → Sym2 V) (T : Finset E) (N : E → Finset ℕ) (a : ℕ)
    (P : V → Prop) : Prop :=
  ∃ M ⊆ T, Matching g M ∧ (∀ j ∈ M, a ∈ N j) ∧ ∀ u, P u → Incident g M u

omit [Fintype E] in
theorem ColorCover.forget (m : ColorCover g T N a P) : CanCover g T P := by
  obtain ⟨M,sub,mat,_,cov⟩ := m
  exact ⟨M,sub,mat,cov⟩

theorem Served.cover (h : Served g L e c a P) (base : Near g L e c) :
    ColorCover g (region g L e c) (room g L e c) a P := by
  obtain ⟨i,d,tr,all⟩ := h
  refine ⟨mono (region g L e c) i d a,fun _ hj => (inMono.mp hj).1,
    Near.matching (tr.near base),?_,fun u pu => atVertex.mp (hitMono.mpr (all u pu))⟩
  intro j hj
  obtain ⟨_,ji,rfl⟩ := inMono.mp hj
  exact tr.legal base ji

omit [Fintype E] in
theorem bankMem : u ∈ bank g T B ↔ Incident g T u ∧ B u := by
  rw [bank,mem_filter,atVertex]

omit [Fintype E] in
theorem bankSubset (sub : X ⊆ T) : bank g X B ⊆ bank g T B := by
  intro u hu
  obtain ⟨⟨i,hi,ui⟩,bu⟩ := bankMem.mp hu
  exact bankMem.mpr ⟨⟨i,sub hi,ui⟩,bu⟩

omit [Fintype E] in
theorem Larger.uncovered (big : Larger g T B) (cut : Bipartition g T B)
    (all : ∀ u ∈ bank g T B, P u) : ¬ CanCover g T P := by
  rintro ⟨M,sub,mat,cov⟩
  have rev : bank g T B ⊆ bank g M B := by
    intro u hu
    exact bankMem.mpr ⟨cov _ (all u hu),(bankMem.mp hu).2⟩
  have small := card_le_card rev
  have small' := card_le_card (bankSubset (g := g) (B := fun u => ¬ B u) sub)
  rw [(cut.restrict sub).count mat] at small
  rw [(cut.swap.restrict sub).count mat] at small'
  unfold Larger at big
  omega

theorem Shortage.shore (A : Shortage g L k e c a P)
    (cut : Bipartition g (region g L e c) B) :
    ∃ D, Bipartition g (region g L e c) D ∧ Larger g (region g L e c) D ∧
      ∀ u ∈ bank g (region g L e c) D, P u := by
  obtain ⟨x,xe,_,nx⟩ := A.lacks .start
  have key {D : V → Prop} (sep : Bipartition g (region g L e c) D) (dx : D x) :
      Larger g (region g L e c) D ∧ ∀ u ∈ bank g (region g L e c) D, P u := by
    have big := A.larger sep .start xe nx dx
    refine ⟨big,?_⟩
    intro u hu
    obtain ⟨⟨i,hi,ui⟩,du⟩ := bankMem.mp hu
    exact (A.bankList sep big du hi ui).1
  by_cases bx : B x
  · exact ⟨B,cut,key cut bx⟩
  exact ⟨_,cut.swap,key cut.swap bx⟩

theorem Instance.realise (H : Instance g L k) (base : Near g L e c)
    (cut : Bipartition g (region g L e c) B) (R : Request g L e c a P) :
    Served g L e c a P ↔ CanCover g (region g L e c) P := by
  refine ⟨fun s => (s.cover base).forget,?_⟩
  intro feasible
  by_contra no
  have A : Shortage g L k e c a P := ⟨H,base,R,no⟩
  obtain ⟨_,sep,big,all⟩ := A.shore cut
  exact big.uncovered sep all feasible

theorem Instance.realiseColor (H : Instance g L k) (base : Near g L e c)
    (cut : Bipartition g (region g L e c) B) (R : Request g L e c a P) :
    Served g L e c a P ↔ ColorCover g (region g L e c) (room g L e c) a P :=
  ⟨fun s => s.cover base,fun m => (H.realise base cut R).mpr m.forget⟩

#print axioms Larger.uncovered
#print axioms Shortage.shore
#print axioms Instance.realise
#print axioms Instance.realiseColor

end
end LECC.Hole
