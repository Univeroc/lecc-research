import LECC_HOLE_STATICSTAR

/-! # Exact tests for a shortage on a bipartite reachable region -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {P Q : V → Prop}

variable {B : V → Prop}

def BankTest (g : E → Sym2 V) (L : E → Finset ℕ) (k : ℕ) (T : Finset E)
    (c : E → ℕ) (a : ℕ) : Prop :=
  ∃ B, Bipartition g T B ∧ Larger g T B ∧
    ∀ u ∈ bank g T B, UniformStar g L k T c a u

theorem Shortage.test (A : Shortage g L k e c a P)
    (cut : Bipartition g (region g L e c) B) : BankTest g L k (region g L e c) c a := by
  obtain ⟨D,sep,big,_⟩ := A.shore cut
  exact ⟨D,sep,big,fun _ hu => A.uniform sep big hu⟩

theorem BankTest.short (h : BankTest g L k (region g L e c) c a) (H : Instance g L k)
    (base : Near g L e c) :
    Shortage g L k e c a (StarNeeds g (region g L e c) (room g L e c) c a) := by
  obtain ⟨D,sep,big,uniform⟩ := h
  exact ⟨H,base,starRequest base,fun yes =>
    big.uncovered sep (fun _ hu => (uniform _ hu).force) (yes.cover base).forget⟩

theorem Instance.bankTest (H : Instance g L k) (base : Near g L e c)
    (cut : Bipartition g (region g L e c) B) :
    (∃ P, Request g L e c a P ∧ ¬ Served g L e c a P) ↔
      BankTest g L k (region g L e c) c a := by
  constructor
  · rintro ⟨P,req,no⟩
    exact (show Shortage g L k e c a P from ⟨H,base,req,no⟩).test cut
  intro h
  have A := h.short H base
  exact ⟨_,A.req,A.fails⟩

theorem Instance.staticTest (H : Instance g L k) (base : Near g L e c)
    (cut : Bipartition g (region g L e c) B) :
    ¬ ColorCover g (region g L e c) (room g L e c) a
      (StarNeeds g (region g L e c) (room g L e c) c a) ↔
      BankTest g L k (region g L e c) c a := by
  rw [← H.realiseColor base cut (starRequest base)]
  exact ⟨fun no => (H.bankTest base cut).mp ⟨_,starRequest base,no⟩,
    fun h => (h.short H base).fails⟩

theorem Shortage.sole (A : Shortage g L k e c a P) (cut : Bipartition g (region g L e c) B)
    (all : ∀ i ∈ region g L e c, t ∈ room g L e c i) : t = a := by
  obtain ⟨D,sep,big,_⟩ := A.shore cut
  have force (u) (hu : u ∈ bank g (region g L e c) D) :
      UniformStar g L k (region g L e c) c t u := by
    obtain ⟨full,W,sz,_,same,out⟩ := A.uniform sep big hu
    obtain ⟨⟨i,hi,ui⟩,_⟩ := bankMem.mp hu
    obtain ⟨ti,ok⟩ := roomMem.mp (all i hi)
    refine ⟨full,W,sz,(same i hi ui) ▸ ti,same,?_⟩
    intro j n uj
    have ne : i ≠ j := fun h => n (h ▸ hi)
    exact ⟨(out j n uj).1,fun h => n (ok j ⟨ne,u,ui,uj⟩ h)⟩
  have other := BankTest.short (show BankTest g L k (region g L e c) c t from
    ⟨D,sep,big,force⟩) A.ins A.base
  obtain ⟨u,v,ends,du,_⟩ := sep (i := e) startMem
  have ue : u ∈ g e := by simp [ends]
  have ap := A.which sep big .start ue du
  have tp := other.which sep big .start ue du
  have nt := (other.req.witness A.ins A.base .start ends tp.1 tp.2).2.1
  exact A.req.onlyGap A.ins A.base .start ue ap.1 ap.2 (roomMem.mp (all e startMem)).1 nt

theorem Shortage.moveTo (A : Shortage g L k e c a P)
    (cut : Bipartition g (region g L e c) B) (big : Larger g (region g L e c) B)
    (hu : u ∈ bank g (region g L e c) B) :
    ∃ i d, Travel g L e c i d ∧ u ∈ g i ∧ ¬ Hit g (region g L e c) i d a u ∧
      ∀ v, Incident g (region g L e c) v → v ≠ u → Hit g (region g L e c) i d a v := by
  obtain ⟨⟨i,hi,ui⟩,bu⟩ := bankMem.mp hu
  obtain ⟨d,tr⟩ := regionMem.mp hi
  have miss := (A.which cut big tr ui bu).2
  refine ⟨i,d,tr,ui,miss,?_⟩
  intro v hv vu
  by_cases vi : v ∈ g i
  · exact A.oneEnd tr ui vi vu.symm miss
  exact A.off tr hv vi

#print axioms Instance.bankTest
#print axioms Instance.staticTest
#print axioms Shortage.sole
#print axioms Shortage.moveTo

end
end LECC.Hole
