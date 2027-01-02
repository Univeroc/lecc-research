import LECC_HOLE_FIRST

/-! # A colour requested at vertices away from the hole -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {P Q : V → Prop}

/-- The hit edge has to be internal and already coloured. -/
def Hit (g : E → Sym2 V) (T : Finset E) (i : E) (d : E → ℕ) (a : ℕ) (u : V) : Prop :=
  ∃ j ∈ T, j ≠ i ∧ u ∈ g j ∧ d j = a

def Request (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ)
    (a : ℕ) (P : V → Prop) : Prop :=
  ∀ ⦃i d⦄, Travel g L e c i d → ∀ ⦃u⦄, P u → u ∉ g i →
    Hit g (region g L e c) i d a u

def Served (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ)
    (a : ℕ) (P : V → Prop) : Prop :=
  ∃ i d, Travel g L e c i d ∧ ∀ u, P u → Hit g (region g L e c) i d a u

/-- No one reachable near-colouring meets all the requests of one colour. -/
structure Shortage (g : E → Sym2 V) (L : E → Finset ℕ) (k : ℕ) (e : E) (c : E → ℕ)
    (a : ℕ) (P : V → Prop) : Prop where
  ins : Instance g L k
  base : Near g L e c
  req : Request g L e c a P
  fails : ¬ Served g L e c a P

theorem Shortage.lacks (A : Shortage g L k e c a P) (tr : Travel g L e c i d) :
    ∃ u ∈ g i, P u ∧ ¬ Hit g (region g L e c) i d a u := by
  by_contra no
  apply A.fails
  refine ⟨i,d,tr,?_⟩
  intro u pu
  by_cases ui : u ∈ g i
  · exact not_not.mp (fun n => no ⟨u,ui,pu,n⟩)
  exact A.req tr pu ui

theorem Request.force (R : Request g L e c a P) (tr : Travel g L e c i d)
    (pu : P u) (miss : ¬ Hit g (region g L e c) i d a u)
    (adj : Adj g i j) (mv : d j ∈ moves g L i d) (uj : u ∉ g j) : d j = a := by
  obtain ⟨f,hf,_,uf,eq⟩ := R (tr.step adj mv) pu uj
  by_cases fi : f = i
  · simpa [fi] using eq
  rw [Function.update_of_ne fi] at eq
  exact (miss ⟨f,hf,fi,uf,eq⟩).elim

theorem Request.onlyGap (R : Request g L e c a P) (H : Instance g L k)
    (base : Near g L e c) (tr : Travel g L e c i d)
    (ui : u ∈ g i) (pu : P u) (miss : ¬ Hit g (region g L e c) i d a u)
    (ht : t ∈ L i) (nt : t ∉ rim g i d u) : t = a := by
  obtain ⟨v,ends⟩ := Sym2.mem_iff_exists.mp ui
  obtain ⟨mv,hit⟩ := missing H.bad (tr.near base) ends ht nt
  obtain ⟨j,ji,vj,rfl⟩ := rimMem.mp hit
  exact R.force tr pu miss ⟨ji.symm,v,by simp [ends],vj⟩ mv
    (fun uj => nt (rimMem.mpr ⟨j,ji,uj,rfl⟩))

theorem Request.witness (R : Request g L e c a P) (H : Instance g L k)
    (base : Near g L e c) (tr : Travel g L e c i d)
    (ends : g i = s(u,v)) (pu : P u) (miss : ¬ Hit g (region g L e c) i d a u) :
    a ∈ moves g L i d ∧ a ∉ rim g i d u ∧ Hit g (region g L e c) i d a v := by
  have ui : u ∈ g i := by simp [ends]
  obtain ⟨x,hx,nx⟩ := H.gap ui d
  have eq := R.onlyGap H base tr ui pu miss hx nx
  rw [eq] at hx nx
  obtain ⟨ma,rv⟩ := missing H.bad (tr.near base) ends hx nx
  obtain ⟨j,ji,vj,rfl⟩ := rimMem.mp rv
  exact ⟨ma,nx,j,tr.there ⟨ji.symm,v,by simp [ends],vj⟩ ma,ji,vj,rfl⟩

theorem Shortage.free (A : Shortage g L k e c a P) (tr : Travel g L e c i d) :
    a ∈ moves g L i d := by
  obtain ⟨u,ui,pu,miss⟩ := A.lacks tr
  obtain ⟨v,ends⟩ := Sym2.mem_iff_exists.mp ui
  exact (A.req.witness A.ins A.base tr ends pu miss).1

theorem Shortage.allowed (A : Shortage g L k e c a P) (hi : i ∈ region g L e c) :
    a ∈ room g L e c i := by
  obtain ⟨d,tr⟩ := regionMem.mp hi
  exact tr.stays (A.free tr)

#print axioms Request.force
#print axioms Request.witness
#print axioms Shortage.allowed

end
end LECC.Hole
