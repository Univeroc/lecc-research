import LECC_HOLE_CHAINRIM

/-! # Equality of exterior palettes along restricted slides -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {D Z : Finset V} {m : E} {o : E → ℕ}
namespace Stripe

theorem Bank.handoff (H : Bank g L k e c a P B)
    (ut : u ∈ tips g (region g L e c) B) (xt : x ∈ tips g (region g L e c) B)
    (tr : Travel g L e c i d) (ui : u ∈ g i) (xj : x ∈ g j)
    (adj : Adj g i j) (mv : d j ∈ moves g L i d) :
    wall g L e c u = wall g L e c x := by
  have bu := (bankMem.mp (tipMem.mp ut).1).2
  have bx := (bankMem.mp (tipMem.mp xt).1).2
  have after := tr.step adj mv
  obtain ⟨ij,v,vi,vj⟩ := adj
  by_cases bv : B v
  · rw [H.cut.unique tr.here ui vi bu bv,H.cut.unique after.here xj vj bx bv]
  have eq := H.opposite xt after xj vj bv
  rw [rimSlide vi vj ij,H.opposite ut tr ui vi bv] at eq
  have ax : a ∉ wall g L e c x := after.safe xj (H.loses.allowed after.here)
  have au : a ∉ wall g L e c u := tr.safe ui (H.loses.allowed tr.here)
  ext t
  by_cases ta : t = a
  · simp [ta,ax,au]
  have cmp := Finset.ext_iff.mp eq t
  simpa [ta] using cmp

def chosen (g : E → Sym2 V) (S : Finset E) (Z : Finset V) :=
  S.filter fun i => ∃ u ∈ Z, u ∈ g i

omit [Fintype E] in
theorem chosenMem : i ∈ chosen g T Z ↔ i ∈ T ∧ ∃ u ∈ Z, u ∈ g i := mem_filter

omit [Fintype E] in
theorem chosenSub : chosen g T Z ⊆ T := filter_subset ..

/-- Only genuine slides. The hole must stay among the allowed edges. -/
inductive Walk (g : E → Sym2 V) (L : E → Finset ℕ) (X : Finset E) (m : E) (o : E → ℕ) :
    E → (E → ℕ) → Prop
  | start : m ∈ X → Walk g L X m o m o
  | step {i j : E} {d : E → ℕ} (prev : Walk g L X m o i d) (inX : j ∈ X)
      (adj : Adj g i j) (mv : d j ∈ moves g L i d) :
      Walk g L X m o j (Function.update d i (d j))

theorem Walk.mem (p : Walk g L X m o i d) : i ∈ X := by
  cases p with
  | start h => exact h
  | step _ h => exact h

theorem Walk.travel (p : Walk g L X m o i d) : Travel g L m o i d := by
  induction p with
  | start => exact .start
  | step _ _ adj mv ih => exact ih.step adj mv

def chain (g : E → Sym2 V) (L : E → Finset ℕ) (X : Finset E) (m : E) (o : E → ℕ) :=
  X.filter fun i => ∃ d, Walk g L X m o i d

theorem chainMem : i ∈ chain g L X m o ↔ ∃ d, Walk g L X m o i d :=
  ⟨fun h => (mem_filter.mp h).2,fun ⟨d,p⟩ => mem_filter.mpr ⟨p.mem,d,p⟩⟩

theorem Walk.frozen (p : Walk g L X m o i d) (out : j ∉ chain g L X m o) :
    d j = o j := by
  induction p with
  | start => rfl
  | @step i f b old _ _ _ ih =>
    have ji : j ≠ i := fun h => out (h.symm ▸ chainMem.mpr ⟨b,old⟩)
    exact (Function.update_of_ne ji ..).trans ih

#print axioms Bank.handoff
#print axioms Walk.frozen

end Stripe

end
end LECC.Hole
