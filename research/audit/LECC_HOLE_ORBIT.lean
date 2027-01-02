import LECC_HOLE_RIMS

/-!
# The set of reachable holes when all slides have two choices

The assumption is local to the orbit of one given partial assignment.
The value on the hole is irrelevant. We do not identify parallel edges.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {e f i j : E} {u : V}
  {L : E → Finset ℕ} {c d : E → ℕ} {k x : ℕ} {C : Finset ℕ}

inductive Travel (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ) :
    E → (E → ℕ) → Prop
  | start : Travel g L e c e c
  | step {i j : E} {d : E → ℕ} (prev : Travel g L e c i d) (a : Adj g i j)
      (hm : d j ∈ moves g L i d) : Travel g L e c j (Function.update d i (d j))

structure Locked (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ) : Prop where
  initial : Near g L e c
  two : ∀ ⦃i d⦄, Travel g L e c i d → (moves g L i d).card ≤ 2

def region (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ) :=
  univ.filter fun i => ∃ d, Travel g L e c i d

@[simp] theorem regionMem : i ∈ region g L e c ↔ ∃ d, Travel g L e c i d := by
  simp [region]

theorem startMem : e ∈ region g L e c := regionMem.mpr ⟨c,.start⟩

theorem Travel.near (r : Travel g L e c i d) (h : Near g L e c) : Near g L i d := by
  induction r with
  | start => exact h
  | step _ a hm ih => exact slide ih a hm

def frozen (C : Finset ℕ) (i : E) (d : E → ℕ) :=
  (univ.erase i).filter fun j => d j ∈ C

@[simp] theorem frozenMem : j ∈ frozen C i d ↔ j ≠ i ∧ d j ∈ C := by
  simp [frozen]

theorem frozenSlide (nc : d j ∉ C) :
    frozen C j (Function.update d i (d j)) = frozen C i d := by
  ext t
  rw [frozenMem,frozenMem]
  by_cases ti : t = i
  · subst t
    simp [nc]
  rw [Function.update_of_ne ti]
  by_cases tj : t = j
  · subst t
    simp [nc]
  simp [ti,tj]

theorem Locked.preserve (K : Locked g L e c) (H : Instance g L k)
    (r : Travel g L e c i d) :
    core g L i d = core g L e c ∧
    frozen (core g L e c) i d = frozen (core g L e c) e c := by
  induction r with
  | start => exact ⟨rfl,rfl⟩
  | @step i j d prev a hm ih =>
    have nc : d j ∉ core g L e c := by
      rw [← ih.1]
      exact fun hz => (mem_sdiff.mp hz).2 hm
    exact ⟨(H.coreSlide (prev.near K.initial) a hm (K.two prev)
      (K.two (.step prev a hm))).trans ih.1,(frozenSlide nc).trans ih.2⟩

theorem Locked.cold (K : Locked g L e c) (H : Instance g L k)
    (hi : i ∈ region g L e c) : i ∉ frozen (core g L e c) e c := by
  obtain ⟨d,r⟩ := regionMem.mp hi
  rw [← (K.preserve H r).2]
  simp

theorem Locked.noncore (K : Locked g L e c) (H : Instance g L k)
    (r : Travel g L e c i d) (a : Adj g i j)
    (warm : j ∉ frozen (core g L e c) e c) : d j ∈ moves g L i d := by
  obtain ⟨ne,u,ui,uj⟩ := a
  have mem := H.rimSub (r.near K.initial) (K.two r) ui
    (rimMem.mpr ⟨j,ne.symm,uj,rfl⟩)
  by_contra no
  have here : d j ∈ core g L i d := mem_sdiff.mpr ⟨mem,no⟩
  obtain ⟨coreEq,frozenEq⟩ := K.preserve H r
  rw [coreEq] at here
  exact warm (frozenEq ▸ frozenMem.mpr ⟨ne.symm,here⟩)

theorem Locked.border (K : Locked g L e c) (H : Instance g L k)
    (hi : i ∈ region g L e c) (a : Adj g i j) (out : j ∉ region g L e c) :
    c j ∈ core g L e c := by
  obtain ⟨d,r⟩ := regionMem.mp hi
  by_contra n
  have warm : j ∉ frozen (core g L e c) e c := fun h => n (frozenMem.mp h).2
  exact out (regionMem.mpr ⟨_,.step r a (K.noncore H r a warm)⟩)

theorem Locked.lowDegree (K : Locked g L e c) (H : Instance g L k)
    (hi : i ∈ region g L e c) : (nbr g (region g L e c) i).card ≤ 2 := by
  obtain ⟨d,r⟩ := regionMem.mp hi
  have inj (j) (hj : j ∈ nbr g (region g L e c) i) : d j ∈ moves g L i d :=
    K.noncore H r (nbrMem.mp hj).2 (K.cold H (nbrMem.mp hj).1)
  apply le_trans _ (K.two r)
  apply card_le_card_of_injOn d inj
  intro j hj t ht eq
  have one := oneBlock (inj j hj) (blockerMem.mpr ⟨(nbrMem.mp hj).2,rfl⟩)
  have hit : t ∈ blockers g i d (d j) := blockerMem.mpr ⟨(nbrMem.mp ht).2,eq.symm⟩
  rw [one,mem_singleton] at hit
  exact hit.symm

#print axioms Locked.preserve
#print axioms Locked.border
#print axioms Locked.lowDegree

end
end LECC.Hole
