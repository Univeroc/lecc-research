import LECC_HOLE_STRIPE

/-! # Peeling a forced right end and retaining the other forced ends -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {B : V → Prop} {D Z : Finset V}

namespace Stripe

def Lift (g : E → Sym2 V) (N : E → Finset ℕ) (X T : Finset E) :=
  ∀ d, Valid g X N d → ∃ s, Valid g T N s ∧ ∀ i ∈ X, s i = d i

structure Peel (g : E → Sym2 V) (N : E → Finset ℕ) (B : V → Prop)
    (T : Finset E) (c : E → ℕ) (u v : V) (i : E) (t : ℕ) : Prop where
  data : PathData g N B T c
  rv : ¬ B v
  single : (arms g T v).card ≤ 1
  here : i ∈ T
  edge : g i = s(u,v)
  left : B u
  col : c i = t

def rest (g : E → Sym2 V) (T : Finset E) (u : V) := T.filter fun j => u ∉ g j

omit [Fintype E] in
theorem restMem : f ∈ rest g T u ↔ f ∈ T ∧ u ∉ g f := mem_filter

omit [Fintype E] in
theorem restSub : rest g T u ⊆ T := filter_subset ..

omit [Fintype E] in
theorem Peel.atU (A : Peel g N B T c u v i t) : u ∈ g i := by simp [A.edge]
omit [Fintype E] in
theorem Peel.atV (A : Peel g N B T c u v i t) : v ∈ g i := by simp [A.edge]
omit [Fintype E] in
theorem Peel.smaller (A : Peel g N B T c u v i t) : (rest g T u).card < T.card :=
  card_lt_card ((ssubset_iff_of_subset restSub).mpr
    ⟨i,A.here,fun h => (restMem.mp h).2 A.atU⟩)

omit [Fintype E] in
theorem Peel.isolated (A : Peel g N B T c u v i t)
    (hf : f ∈ rest g T u) : ¬ Adj g i f := by
  rintro ⟨ne,x,xi,xf⟩
  rw [A.edge,Sym2.mem_iff] at xi
  rcases xi with rfl|rfl
  · exact (restMem.mp hf).2 xf
  exact ne (thin A.single A.here A.atV (restMem.mp hf).1 xf)

omit [Fintype E] in
theorem Peel.newLeaves (A : Peel g N B T c u v i t) :
    leaves g B (rest g T u) c t ⊆ (leaves g B T c t).erase u := by
  intro y hy
  obtain ⟨byy,small,f,hf,yf,eq⟩ := leafMem.mp hy
  obtain ⟨ft,no⟩ := restMem.mp hf
  have ne : y ≠ u := fun h => no (h ▸ yf)
  refine mem_erase.mpr ⟨ne,leafMem.mpr ⟨byy,?_,f,ft,yf,eq⟩⟩
  have sub : arms g T y ⊆ arms g (rest g T u) y := by
    intro j hj
    obtain ⟨jt,yj⟩ := arm.mp hj
    exact arm.mpr ⟨restMem.mpr ⟨jt,fun uj => ne (A.data.cut.unique jt yj uj byy A.left)⟩,yj⟩
  exact (card_le_card sub).trans small

omit [Fintype E] in
theorem Peel.other (A : Peel g N B T c u v i t)
    (ext : Lift g N (rest g T u) T) (yv : y ≠ v) (F : Forced g N B T t y) :
    Forced g N B (rest g T u) t y := by
  obtain ⟨f,ft,yf,eq⟩ := F.all c A.data.good
  have fi : f ≠ i := by
    rintro rfl
    exact yv (A.data.cut.swap.unique ft yf A.atV F.right A.rv)
  have uf : u ∉ g f := fun h =>
    A.data.good.2 f ft i A.here ⟨fi,u,h,A.atU⟩ (eq.trans A.col.symm)
  have fr := restMem.mpr ⟨ft,uf⟩
  refine ⟨F.right,(card_le_card (armsSub _ restSub)).trans F.single,?_⟩
  intro d good
  obtain ⟨s,ok,same⟩ := ext d good
  obtain ⟨j,jt,yj,sj⟩ := F.all s ok
  have jfr := thin F.single jt yj ft yf
  exact ⟨f,fr,yf,(same f fr).symm.trans (by simpa [jfr] using sj)⟩

omit [Fintype E] in
theorem Peel.liftOne (A : Peel g N B T c u v i t) (one : (arms g T u).card ≤ 1) :
    Lift g N (rest g T u) T := by
  have decomp : T = insert i (rest g T u) := by
    ext f
    rw [mem_insert,restMem]
    constructor
    · intro ft
      by_cases uf : u ∈ g f
      · exact .inl (thin one ft uf A.here A.atU)
      exact .inr ⟨ft,uf⟩
    exact fun h => h.elim (fun fi => fi.symm ▸ A.here) And.left
  intro d good
  have no : i ∉ rest g T u := fun h => (restMem.mp h).2 A.atU
  have ok := attach good no (A.data.good.1 i A.here) (fun _ h a => (A.isolated h a).elim)
  refine ⟨_,decomp.symm ▸ ok,?_⟩
  intro f hf
  exact Function.update_of_ne (show f ≠ i from fun h => no (h ▸ hf)) ..

#print axioms Peel.newLeaves
#print axioms Peel.other
#print axioms Peel.liftOne

end Stripe

end
end LECC.Hole
