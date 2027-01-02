import LECC_HOLE_BANKROWS

/-! # Forced right ends on a bipartite graph of degree at most two -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {B : V → Prop} {D Z : Finset V}

namespace Stripe

def arms (g : E → Sym2 V) (T : Finset E) (u : V) := T.filter fun i => u ∈ g i

omit [Fintype E] in
theorem arm : i ∈ arms g T u ↔ i ∈ T ∧ u ∈ g i := mem_filter

omit [Fintype E] in
theorem armsSub (u : V) (sub : X ⊆ T) : arms g X u ⊆ arms g T u :=
  filter_subset_filter _ sub

theorem armsUniv : arms g univ u = starAt g u := rfl

omit [Fintype E] in
theorem thin (small : (arms g T u).card ≤ 1)
    (hi : i ∈ T) (ui : u ∈ g i) (hj : j ∈ T) (uj : u ∈ g j) : i = j :=
  card_le_one.mp small i (arm.mpr ⟨hi,ui⟩) j (arm.mpr ⟨hj,uj⟩)

omit [Fintype E] in
theorem decArm (small : (arms g T u).card ≤ k + 1)
    (hi : i ∈ T) (ui : u ∈ g i) (sub : X ⊆ T) (no : i ∉ X) :
    (arms g X u).card ≤ k := by
  have ss := ssubset_iff_of_subset (armsSub (g := g) u sub)
  have lt := card_lt_card (ss.mpr ⟨i,arm.mpr ⟨hi,ui⟩,fun h => no (arm.mp h).1⟩)
  omega

omit [Fintype E] in
theorem armChoice (small : (arms g T u).card ≤ 2)
    (hi : i ∈ T) (ui : u ∈ g i) (hj : j ∈ T) (uj : u ∈ g j) (ij : i ≠ j)
    (hf : f ∈ T) (uf : u ∈ g f) : f = i ∨ f = j := by
  by_cases ne : f = i
  · exact .inl ne
  have bound := decArm (k := 1) small hi ui (erase_subset i T) (notMem_erase i T)
  exact .inr (thin bound (mem_erase.mpr ⟨ne,hf⟩) uf (mem_erase.mpr ⟨ij.symm,hj⟩) uj)

omit [Fintype E] in
theorem shrink (ok : Valid g T N d) (sub : X ⊆ T) : Valid g X N d :=
  ⟨fun _ h => ok.1 _ (sub h),fun _ h _ m => ok.2 _ (sub h) _ (sub m)⟩

omit [Fintype E] in
theorem attach (ok : Valid g X N d) (no : i ∉ X) (ht : t ∈ N i)
    (safe : ∀ j ∈ X, Adj g i j → t ≠ d j) :
    Valid g (insert i X) N (Function.update d i t) := by
  have old : Valid g ((insert i X).erase i) N d := by rwa [erase_insert no]
  apply old.add ht
  intro j hj
  obtain ⟨h,a⟩ := nbrMem.mp hj
  exact safe j ((mem_insert.mp h).resolve_left a.1.symm) a

structure PathData (g : E → Sym2 V) (N : E → Finset ℕ) (B : V → Prop)
    (T : Finset E) (c : E → ℕ) : Prop where
  cut : Bipartition g T B
  two : ∀ u, (arms g T u).card ≤ 2
  same : ∀ ⦃i j u⦄, i ∈ T → j ∈ T → B u → u ∈ g i → u ∈ g j → N i = N j
  good : Valid g T N c

structure Forced (g : E → Sym2 V) (N : E → Finset ℕ) (B : V → Prop)
    (T : Finset E) (t : ℕ) (v : V) : Prop where
  right : ¬ B v
  single : (arms g T v).card ≤ 1
  all : ∀ d, Valid g T N d → ∃ i ∈ T, v ∈ g i ∧ d i = t

def leaves (g : E → Sym2 V) (B : V → Prop) (T : Finset E) (c : E → ℕ) (t : ℕ) :=
  (bank g T B).filter fun u =>
    (arms g T u).card ≤ 1 ∧ ∃ i ∈ T, u ∈ g i ∧ c i = t

omit [Fintype E] in
theorem leafMem : u ∈ leaves g B T c t ↔
    B u ∧ (arms g T u).card ≤ 1 ∧ ∃ i ∈ T, u ∈ g i ∧ c i = t := by
  rw [leaves,mem_filter,bankMem]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun ⟨bu,one,i,hi,ui,eq⟩ =>
    ⟨⟨⟨i,hi,ui⟩,bu⟩,one,i,hi,ui,eq⟩⟩

omit [Fintype E] in
theorem PathData.restrict (H : PathData g N B T c) (sub : X ⊆ T) : PathData g N B X c :=
  ⟨H.cut.restrict sub,fun u => (card_le_card (armsSub (g := g) u sub)).trans (H.two u),
    fun _ _ _ hi hj => H.same (sub hi) (sub hj),shrink H.good sub⟩

omit [Fintype E] in
theorem PathData.dest (H : PathData g N B T c) (hi : i ∈ T)
    (ui : u ∈ g i) (bu : B u) : ∃ v, g i = s(u,v) ∧ ¬ B v := by
  obtain ⟨x,v,ends,bx,bv⟩ := H.cut hi
  have xu := H.cut.unique hi (by simp [ends]) ui bx bu
  exact ⟨v,xu ▸ ends,bv⟩

#print axioms PathData.restrict
#print axioms decArm

end Stripe

end
end LECC.Hole
