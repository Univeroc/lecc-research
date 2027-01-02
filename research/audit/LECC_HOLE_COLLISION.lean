import LECC_HOLE_JUNCTION

/-!
# Reading one cross-list conflict from a complete solution

A colour shared by a pair read at the old vertex is absent from all
connector edges. Exactly one member of the chosen list is absent there.
This controls all conflicts in the very same assignment.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L : E → Finset ℕ}
  {s : E → ℕ} {u v : V} {P : Finset ℕ} {e f i j : E} {k : ℕ}
  {X : Finset ℕ} {y : E ⊕ ↥X → ℕ}

def first (y : E ⊕ ↥X → ℕ) (i : E) := y (.inl i)
def used (y : E ⊕ ↥X → ℕ) := univ.image fun r : ↥X => y (.inr r)

theorem endpoint (hy : Proper (net g L s u P X) y)
    (ne : i ≠ j) (vi : v ∈ g i) (vj : v ∈ g j)
    (eq : first y i = first y j) :
    v = u ∧ ((L i = P ∧ L j ≠ P) ∨ (L j = P ∧ L i ≠ P)) := by
  have none (x : V ⊕ Bool) (hi : x ∈ net g L s u P X (.inl i))
      (hj : x ∈ net g L s u P X (.inl j)) : False :=
    hy _ _ ⟨fun h => ne (Sum.inl.inj h),x,hi,hj⟩ eq
  have one : (v = u ∧ L i = P) ∨ (v = u ∧ L j = P) := by
    by_contra! nh
    exact none (.inl v) (leftMem.mpr ⟨vi,fun z => nh.1 z.1 z.2⟩)
      (leftMem.mpr ⟨vj,fun z => nh.2 z.1 z.2⟩)
  have vu := one.elim And.left And.left
  subst v
  have sep (pi : L i = P) (pj : L j = P) : False :=
    none (.inr true) (rightMem.mpr ⟨rfl,vi,pi⟩) (rightMem.mpr ⟨rfl,vj,pj⟩)
  refine ⟨rfl,?_⟩
  rcases one with one | one
  · exact Or.inl ⟨one.2,sep one.2⟩
  · exact Or.inr ⟨one.2,fun pi => sep pi one.2⟩

theorem skip (hy : Proper (net g L s u P X) y)
    (ui : u ∈ g i) (uj : u ∈ g j) (pi : L i = P) (pj : L j ≠ P)
    (eq : first y i = first y j) : first y i ∉ used y := by
  intro appears
  obtain ⟨r,_,hr⟩ := mem_image.mp appears
  by_cases gr : Group g L s u P r.val
  · exact hy (.inr r) (.inl j) ⟨by simp,.inl u,
      linkLeft.mpr ⟨rfl,gr⟩,leftMem.mpr ⟨uj,fun z => pj z.2⟩⟩ (hr.trans eq)
  · exact hy (.inr r) (.inl i) ⟨by simp,.inr true,
      linkRight.mpr gr,rightMem.mpr ⟨rfl,ui,pi⟩⟩ hr

theorem lone (hy : Proper (net g L s u P X) y)
    (fit : ∀ a, y a ∈ labels L P X a)
    (size : P.card = X.card + 1) {a b : ℕ}
    (ha : a ∈ P) (na : a ∉ used y) (hb : b ∈ P) (nb : b ∉ used y) : a = b := by
  have sub : used y ⊆ P.erase a := by
    intro x hx
    have xa : x ≠ a := by rintro rfl; exact na hx
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨xa,fit (.inr r)⟩
  have inj : Set.InjOn (fun r : ↥X => y (.inr r)) ↑(univ : Finset ↥X) := by
    intro r _ t _ h
    by_contra ne
    exact hy _ _ ⟨fun eq => ne (Sum.inr.inj eq),.inr false,center r,center t⟩ h
  have sz : (used y).card = X.card := by
    unfold used
    rw [card_image_of_injOn inj,card_univ,Fintype.card_coe]
  have full : used y = P.erase a := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem ha]; omega)
  by_contra ab
  exact nb (full.symm ▸ mem_erase.mpr ⟨Ne.symm ab,hb⟩)

def Clash (g : E → Sym2 V) (L : E → Finset ℕ) (u : V)
    (P : Finset ℕ) (c : E → ℕ) (i j : E) : Prop :=
  u ∈ g i ∧ u ∈ g j ∧ L i = P ∧ L j ≠ P ∧ c i = c j

theorem orient (hy : Proper (net g L s u P X) y)
    (a : Adj g i j) (eq : first y i = first y j) :
    Clash g L u P (first y) i j ∨ Clash g L u P (first y) j i := by
  obtain ⟨ne,v,vi,vj⟩ := a
  obtain ⟨rfl,d⟩ := endpoint hy ne vi vj eq
  exact d.imp (fun h => ⟨vi,vj,h.1,h.2,eq⟩) (fun h => ⟨vj,vi,h.1,h.2,eq.symm⟩)

theorem unique (hy : Proper (net g L s u P X) y)
    (fit : ∀ a, y a ∈ labels L P X a) (size : P.card = X.card + 1)
    (a : Clash g L u P (first y) i j) (b : Clash g L u P (first y) e f) :
    i = e ∧ j = f := by
  obtain ⟨ui,uj,pi,pj,ij⟩ := a
  obtain ⟨ue,uf,pe,pf,ef⟩ := b
  have mi : first y i ∈ P := pi ▸ (show first y i ∈ L i from fit (.inl i))
  have me : first y e ∈ P := pe ▸ (show first y e ∈ L e from fit (.inl e))
  have ie := lone hy fit size mi (skip hy ui uj pi pj ij) me (skip hy ue uf pe pf ef)
  constructor
  · by_contra ne
    exact hy (.inl i) (.inl e) ⟨fun h => ne (Sum.inl.inj h),.inr true,
      rightMem.mpr ⟨rfl,ui,pi⟩,rightMem.mpr ⟨rfl,ue,pe⟩⟩ ie
  · by_contra ne
    exact hy (.inl j) (.inl f) ⟨fun h => ne (Sum.inl.inj h),.inl u,
      leftMem.mpr ⟨uj,fun h => pj h.2⟩,leftMem.mpr ⟨uf,fun h => pf h.2⟩⟩
      (ij.symm.trans (ie.trans ef))

structure Transfer [Fintype E] (g : E → Sym2 V) (L : E → Finset ℕ)
    (u : V) (P : Finset ℕ) (c : E → ℕ) (i j : E) : Prop where
  clash : Clash g L u P c i j
  table : ∀ f, c f ∈ L f
  only : ∀ a b, Adj g a b → c a = c b → a = i ∧ b = j ∨ a = j ∧ b = i

theorem project [Fintype E] (bad : ¬Sol g L) (size : P.card = X.card + 1)
    (hy : Proper (net g L s u P X) y) (fit : ∀ a, y a ∈ labels L P X a) :
    ∃ i j, Transfer g L u P (first y) i j := by
  have table (i) : first y i ∈ L i := fit (.inl i)
  have notProp : ¬Proper g (first y) := fun h => bad ⟨_,h,table⟩
  unfold Proper at notProp
  push Not at notProp
  obtain ⟨i,j,a,eq⟩ := notProp
  have ex : ∃ i j, Clash g L u P (first y) i j := by
    rcases orient hy a eq with h | h
    · exact ⟨i,j,h⟩
    · exact ⟨j,i,h⟩
  obtain ⟨x,z,hxz⟩ := ex
  refine ⟨x,z,hxz,table,?_⟩
  intro a b ha he
  rcases orient hy ha he with h | h
  · exact Or.inl (unique hy fit size h hxz)
  · exact Or.inr (unique hy fit size h hxz).symm

#print axioms project

end
end LECC.Hole.Junction
