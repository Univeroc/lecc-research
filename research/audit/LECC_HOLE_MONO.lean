import LECC_HOLE_EXPOSED

/-! # Matching number and parity of one-colour failure -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {P Q : V → Prop}

def verticesOf (g : E → Sym2 V) (T : Finset E) := T.biUnion fun i => (g i).toFinset

def Matching (g : E → Sym2 V) (T : Finset E) : Prop :=
  ∀ ⦃i⦄, i ∈ T → ∀ ⦃j⦄, j ∈ T → ¬ Adj g i j

def mono (T : Finset E) (i : E) (d : E → ℕ) (a : ℕ) :=
  (T.erase i).filter fun j => d j = a

omit [Fintype E] in
theorem atVertex : u ∈ verticesOf g T ↔ Incident g T u := by
  simp [verticesOf,Incident]

omit [Fintype E] in
theorem inMono : j ∈ mono T i d a ↔ j ∈ T ∧ j ≠ i ∧ d j = a := by
  simp only [mono,mem_filter,mem_erase]
  exact ⟨fun h => ⟨h.1.2,h.1.1,h.2⟩,fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩⟩

omit [Fintype E] in
theorem hitMono : u ∈ verticesOf g (mono T i d a) ↔ Hit g T i d a u := by
  rw [atVertex]
  constructor
  · rintro ⟨j,hj,uj⟩
    obtain ⟨jt,ji,eq⟩ := inMono.mp hj
    exact ⟨j,jt,ji,uj,eq⟩
  rintro ⟨j,jt,ji,uj,eq⟩
  exact ⟨j,inMono.mpr ⟨jt,ji,eq⟩,uj⟩

omit [Fintype E] in
theorem Matching.disjoint (M : Matching g T) :
    (↑T : Set E).PairwiseDisjoint fun i => (g i).toFinset := by
  intro i hi j hj ij
  exact disjoint_left.mpr fun u ui uj =>
    M hi hj ⟨ij,u,Sym2.mem_toFinset.mp ui,Sym2.mem_toFinset.mp uj⟩

omit [Fintype E] in
theorem Matching.count (M : Matching g T) (nl : ∀ j, ¬ (g j).IsDiag) :
    (verticesOf g T).card = T.card * 2 := by
  unfold verticesOf
  rw [card_biUnion M.disjoint]
  simp [Sym2.card_toFinset,nl]

theorem Near.matching (good : Near g L i d) : Matching g (mono T i d a) := by
  intro j hj f hf adj
  obtain ⟨_,ji,je⟩ := inMono.mp hj
  obtain ⟨_,fi,fe⟩ := inMono.mp hf
  exact good.2 j (by simp [ji]) f (by simp [fi]) adj (je.trans fe.symm)

theorem Shortage.vertices (A : Shortage g L k e c a P) (tr : Travel g L e c i d)
    (ui : u ∈ g i) (miss : ¬ Hit g (region g L e c) i d a u) :
    verticesOf g (region g L e c) = insert u (verticesOf g (mono (region g L e c) i d a)) := by
  ext v
  rw [atVertex,mem_insert,hitMono]
  constructor
  · intro hv
    by_cases vu : v = u
    · exact .inl vu
    right
    by_cases vi : v ∈ g i
    · exact A.oneEnd tr ui vi (Ne.symm vu) miss
    exact A.off tr hv vi
  rintro (rfl|⟨j,hj,_,vj,_⟩)
  · exact ⟨i,tr.here,ui⟩
  exact ⟨j,hj,vj⟩

theorem Shortage.odd (A : Shortage g L k e c a P) (nl : ∀ j, ¬ (g j).IsDiag)
    (tr : Travel g L e c i d) :
    (verticesOf g (region g L e c)).card =
      (mono (region g L e c) i d a).card * 2 + 1 := by
  obtain ⟨u,ui,_,miss⟩ := A.lacks tr
  rw [A.vertices tr ui miss,card_insert_of_notMem (mt hitMono.mp miss),
    (Near.matching (tr.near A.base)).count nl]

theorem Instance.evenServed (H : Instance g L k) (nl : ∀ j, ¬ (g j).IsDiag)
    (base : Near g L e c) (even : (verticesOf g (region g L e c)).card % 2 = 0)
    (R : Request g L e c a P) : Served g L e c a P := by
  by_contra no
  have A : Shortage g L k e c a P := ⟨H,base,R,no⟩
  have := A.odd nl .start
  omega

#print axioms Matching.count
#print axioms Shortage.odd
#print axioms Instance.evenServed

end
end LECC.Hole
