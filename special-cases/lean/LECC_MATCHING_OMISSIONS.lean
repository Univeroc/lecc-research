import LECC_OMIT_SPREAD

/-!
# A colour missing on a matching, with at most one omission on each of two rows

The third ordinary row can contain arbitrarily many omitted positions.
For up to four omissions in a matching the row condition is automatic.
Uses the same multigraph and colour types as LECC.General.Target.
-/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}

variable [Fintype E]

theorem Full.thin (m : Full g A B C) (M : Missing g L a D)
    (nl : ∀ i, ¬(g i).IsDiag) (sa : (D ∩ A).card ≤ 1) (sb : (D ∩ B).card ≤ 1) :
    Sol g L := by
  by_cases da : Disjoint D A
  · exact m.blank M da
  by_cases db : Disjoint D B
  · exact m.swap.blank M db
  obtain ⟨e,ed,ea⟩ := not_disjoint_iff.mp da
  obtain ⟨f,fd,fb⟩ := not_disjoint_iff.mp db
  have rest (i) (id : i ∈ D) (n : i ∉ ({e,f} : Finset E)) : i ∈ C := by
    rcases mem_union.mp (m.all i) with ab | ic
    · exfalso
      apply n
      rw [mem_insert,mem_singleton]
      exact (mem_union.mp ab).imp
        (fun ia => card_le_one.mp sa _ (mem_inter.mpr ⟨id,ia⟩) _ (mem_inter.mpr ⟨ed,ea⟩))
        (fun ib => card_le_one.mp sb _ (mem_inter.mpr ⟨id,ib⟩) _ (mem_inter.mpr ⟨fd,fb⟩))
    exact ic
  obtain ⟨P,seg⟩ := takeSegment g D A B e
  exact (seg.spread m M.apart ea fb ed fd rest).solve M nl

omit [Fintype E] in
theorem Full.count (m : Full g A B C) (D : Finset E) :
    (D ∩ A).card + (D ∩ B).card + (D ∩ C).card = D.card := by
  have h : D ∩ A ∪ D ∩ B ∪ D ∩ C = D := by
    ext i
    have t := m.all i
    simp only [mem_union,mem_inter] at t ⊢
    tauto
  have ab : Disjoint (D ∩ A) (D ∩ B) := m.ab.mono inter_subset_right inter_subset_right
  have ac : Disjoint (D ∩ A ∪ D ∩ B) (D ∩ C) := by
    apply disjoint_left.mpr
    intro i hi ci
    rcases mem_union.mp hi with ia | ib
    · exact disjoint_left.mp m.ac (mem_inter.mp ia).2 (mem_inter.mp ci).2
    exact disjoint_left.mp m.bc (mem_inter.mp ib).2 (mem_inter.mp ci).2
  rw [← card_union_of_disjoint ab,← card_union_of_disjoint ac,h]

theorem Full.four (m : Full g A B C) (M : Missing g L a D)
    (nl : ∀ i, ¬(g i).IsDiag) (small : D.card ≤ 4) : Sol g L := by
  by_cases da : Disjoint D A
  · exact m.blank M da
  by_cases db : Disjoint D B
  · exact m.rotate.blank M db
  by_cases dc : Disjoint D C
  · exact m.rotate.rotate.blank M dc
  have pos {X : Finset E} (nd : ¬Disjoint D X) : 0 < (D ∩ X).card := by
    obtain ⟨i,id,ix⟩ := not_disjoint_iff.mp nd
    exact card_pos.mpr ⟨i,mem_inter.mpr ⟨id,ix⟩⟩
  have aa := pos da
  have bb := pos db
  have cc := pos dc
  have total := m.count D
  by_cases qa : (D ∩ A).card ≤ 1
  · by_cases qb : (D ∩ B).card ≤ 1
    · exact m.thin M nl qa qb
    exact m.rotate.rotate.thin M nl (by omega) qa
  exact m.rotate.thin M nl (by omega) (by omega)

def line (s : E → ℕ) (k : ℕ) := univ.filter fun i => s i = k

def omitted (L : E → Finset ℕ) (a : ℕ) := univ.filter fun i => a ∉ L i

theorem ofRows (ok : Proper g s) (bd : ∀ i, s i < 3) :
    Full g (line s 0) (line s 1) (line s 2) := by
  have m (k) : Matching g (line s k) :=
    fun i hi j hj ij => ok i j ij ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have d (k l) (ne : k ≠ l) : Disjoint (line s k) (line s l) :=
    disjoint_left.mpr fun _ hk hl => ne ((mem_filter.mp hk).2.symm.trans (mem_filter.mp hl).2)
  refine ⟨m _,m _,m _,d _ _ (by decide),d _ _ (by decide),d _ _ (by decide),?_⟩
  intro i
  have := bd i
  simp [line]
  omega

theorem thinOmissions (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < 3) (sz : ∀ i, (L i).card = 3)
    (ind : Matching g (omitted L a))
    (zero : ((omitted L a) ∩ line s 0).card ≤ 1)
    (one : ((omitted L a) ∩ line s 1).card ≤ 1) :
    ∃ c, Proper g c ∧ ∀ i, c i ∈ L i :=
  (ofRows ok bd).thin (a := a) ⟨sz,by simp [omitted],ind⟩ nl zero one

theorem fourOmissions (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < 3) (sz : ∀ i, (L i).card = 3)
    (ind : ∀ i, a ∉ L i → ∀ j, a ∉ L j → ¬Adj g i j)
    (small : (omitted L a).card ≤ 4) :
    ∃ c, Proper g c ∧ ∀ i, c i ∈ L i :=
  (ofRows ok bd).four (a := a) ⟨sz,by simp,
    fun i hi j hj => ind i (mem_filter.mp hi).2 j (mem_filter.mp hj).2⟩ nl small

#print axioms Full.thin
#print axioms Full.four
#print axioms thinOmissions
#print axioms fourOmissions

end
end LECC.OmitRows
