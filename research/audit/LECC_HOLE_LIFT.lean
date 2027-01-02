import LECC_HOLE_CHARGE

/-!
# An input-side exclusion and the edge-count convention

This is a lifting statement for all solutions of the one-edge change,
without extremality or the failure of the original conjecture.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

variable {c : E → ℕ} {e f z : E}

theorem sideSize (ok : Proper g s) (bd : ∀ i, s i < k)
    {v : V} (hv : v ∈ g j) : ((starAt g v).erase j).card ≤ k - 1 := by
  have hj : j ∈ starAt g v := mem_filter.mpr ⟨mem_univ _,hv⟩
  rw [card_erase_of_mem hj]
  exact Nat.sub_le_sub_right (sizeStar ok bd v) _

theorem nbrBound (ok : Proper g s) (bd : ∀ i, s i < k) (j : E) :
    (nbr g univ j).card ≤ (k - 1) + (k - 1) := by
  obtain ⟨⟨u,v⟩,eq⟩ := Sym2.mk_surjective (g j)
  have ends : g j = s(u,v) := eq.symm
  have sub : nbr g univ j ⊆ ((starAt g u).erase j ∪ (starAt g v).erase j) := by
    intro i hi
    obtain ⟨ne,w,wj,wi⟩ := (nbrMem.mp hi).2
    rw [ends,Sym2.mem_iff] at wj
    rcases wj with rfl | rfl
    · exact mem_union_left _ (mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨mem_univ _,wi⟩⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨mem_univ _,wi⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (sideSize ok bd (by simp [ends])) (sideSize ok bd (by simp [ends]))))

theorem perEdge (ok : Proper g s) (bd : ∀ i, s i < k) (e j : E) :
    slots g e k j ≤ k - 1 := by
  have n := nbrBound ok bd j
  unfold slots
  omega

theorem Packing.two (p : Packing g L e a k S) (pos : 0 < k)
    (ok : Proper g s) (bd : ∀ i, s i < k) : 2 ≤ S.card := by
  by_contra! small
  have h := p.bound
  have bound : ∑ j ∈ S, slots g e k j ≤ ∑ _ ∈ S, (k - 1) :=
    sum_le_sum fun j _ => perEdge ok bd e j
  rw [sum_const,smul_eq_mul] at bound
  have l := Nat.mul_le_mul_right (k - 1) (show S.card ≤ 1 by omega)
  omega

theorem isolatedLift (sz : ∀ i, (L i).card = k) (miss : a ∉ L e)
    (around : ∀ i, Adj g e i → a ∈ L i)
    (fail : ¬∃ T, Packing g L e a k T)
    (sol : Sol g (shift L a b {e})) : Sol g L := by
  obtain ⟨c,ok,fit⟩ := sol
  have away (i) (ne : i ≠ e) : c i ∈ L i := by
    have hf := fit i
    rw [shiftOut (show i ∉ ({e} : Finset E) by simpa using ne)] at hf
    exact hf
  have h := fit e
  rw [shiftIn (mem_singleton_self _)] at h
  rcases mem_insert.mp h with ca | ce
  · have hr : Outside g L c a e := ⟨ok,ca,miss,away⟩
    by_contra no
    exact fail ⟨_,hr.pack no sz around⟩
  · refine ⟨c,ok,?_⟩
    intro i
    by_cases hi : i = e
    · subst i
      exact (mem_erase.mp ce).2
    exact away i hi

theorem Tight.twoAnchors (D : Tight g L s B k) (miss : a ∉ L e)
    (around : ∀ i, Adj g e i → a ∈ L i) :
    ∃ c, Outside g L c a e ∧ Packing g L e a k (anchors g L c e a) ∧
      2 ≤ (anchors g L c e a).card := by
  obtain ⟨c,H⟩ := D.isolated miss around
  have p := H.pack D.bad D.size around
  exact ⟨c,H,p,p.two (by have := D.big; omega) D.rows D.bound⟩

#print axioms perEdge
#print axioms Packing.two
#print axioms isolatedLift
#print axioms Tight.twoAnchors

end
end LECC.Hole.Junction
