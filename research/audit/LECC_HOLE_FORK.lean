import LECC_HOLE_EXIT
import LECC_STAR_PORTS

/-!
# A branch in every minimal counterexample of index at most three

We retain the universal quantifier over the given start. The result also
works for larger indices when changes of lists occur only at small stars.
-/

open LECC.General LECC.Ports Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {e f i j : E} {u : V}
  {L : E → Finset ℕ} {c d : E → ℕ} {k : ℕ}

def label (k : ℕ) (A : Finset ℕ) (eq : A.card = k) : Fin k ≃ ↥A :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans eq)).symm

theorem Instance.mixed (H : Instance g L k) :
    ∃ e f, Adj g e f ∧ L e ≠ L f := by
  by_contra! same
  obtain ⟨s,ok,bd⟩ := H.rows
  apply H.bad
  let r (i) : Fin k := ⟨s i,bd i⟩
  refine ⟨fun i => (label k (L i) (H.size i) (r i)).val,?_,fun i => Subtype.prop _⟩
  intro i j a
  have eq := same i j a
  have hx : (label k (L i) (H.size i) (r j)).val =
      (label k (L j) (H.size j) (r j)).val := by
    have ap (A B : Finset ℕ) (ha : A.card = k) (hb : B.card = k) (eq : A = B) :
        (label k A ha (r j)).val = (label k B hb (r j)).val := by
      subst B
      rfl
    exact ap _ _ _ _ eq
  intro col
  exact ok i j a (congrArg Fin.val ((label k (L i) (H.size i)).injective
    (Subtype.ext (col.trans hx.symm))))

def Single (g : E → Sym2 V) (L : E → Finset ℕ) (u : V) (e : E) : Prop :=
  u ∈ g e ∧ ∀ j, j ≠ e → u ∈ g j → L j ≠ L e

theorem singleAt (ue : u ∈ g e) (uf : u ∈ g f) (diff : L e ≠ L f)
    (small : (starAt g u).card ≤ 3) :
    Single g L u e ∨ Single g L u f := by
  by_contra no
  have ne : ¬ ∀ i, i ≠ e → u ∈ g i → L i ≠ L e := fun h => no (.inl ⟨ue,h⟩)
  have nf : ¬ ∀ j, j ≠ f → u ∈ g j → L j ≠ L f := fun h => no (.inr ⟨uf,h⟩)
  push Not at ne nf
  obtain ⟨i,ie,ui,li⟩ := ne
  obtain ⟨j,jf,uj,lj⟩ := nf
  have dis : Disjoint ({i,e} : Finset E) {j,f} := by
    rw [disjoint_left]
    intro t ht ht'
    have a : L t = L e := by
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl <;> first | rfl | exact li
    have b : L t = L f := by
      simp only [mem_insert,mem_singleton] at ht'
      rcases ht' with rfl | rfl <;> first | rfl | exact lj
    exact diff (a.symm.trans b)
  have mem (t) (h : u ∈ g t) : t ∈ starAt g u := mem_filter.mpr ⟨mem_univ _,h⟩
  have inc : ({i,e} : Finset E) ∪ {j,f} ⊆ starAt g u :=
    union_subset (insert_subset (mem i ui) (singleton_subset_iff.mpr (mem e ue)))
      (insert_subset (mem j uj) (singleton_subset_iff.mpr (mem f uf)))
  have count := (card_le_card inc).trans small
  rw [card_union_of_disjoint dis,card_pair ie,card_pair jf] at count
  omega

theorem Instance.single (H : Instance g L k) (small : k ≤ 3) :
    ∃ e u, Single g L u e := by
  obtain ⟨e,f,⟨_,u,ue,uf⟩,diff⟩ := H.mixed
  obtain ⟨s,ok,bd⟩ := H.rows
  rcases singleAt ue uf diff ((sizeStar ok bd u).trans small) with h | h
  · exact ⟨e,u,h⟩
  exact ⟨f,u,h⟩

theorem Instance.nearOfSmaller (H : Instance g L k) (sm : Smaller k (Fintype.card E))
    (loop : ∀ e, ¬(g e).IsDiag) (e : E) : ∃ c, Near g L e c := by
  let T : Finset E := univ.erase e
  have fewer : Fintype.card ↥T < Fintype.card E := by
    rw [Fintype.card_coe,← card_univ]
    exact card_erase_lt_of_mem (mem_univ _)
  obtain ⟨s,ok,bd⟩ := H.rows
  have rows : Proper (fun i : T => g i) (fun i => s i) :=
    fun i j a => ok _ _ ⟨fun eq => a.1 (Subtype.ext eq),a.2⟩
  obtain ⟨c,hc,mc⟩ := sm _ _ fewer _ (fun i => loop i) _ rows
    (fun i => bd i) (fun i => L i) (fun i => (H.size i).ge)
  let d (i) := if hi : i ∈ T then c ⟨i,hi⟩ else 0
  have eq (i) (hi : i ∈ T) : d i = c ⟨i,hi⟩ := dite_eq_left hi
  refine ⟨d,?_,?_⟩
  · intro i hi
    rw [eq i hi]
    exact mc _
  intro i hi j hj a
  rw [eq i hi,eq j hj]
  exact hc _ _ ⟨fun h => a.1 (congrArg Subtype.val h),a.2⟩

theorem Instance.fork (H : Instance g L k) (small : k ≤ 3)
    (can : ∀ e, ∃ c, Near g L e c) :
    ∃ e u, Single g L u e ∧ (∃ c, Near g L e c) ∧
      ∀ c, Near g L e c → ∃ i d, Travel g L e c i d ∧ Near g L i d ∧
        (moves g L i d).card = 3 := by
  obtain ⟨e,u,one⟩ := H.single small
  refine ⟨e,u,one,can e,?_⟩
  intro c h
  obtain ⟨i,d,r,hd,lo⟩ := H.exitAt h one.1 one.2
  have hi : (moves g L i d).card ≤ 3 :=
    (card_le_card (filter_subset _ _)).trans ((H.size i).trans_le small)
  exact ⟨i,d,r,hd,le_antisymm hi lo⟩

theorem Instance.notRigid (H : Instance g L k) (small : k ≤ 3)
    (sm : Smaller k (Fintype.card E)) (loop : ∀ e, ¬(g e).IsDiag) :
    ¬ Rigid g L := by
  intro rigid
  obtain ⟨e,_,_,⟨c,h⟩,all⟩ := H.fork small (H.nearOfSmaller sm loop)
  obtain ⟨i,d,_,hd,eq⟩ := all c h
  have := rigid i d hd
  omega

#print axioms Instance.mixed
#print axioms Instance.fork
#print axioms Instance.notRigid

end
end LECC.Hole
