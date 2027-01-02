import LECC_HOLE_CROSS
import PaletteBlocks
import Mathlib.Data.Nat.Find

/-!
# Simultaneous choice of a bounded-palette counterexample

We first minimize the number of rows, then the mixed incidences, and
only then the edge count. Deletion is allowed because it creates no
new mixed incidence. There is no unrestricted induction on graph size.
-/

open LECC.General LECC.LocalStar LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k n m : ℕ}

structure Candidate (g : E → Sym2 V) (L : E → Finset ℕ) (s : E → ℕ)
    (B : Finset (V × ℕ)) (k : ℕ) : Prop where
  loop : ∀ i, ¬(g i).IsDiag
  rows : Proper g s
  bound : ∀ i, s i < k
  size : ∀ i, (L i).card = k
  bad : ¬ Sol g L
  limited : Limited g L k
  cov : Covers g L s B

def HasSize (k n m : ℕ) : Prop :=
  ∃ (V E : Type) (_ : Fintype E) (g : E → Sym2 V) (L : E → Finset ℕ)
      (s : E → ℕ) (B : Finset (V × ℕ)),
    Candidate g L s B k ∧ B.card = n ∧ Fintype.card E = m

structure Least (g : E → Sym2 V) (L : E → Finset ℕ) (s : E → ℕ)
    (B : Finset (V × ℕ)) (k : ℕ) : Prop extends Candidate g L s B k where
  lower : ∀ i < k, AtDegree i
  marks : ∀ b < B.card, ¬HasBudget k b
  edges : ∀ m < Fintype.card E, ¬HasSize k B.card m

theorem fromTarget (bad : ¬Target) : ∃ k, ¬AtDegree k := by
  by_contra! all
  exact bad (target_iff_local.mpr (fun i => (degree_iff i).mp (all i)))

theorem getBudget (bad : ¬AtDegree k) : ∃ n, HasBudget k n := by
  by_contra none
  apply bad
  apply (degree_iff k).mpr
  intro V E inst g loop s ok bd L size limited
  by_contra no
  obtain ⟨B,cov⟩ := marked g L s
  exact none ⟨B.card,V,E,inst,g,L,s,B,loop,ok,bd,size,no,limited,cov,rfl⟩

theorem getSize (h : HasBudget k n) : ∃ m, HasSize k n m := by
  obtain ⟨V,E,inst,g,L,s,B,loop,ok,bd,size,no,limited,cov,eq⟩ := h
  exact ⟨Fintype.card E,V,E,inst,g,L,s,B,⟨loop,ok,bd,size,no,limited,cov⟩,eq,rfl⟩

theorem pick (bad : ¬ Target) :
    ∃ (k : ℕ) (V E : Type) (_ : Fintype E) (g : E → Sym2 V) (L : E → Finset ℕ)
      (s : E → ℕ) (B : Finset (V × ℕ)), Least g L s B k := by
  have h := fromTarget bad
  let k := Nat.find h
  have d : ¬AtDegree k := Nat.find_spec h
  have b := getBudget d
  let n := Nat.find b
  have z : HasBudget k n := Nat.find_spec b
  have a := getSize z
  obtain ⟨V,E,inst,g,L,s,B,H,bn,em⟩ := Nat.find_spec a
  refine ⟨k,V,E,inst,g,L,s,B,H,?_,?_,?_⟩
  · intro i hi
    exact not_not.mp (Nat.find_min h hi)
  · intro i hi
    exact Nat.find_min b (hi.trans_eq bn)
  · intro i hi
    rw [bn]
    exact Nat.find_min a (hi.trans_eq em)

theorem Least.instanceOf (D : Least g L s B k) : Instance g L k :=
  ⟨⟨s,D.rows,D.bound⟩,D.size,D.bad⟩

theorem Least.big (D : Least g L s B k) : 3 ≤ k := by
  by_contra! h
  exact D.bad (smallDegree k (by omega) V E g D.loop s D.rows D.bound L D.size)

theorem Least.unsplit (D : Least g L s B k) : ¬Split k L :=
  fun split => D.bad (useSplit D.lower D.loop D.rows D.bound D.size split)

theorem Least.allGroups (D : Least g L s B k) : Each g L :=
  compare D.loop D.rows D.bound D.size D.bad D.limited D.cov D.marks

theorem Least.delete (D : Least g L s B k) (e : E) : ∃ c, Near g L e c := by
  let T : Finset E := univ.erase e
  let g' (i : ↥T) := g i
  let L' (i : ↥T) := L i
  let s' (i : ↥T) := s i
  have fewer : Fintype.card ↥T < Fintype.card E := by
    rw [Fintype.card_coe,← card_univ]
    exact card_erase_lt_of_mem (mem_univ _)
  have sol : Sol g' L' := by
    by_contra no
    apply D.edges _ fewer
    refine ⟨V,↥T,inferInstance,g',L',s',B,⟨fun i => D.loop i,?_,fun i => D.bound i,
      fun i => D.size i,no,?_,?_⟩,rfl,rfl⟩
    · intro i j a
      exact D.rows i j ⟨fun h => a.1 (Subtype.ext h),a.2⟩
    · intro u
      refine le_trans (card_le_card ?_) (D.limited u)
      intro x hx
      obtain ⟨i,ui,xi⟩ := memPal.mp hx
      exact memPal.mpr ⟨i.val,ui,xi⟩
    · intro u i j ui uj diff
      exact D.cov u i j ui uj diff
  obtain ⟨c,hc,fit⟩ := sol
  let d (i) := if hi : i ∈ T then c ⟨i,hi⟩ else 0
  have eq (i) (hi : i ∈ T) : d i = c ⟨i,hi⟩ := dite_eq_left hi
  refine ⟨d,?_,?_⟩
  · intro i hi
    rw [eq i hi]
    exact fit _
  intro i hi j hj a
  rw [eq i hi,eq j hj]
  exact hc _ _ ⟨fun h => a.1 (congrArg Subtype.val h),a.2⟩

theorem Least.sharedExit (D : Least g L s B k) (u : V) (e f : E)
    (ue : u ∈ g e) (uf : u ∈ g f) (diff : L e ≠ L f) :
    ∃ i j c t d, Transfer g L u (L e) c i j ∧ Travel g L i c t d ∧
      Travel g L j c t d ∧ Near g L t d ∧ 3 ≤ (moves g L t d).card := by
  obtain ⟨i,j,c,tr⟩ := D.allGroups u e f ue uf diff
  obtain ⟨t,d,a,b,p,q⟩ := tr.common D.instanceOf
  exact ⟨i,j,c,t,d,tr,a,b,p,q⟩

theorem Least.notRigid (D : Least g L s B k) : ¬Rigid g L := by
  obtain ⟨e,f,⟨_,u,ue,uf⟩,diff⟩ := D.instanceOf.mixed
  obtain ⟨_,_,_,i,d,_,_,_,h,hi⟩ := D.sharedExit u e f ue uf diff
  intro all
  have := all i d h
  omega

theorem simultaneous (bad : ¬ Target) :
    ∃ (k : ℕ) (V E : Type) (_ : Fintype E) (g : E → Sym2 V) (L : E → Finset ℕ),
      3 ≤ k ∧ (∀ i < k, AtDegree i) ∧ (∀ i, ¬(g i).IsDiag) ∧ Instance g L k ∧
      Limited g L k ∧ ¬Split k L ∧ (∀ e, ∃ c, Near g L e c) ∧ Each g L ∧ ¬Rigid g L := by
  obtain ⟨k,V,E,inst,g,L,s,B,D⟩ := pick bad
  exact ⟨k,V,E,inst,g,L,D.big,D.lower,D.loop,D.instanceOf,D.limited,D.unsplit,
    D.delete,D.allGroups,D.notRigid⟩

#print axioms pick
#print axioms Least.delete
#print axioms Least.sharedExit
#print axioms Least.notRigid
#print axioms simultaneous

end
end LECC.Hole.Junction
