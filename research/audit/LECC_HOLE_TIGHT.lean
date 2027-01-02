import LECC_HOLE_LEAST
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod

/-!
# Choosing lists on the very same marked counterexample

The primary comparison counts ordered adjacent differences. The
tie-breaker orders genuine colour names by their natural values.
The colour domain need not be bounded beforehand.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

def pairs (g : E → Sym2 V) : Finset (E × E) :=
  univ.filter fun p => Adj g p.1 p.2

theorem memPairs : (i,j) ∈ pairs g ↔ Adj g i j := by simp [pairs]

def distance (g : E → Sym2 V) (L : E → Finset ℕ) :=
  ∑ p ∈ pairs g, (L p.1 \ L p.2).card

def weight (L : E → Finset ℕ) := ∑ i, ∑ t ∈ L i, t

structure Tight (g : E → Sym2 V) (L : E → Finset ℕ) (s : E → ℕ)
    (B : Finset (V × ℕ)) (k : ℕ) : Prop extends Least g L s B k where
  localMin : ∀ M, Candidate g M s B k → distance g L ≤ distance g M
  names : ∀ M, Candidate g M s B k → distance g M ≤ distance g L →
    weight L ≤ weight M

theorem Least.refineLists (D : Least g L s B k) :
    ∃ M, Tight g M s B k := by
  have h : ∃ n, ∃ M, Candidate g M s B k ∧ distance g M = n :=
    ⟨_,L,D.toCandidate,rfl⟩
  let n := Nat.find h
  obtain ⟨A,ha,na⟩ := Nat.find_spec h
  have lmin (M) (hm : Candidate g M s B k) : n ≤ distance g M :=
    Nat.find_min' h ⟨M,hm,rfl⟩
  have z : ∃ m, ∃ M, Candidate g M s B k ∧ distance g M = n ∧ weight M = m :=
    ⟨_,A,ha,na,rfl⟩
  obtain ⟨M,hm,dm,wm⟩ := Nat.find_spec z
  refine ⟨M,⟨hm,D.lower,D.marks,D.edges⟩,?_,?_⟩
  · intro N hn
    rw [dm]
    exact lmin N hn
  · intro N hn dn
    rw [wm]
    exact Nat.find_min' z ⟨N,hn,le_antisymm (dn.trans_eq dm) (lmin N hn),rfl⟩

theorem selectTight (bad : ¬Target) :
    ∃ (k : ℕ) (V E : Type) (_ : Fintype E) (g : E → Sym2 V) (L : E → Finset ℕ)
      (s : E → ℕ) (B : Finset (V × ℕ)), Tight g L s B k := by
  obtain ⟨k,V,E,inst,g,L,s,B,D⟩ := pick bad
  obtain ⟨M,h⟩ := D.refineLists
  exact ⟨k,V,E,inst,g,M,s,B,h⟩

def Closer (g : E → Sym2 V) (L M : E → Finset ℕ) : Prop :=
  ∀ i j, Adj g i j → (M i \ M j).card ≤ (L i \ L j).card

def Merge (g : E → Sym2 V) (L M : E → Finset ℕ) : Prop :=
  ∃ i j, Adj g i j ∧ (M i \ M j).card < (L i \ L j).card

theorem Closer.distance_le (H : Closer g L M) : distance g M ≤ distance g L := by
  exact sum_le_sum fun ⟨i,j⟩ h => H i j (memPairs.mp h)

theorem Closer.distance_lt (H : Closer g L M) (h : Merge g L M) :
    distance g M < distance g L := by
  obtain ⟨i,j,ij,lt⟩ := h
  exact sum_lt_sum (fun ⟨x,y⟩ p => H x y (memPairs.mp p))
    ⟨(i,j),memPairs.mpr ij,lt⟩

omit [Fintype E] in
theorem Closer.covers (H : Closer g L M) (cov : Covers g L s B) :
    Covers g M s B := by
  intro u i j ui uj diff
  have ij : Adj g i j := ⟨fun eq => diff (congrArg M eq),u,ui,uj⟩
  refine cov u i j ui uj ?_
  intro eq
  have e := H i j ij
  have f := H j i (flip ij)
  simp only [eq,sdiff_self,bot_eq_empty,card_empty,Nat.le_zero,card_eq_zero,
    sdiff_eq_empty_iff_subset] at e f
  exact diff (Subset.antisymm e f)

theorem Tight.compareLists (D : Tight g L s B k) (h : Closer g L M)
    (size : ∀ i, (M i).card = k) (lim : Limited g M k)
    (gain : Merge g L M ∨ weight M < weight L) : Sol g M := by
  by_contra no
  have hm : Candidate g M s B k :=
    ⟨D.loop,D.rows,D.bound,size,no,lim,h.covers D.cov⟩
  rcases gain with z | z
  · exact (D.localMin _ hm).not_gt (h.distance_lt z)
  · exact (D.names _ hm h.distance_le).not_gt z

#print axioms selectTight
#print axioms Tight.compareLists

end
end LECC.Hole.Junction
