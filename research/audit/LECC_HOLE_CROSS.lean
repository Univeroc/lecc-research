import LECC_HOLE_COLLISION
import LocalStar

/-!
# A strict comparison at every mixed vertex, and a common reachable state

Erase either member of the unique conflict. The resulting two starting
points communicate by one slide, with the same total function representing
both. They reach the same state having at least three possible slides.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L : E → Finset ℕ}
  {s c d : E → ℕ} {u : V} {P : Finset ℕ} {e f i j : E} {k n : ℕ}

theorem Transfer.different (T : Transfer g L u P c e f) : L e ≠ L f :=
  fun h => T.clash.2.2.2.1 (h.symm.trans T.clash.2.2.1)

theorem Transfer.adj (T : Transfer g L u P c e f) : Adj g e f :=
  ⟨fun h => T.different (congrArg L h),u,T.clash.1,T.clash.2.1⟩

theorem Transfer.near (T : Transfer g L u P c e f) : Near g L e c := by
  refine ⟨fun i _ => T.table i,?_⟩
  intro i hi j hj a eq
  rcases T.only i j a eq with h | h
  · exact (mem_erase.mp hi).1 h.1
  · exact (mem_erase.mp hj).1 h.2

theorem Transfer.direct (T : Transfer g L u P c e f) : c f ∈ moves g L e c := by
  have eq := T.clash.2.2.2.2
  refine mem_filter.mpr ⟨eq ▸ T.table e,card_eq_one.mpr ⟨f,?_⟩⟩
  ext i
  rw [blockerMem,mem_singleton]
  constructor
  · rintro ⟨a,h⟩
    rcases T.only e i a (eq.trans h.symm) with both | both
    · exact both.2
    · exact False.elim (T.adj.1 both.1)
  · rintro rfl
    exact ⟨T.adj,rfl⟩

theorem Transfer.across (T : Transfer g L u P c e f) :
    Travel g L e c f c ∧ Travel g L f c e c := by
  have eq := T.clash.2.2.2.2
  have x : Function.update c e (c f) = c := by rw [← eq]; simp
  have y : Function.update c f (c e) = c := by rw [eq]; simp
  have hm := slideBack T.near T.adj
  rw [x,← eq] at hm
  have go : Travel g L e c f (Function.update c e (c f)) := .step .start T.adj T.direct
  have back : Travel g L f c e (Function.update c f (c e)) := .step .start (flip T.adj) hm
  rw [x] at go
  rw [y] at back
  exact ⟨go,back⟩

theorem prepend (p : Travel g L e c f d) {b : E → ℕ}
    (q : Travel g L f d i b) : Travel g L e c i b := by
  induction q with
  | start => exact p
  | step _ a h ih => exact .step ih a h

theorem Transfer.common (T : Transfer g L u P c e f) (H : Instance g L k) :
    ∃ i d, Travel g L e c i d ∧ Travel g L f c i d ∧ Near g L i d ∧
      3 ≤ (moves g L i d).card := by
  by_contra fail
  have K : Locked g L e c := by
    refine ⟨T.near,?_⟩
    intro i d r
    by_contra! lt
    exact fail ⟨i,d,r,prepend T.across.2 r,r.near T.near,lt⟩
  exact T.different (K.allAgree H (regionMem.mpr ⟨c,T.across.1⟩))

theorem Transfer.immediate (T : Transfer g L u P c e f) (H : Instance g L k)
    (little : (L e ∩ L f).card + 1 < k) :
    3 ≤ (moves g L e c).card ∨ 3 ≤ (moves g L f c).card := by
  by_contra! small
  have he : (moves g L e c).card ≤ 2 := by omega
  have hf : (moves g L f c).card ≤ 2 := by omega
  have other := T.across.1.near T.near
  have rimF := H.rimSub other hf T.clash.2.1
  have sub : rim g e c u ⊆ L e ∩ L f := by
    intro x hx
    refine mem_inter.mpr ⟨H.rimSub T.near he T.clash.1 hx,?_⟩
    obtain ⟨i,ni,ui,rfl⟩ := rimMem.mp hx
    by_cases h : i = f
    · exact h.symm ▸ T.table f
    exact rimF (rimMem.mpr ⟨i,h,ui,rfl⟩)
  obtain ⟨x,hx,nx⟩ := H.gap T.clash.1 c
  have le := card_le_card sub
  rw [H.rimEq T.near he T.clash.1 hx nx,card_erase_of_mem hx,H.size] at le
  omega

open LECC.LocalStar

def Limited (g : E → Sym2 V) (L : E → Finset ℕ) (k : ℕ) : Prop :=
  ∀ v, (pal g L v).card ≤ cap k

theorem preserved (h : Limited g L k) (size : P.card = k) (s : E → ℕ) (u : V)
    (X : Finset ℕ) : Limited (net g L s u P X) (labels L P X) k := by
  rintro (v | b)
  · refine le_trans (card_le_card ?_) (h v)
    intro x hx
    obtain ⟨a,va,xa⟩ := memPal.mp hx
    obtain ⟨i,vi,hi,_⟩ := atOld va
    exact memPal.mpr ⟨i,vi,hi.symm ▸ xa⟩
  · have small : P.card ≤ cap k := by unfold cap; omega
    refine le_trans (card_le_card ?_) small
    intro x hx
    obtain ⟨a,va,xa⟩ := memPal.mp hx
    exact (atFresh va) ▸ xa

def HasBudget (k n : ℕ) : Prop :=
  ∃ (V E : Type) (_ : Fintype E) (g : E → Sym2 V) (L : E → Finset ℕ)
      (s : E → ℕ) (B : Finset (V × ℕ)),
    (∀ i, ¬(g i).IsDiag) ∧ Proper g s ∧ (∀ i, s i < k) ∧
    (∀ i, (L i).card = k) ∧ ¬Sol g L ∧ Limited g L k ∧ Covers g L s B ∧ B.card = n

def Each (g : E → Sym2 V) (L : E → Finset ℕ) : Prop :=
  ∀ u e f, u ∈ g e → u ∈ g f → L e ≠ L f →
    ∃ i j c, Transfer g L u (L e) c i j

theorem compare (loop : ∀ i, ¬(g i).IsDiag) (ok : Proper g s)
    (bd : ∀ i, s i < k) (size : ∀ i, (L i).card = k) (bad : ¬ Sol g L)
    (h : Limited g L k) {B : Finset (V × ℕ)} (cov : Covers g L s B)
    (small : ∀ m < B.card, ¬HasBudget k m) : Each g L := by
  intro u e f ue uf diff
  let X := rest s k e
  let g' := net g L s u (L e) X
  let L' := labels L (L e) X
  have smallX : (L e).card = X.card + 1 := by
    have mem : s e ∈ range k := mem_range.mpr (bd e)
    dsimp [X,rest]
    rw [card_erase_of_mem mem,card_range,size]
    have := bd e
    omega
  have sol : Sol g' L' := by
    by_contra no
    obtain ⟨D,lt,hD⟩ := fewer cov ok ue uf diff k
    apply small D.card lt
    refine ⟨V ⊕ Bool,E ⊕ ↥X,inferInstance,g',L',row s X,D,noLoops loop,
      ordinary ok,?_,?_,no,preserved h (size e) s u X,hD,rfl⟩
    · rintro (i | r)
      · exact bd i
      · exact mem_range.mp (mem_erase.mp r.property).2
    · rintro (i | r)
      · exact size i
      · exact size e
  obtain ⟨y,hy,fit⟩ := sol
  obtain ⟨i,j,t⟩ := project bad smallX hy fit
  exact ⟨i,j,first y,t⟩

#print axioms Transfer.common
#print axioms Transfer.immediate
#print axioms compare

end
end LECC.Hole.Junction
