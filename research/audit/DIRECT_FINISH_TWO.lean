import DIRECT_TWIN_LAYOUT
namespace LECC.TwinLayout
open General TwinArc TwinJoin Arc
theorem finishTwoKeep {V E : Type} [Fintype E] (g : E → Sym2 V) (L : E → Finset ℕ)
    (P : E → Prop) (c : E → ℕ) (hp : PrefixOK g L P c)
    (d : Rest P → Bool) (color : ∀ a b : Rest P, Adj g a.val b.val → d a ≠ d b)
    (size : ∀ x : Rest P, 2 ≤ (D g L P c x).card) :
    ∃ w, Proper g w ∧ (∀ e, w e ∈ L e) ∧ ∀ e, P e → w e = c e := by
  obtain ⟨I,_,B,⟨l⟩,parity,first,others⟩ := fromTwoTables g L P c d color
  have wide (x : Rest P) : Wide (D g L P c x).toList := by
    intro a
    have hn : ¬ D g L P c x ⊆ ({a} : Finset ℕ) := by
      intro h
      have le := Finset.card_le_card h
      rw [Finset.card_singleton] at le
      exact (by omega : ¬ 2 ≤ 1) ((size x).trans le)
    obtain ⟨b,hb,ne⟩ := Finset.not_subset.mp hn
    exact ⟨b,Finset.mem_toList.mpr hb,by simpa using ne⟩
  refine (exactExtension g L P c).mpr ⟨hp,?_⟩
  apply tail l
  intro i
  obtain ⟨x,hx⟩ := first i
  have ha : Wide (B i).A := hx.symm ▸ wide x
  have ht : ∀ S ∈ (B i).T, Wide S := by
    intro S h
    obtain ⟨y,rfl⟩ := others i S h
    exact wide y
  by_cases h : (B i).ring
  · have he := parity i h
    obtain ⟨⟨a,w⟩,m,v,n⟩ := evenBuild _ _ ha ht (by omega)
    exact ⟨a,m,w,v,fun _ => n⟩
  · obtain ⟨a,m,_⟩ := ha 0
    obtain ⟨b,u,w,v⟩ := (exactPath _ _).mp (continueWide _ _ ⟨a,m⟩ ht)
    exact ⟨b,u,w,v,fun r => (h r).elim⟩
#print axioms finishTwoKeep
theorem finishTwo {V E : Type} [Fintype E] (g : E → Sym2 V) (L : E → Finset ℕ)
    (P : E → Prop) (c : E → ℕ) (hp : PrefixOK g L P c)
    (d : Rest P → Bool) (color : ∀ a b : Rest P, Adj g a.val b.val → d a ≠ d b)
    (size : ∀ x : Rest P, 2 ≤ (D g L P c x).card) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e := by
  obtain ⟨w,hw,fit,_⟩ := finishTwoKeep g L P c hp d color size
  exact ⟨w,hw,fit⟩
#print axioms finishTwo
end LECC.TwinLayout
namespace LECC.TwinLayout
open General TwinJoin
theorem twoList {V E : Type} [Fintype E] (g : E → Sym2 V) (L : E → Finset ℕ)
    (d : E → Bool) (proper : ∀ e f, Adj g e f → d e ≠ d f)
    (size : ∀ e, 2 ≤ (L e).card) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e := by
  apply finishTwo g L (fun _ => False) (fun _ => 0) (by simp [PrefixOK])
    (fun x => d x.val) (fun x y => proper _ _)
  intro x
  simpa [D,residual] using size x.val
#print axioms twoList
end LECC.TwinLayout
namespace LECC.TwinLayout
open General TwinJoin
open scoped Classical
variable {V E : Type} (g : E → Sym2 V) (L : E → Finset ℕ)
    (P : E → Prop) (c : E → ℕ)
def Extends (w : E → ℕ) := Proper g w ∧ (∀ e, w e ∈ L e) ∧ ∀ e, P e → w e = c e

theorem forcedStep (e : E) (a : ℕ) (un : ¬ P e)
    (only : residual g L P c e = {a}) (w : E → ℕ) :
    Extends g L P c w ↔ Extends g L (fun f => P f ∨ f = e)
      (fun f => if f = e then a else c f) w := by
  constructor
  · rintro ⟨pr,fit,agree⟩
    have mem : w e ∈ residual g L P c e := by
      refine Finset.mem_filter.mpr ⟨fit e,?_⟩
      intro f h adj
      rw [← agree f h]
      exact pr e f adj
    rw [only,Finset.mem_singleton] at mem
    refine ⟨pr,fit,?_⟩
    intro f h
    by_cases he : f = e
    · subst f
      simpa using mem
    · simpa [he] using agree f (h.resolve_right he)
  · rintro ⟨pr,fit,agree⟩
    refine ⟨pr,fit,?_⟩
    intro f h
    have he : f ≠ e := fun eq => un (eq ▸ h)
    simpa [he] using agree f (.inl h)
#print axioms forcedStep
end LECC.TwinLayout
namespace LECC.TwinLayout
open General TwinJoin
open scoped Classical
variable {V E : Type} (g : E → Sym2 V) (L : E → Finset ℕ)
inductive Forced : (E → Prop) → (E → ℕ) → (E → Prop) → (E → ℕ) → Prop where
  | stop P c : Forced P c P c
  | push {P c Q b e a} (un : ¬ P e) (only : residual g L P c e = {a})
      (rest : Forced (fun f => P f ∨ f = e) (fun f => if f = e then a else c f) Q b) :
      Forced P c Q b

theorem chainEq {P c Q b} (h : Forced g L P c Q b) (w : E → ℕ) :
    Extends g L P c w ↔ Extends g L Q b w := by
  induction h with
  | stop => exact Iff.rfl
  | push un only _ ih => exact (forcedStep g L _ _ _ _ un only w).trans ih

theorem forcedFinish [Fintype E] {P c Q b} (h : Forced g L P c Q b)
    (hp : PrefixOK g L Q b) (d : Rest Q → Bool)
    (color : ∀ x y : Rest Q, Adj g x.val y.val → d x ≠ d y)
    (size : ∀ x : Rest Q, 2 ≤ (D g L Q b x).card) :
    ∃ w, Extends g L P c w := by
  obtain ⟨w,hw⟩ := finishTwoKeep g L Q b hp d color size
  exact ⟨w,(chainEq g L h w).mpr hw⟩
#print axioms chainEq
#print axioms forcedFinish
end LECC.TwinLayout
namespace LECC.TwinLayout
open General TwinJoin
open scoped Classical
theorem terminalExact {V E : Type} [Fintype E] (g : E → Sym2 V) (L : E → Finset ℕ)
    {P c Q b} (h : Forced g L P c Q b)
    (hp : PrefixOK g L Q b) (d : Rest Q → Bool)
    (color : ∀ x y : Rest Q, Adj g x.val y.val → d x ≠ d y)
    (stop : ∀ x : Rest Q, (D g L Q b x).card ≠ 1) :
    (∃ w, Extends g L P c w) ↔ ∀ x : Rest Q, (D g L Q b x).Nonempty := by
  constructor
  · rintro ⟨w,hw⟩ x
    obtain ⟨_,u,hu⟩ := (exactExtension g L Q b).mp ⟨w,(chainEq g L h w).mp hw⟩
    exact ⟨u x,hu.2 x⟩
  · intro nonempty
    apply forcedFinish g L h hp d color
    intro x
    have pos := Finset.card_pos.mpr (nonempty x)
    have ne := stop x
    omega
#print axioms terminalExact
end LECC.TwinLayout


