import DIRECT_TWIN_ARC
namespace LECC.TwinArc
open General Arc TwinJoin
open scoped Classical
variable {V E I : Type} {g : E → Sym2 V} {L : E → Finset ℕ} {P : E → Prop}
    {c : E → ℕ} {B : I → Block}

theorem wideFinish (l : Layout g L P c B) (hp : PrefixOK g L P c)
    (ha : ∀ i, Wide (B i).A) (ht : ∀ i, ∀ S ∈ (B i).T, Wide S)
    (he : ∀ i, (B i).ring → (B i).T.length % 2 = 1) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e := by
  apply complete g L P c hp
  apply tail l
  intro i
  by_cases h : (B i).ring
  · obtain ⟨⟨a,w⟩,m,v,n⟩ := evenBuild _ _ (ha i) (ht i) (he i h)
    exact ⟨a,m,w,v,fun _ => n⟩
  · obtain ⟨x,hx,_⟩ := ha i 0
    obtain ⟨a,m,w,v⟩ := (exactPath _ _).mp (continueWide _ _ ⟨x,hx⟩ (ht i))
    exact ⟨a,m,w,v,fun r => (h r).elim⟩

theorem matchFinish (hp : PrefixOK g L P c)
    (hm : ∀ e f, ¬ P e → ¬ P f → ¬ Adj g e f)
    (loss : ∀ e, ¬ P e → ∃ D : Finset ℕ, D.card < (L e).card ∧
      ∀ f, P f → Adj g e f → c f ∈ L e → c f ∈ D) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e := by
  have pick : ∀ e : {e // ¬ P e}, ∃ a, a ∈ residual g L P c e.val := by
    intro e
    obtain ⟨D,lt,cover⟩ := loss e.val e.property
    have hn : ¬ L e.val ⊆ D := fun h => (not_le_of_gt lt) (Finset.card_le_card h)
    obtain ⟨a,ha,hd⟩ := Finset.not_subset.mp hn
    refine ⟨a,Finset.mem_filter.mpr ⟨ha,?_⟩⟩
    intro f pf adj eq
    subst a
    exact hd (cover f pf adj ha)
  choose d fit using pick
  apply complete g L P c hp
  exact ⟨d,fun e f h => (hm _ _ e.property f.property ((tailAdj g P e f).mp h)).elim,fit⟩
#print axioms wideFinish
#print axioms matchFinish
end LECC.TwinArc

