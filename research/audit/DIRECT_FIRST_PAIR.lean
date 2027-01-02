import DIRECT_HALL_FINISH
namespace LECC.TwinLayout
open General TwinJoin Finset
open scoped Classical
variable {V E : Type} (g : E → Sym2 V) (L : E → Finset ℕ) (P : E → Prop)
def Clash (f h : E) (a b : ℕ) : Prop :=
  P f ∧ P h ∧ f ≠ h ∧ a ∈ L f ∧ b ∈ L h ∧ a ≠ b ∧
  ∃ x : Rest P, Adj g x.val f ∧ Adj g x.val h ∧ a ∈ L x.val ∧ b ∈ L x.val

theorem firstPair (c : E → ℕ) (hp : PrefixOK g L P c)
    (size : ∀ x : Rest P, 3 ≤ (L x.val).card)
    (x : Rest P) (small : (D g L P c x).card < 2) :
    ∃ f h, Clash g L P f h (c f) (c h) := by
  let B := L x.val \ D g L P c x
  have big : 1 < B.card := by
    have le : (L x.val).card - (D g L P c x).card ≤ B.card := Nat.sub_le_iff_le_add.mpr (card_le_card_sdiff_add_card)
    have := size x
    omega
  have hit (a : ℕ) (ha : a ∈ B) : a ∈ L x.val ∧ ∃ f, P f ∧ Adj g x.val f ∧ a = c f := by
    obtain ⟨m,n⟩ := mem_sdiff.mp ha
    refine ⟨m,?_⟩
    by_contra! bad
    exact n (mem_filter.mpr ⟨m,bad⟩)
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp big
  obtain ⟨ma,f,pf,af,rfl⟩ := hit a ha
  obtain ⟨mb,h,ph,ah,rfl⟩ := hit b hb
  exact ⟨f,h,pf,ph,fun e => ne (congrArg c e),hp.1 f pf,hp.1 h ph,ne,x,af,ah,ma,mb⟩
#print axioms firstPair
theorem chainPair (c : E → ℕ) (hp : PrefixOK g L P c)
    (size : ∀ x : Rest P, 3 ≤ (L x.val).card)
    (Q : E → Prop) (b : E → ℕ) (chain : Forced g L P c Q b)
    (x : Rest Q) (empty : ¬ (D g L Q b x).Nonempty) :
    ∃ f h, Clash g L P f h (c f) (c h) := by
  cases chain with
  | stop =>
    apply firstPair g L P c hp size x
    rw [not_nonempty_iff_eq_empty.mp empty]
    simp
  | @push _ _ _ _ e a un only rest =>
    apply firstPair g L P c hp size ⟨e,un⟩
    change (residual g L P c e).card < 2
    rw [only]
    simp
#print axioms chainPair
end LECC.TwinLayout
