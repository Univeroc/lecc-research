import LECC_HOLE_WIDE

/-! # A local witness defeating the static screen

The matching in the obstruction need not be the full original row.
A single row edge covered by different non-admitting neighbours suffices.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s c d p q : E → ℕ} {B : Finset (V × ℕ)} {k a b r : ℕ}
  {A R S T U W X F : Finset E} {i j e f z : E}

structure CoveredAt (g : E → Sym2 V) (L M : E → Finset ℕ)
    (a : ℕ) (e : E) (pick : ℕ → E) : Prop where
  miss : a ∉ L e
  atEdge : ∀ b ∈ L e, Adj g e (pick b) ∧ a ∉ L (pick b) ∧
      b ∈ L (pick b) ∧ b ∈ M (pick b)
  sep : Set.InjOn pick ↑(L e)

variable {pick : ℕ → E}

theorem CoveredAt.profile (H : CoveredAt g L M a e pick) (es : e ∈ S) :
    Profile g L a S {e} {e} := by
  refine ⟨singleton_nonempty _,singleton_subset_iff.mpr es,Subset.rfl,?_,?_,?_⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨fun _ => H.miss,fun _ => mem_singleton_self _⟩
  · intro i hi j hj adj
    exact adj.1 ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)
  intro i hi X sub
  have h : i = e := mem_singleton.mp hi
  subst i
  have inc : X.image pick ⊆ refuse g L e a X := by
    intro j hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    obtain ⟨adj,na,bl,_⟩ := H.atEdge b (sub hb)
    exact mem_filter.mpr ⟨nbrMem.mpr ⟨mem_univ _,adj⟩,na,b,hb,bl⟩
  have le := card_le_card inc
  rw [card_image_of_injOn (fun _ hx _ hy => H.sep (sub hx) (sub hy))] at le
  exact le.trans (Nat.le_add_right ..)

theorem CoveredAt.cut (H : CoveredAt g L M a e pick) :
    Cut g L M a {e} {e} := by
  intro D valid W sub
  let m (x : E × ℕ) := (x.1,pick x.2)
  have inj : Set.InjOn m ↑D := by
    intro x hx y hy eq
    have bl (x : E × ℕ) (h : x ∈ D) : x.2 ∈ L e := by
      have := (valid x h).2
      rwa [mem_singleton.mp (valid x h).1] at this
    have l : x.1 = y.1 := congrArg (fun t : E × E => t.1) eq
    have r : pick x.2 = pick y.2 := congrArg (fun t : E × E => t.2) eq
    exact Prod.ext l (H.sep (bl x hx) (bl y hy) r)
  have inc : D.image m ⊆ denied g L M a D := by
    intro j hj
    obtain ⟨⟨i,b⟩,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨h,bl⟩ := valid _ hi
    obtain rfl : i = e := mem_singleton.mp h
    obtain ⟨adj,na,bl,bm⟩ := H.atEdge b bl
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image.mpr ⟨_,hi,rfl⟩,mem_univ _⟩,
      adj,na,b,bl,bm,hi⟩
  have le := card_le_card inc
  rw [card_image_of_injOn inj] at le
  exact (le.trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)

theorem CoveredAt.survives (H : CoveredAt g L M a e pick) (es : e ∈ S) :
    DeepScreen g L M a S {e} {e} := by
  have info (b i) (hi : i ∈ wants L a b {e}) : i = e ∧ b ∈ L e := by
    obtain ⟨t,_,h⟩ := memWants.mp hi
    obtain rfl := mem_singleton.mp t
    exact ⟨rfl,h⟩
  refine ⟨⟨H.profile es,H.cut⟩,fun b _ => pick b,?_,?_,?_,?_⟩
  · intro b
    refine ⟨?_,?_,?_⟩
    · intro i hi
      obtain ⟨rfl,bi⟩ := info b i hi
      obtain ⟨adj,_,bj,_⟩ := H.atEdge b bi
      exact ⟨adj,fun t => adj.1 (mem_singleton.mp t).symm,bj⟩
    · intro i hi f hf _ _
      exact (info _ _ hi).1.trans (info _ _ hf).1.symm
    rintro W sub ⟨i,h⟩
    have hi := (mem_inter.mp h).1
    exact ⟨i,hi,.inl (H.atEdge b (info _ _ (sub hi)).2).2.1⟩
  · intro b i hi y f hf eq
    exact H.sep (info _ _ hi).2 (info _ _ hf).2 eq
  · intro b i hi f hf adj
    exact adj.1 rfl
  intro b i hi _
  exact (H.atEdge b (info _ _ hi).2).2.2.2

#print axioms CoveredAt.survives

end
end LECC.Hole.Junction
