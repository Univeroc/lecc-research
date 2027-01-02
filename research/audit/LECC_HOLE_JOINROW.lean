import LECC_HOLE_JOIN

/-! # A proper three-colouring uses three different ordinary rows across the cut -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

open LECC.General
variable {V E U W D I : Type} {l : E → U} {r : E → V} {g : D → Sym2 W} {o : I → W}
  {c s : E → ℕ} {x y : I → ℕ} {w : I → U} {P : U → Finset ℕ} {u : U}
  {a p q : ℕ} {G : Finset E}


theorem rowUses (z : Shape l r G) (hr : Safe r G s)
    (bd : ∀ e ∈ G, s e < 3) (ha : a < 3) :
    (G.filter fun e => s e = a).image r = G.image r := by
  apply Subset.antisymm (image_mono r (filter_subset ..))
  intro v hv
  have all : (pile r G v).image s = range 3 := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨e,he,rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (bd e (atPile.mp he).1)
    have inj : Set.InjOn s ↑(pile r G v) := by
      intro i hi j hj eq
      obtain ⟨gi,iv⟩ := atPile.mp hi
      obtain ⟨gj,jv⟩ := atPile.mp hj
      exact hr gi gj (iv.trans jv.symm) eq
    rw [card_range,card_image_of_injOn inj,z.right _ hv]
  obtain ⟨e,he,sa⟩ := mem_image.mp (all.symm ▸ mem_range.mpr ha : a ∈ (pile r G v).image s)
  obtain ⟨ge,ev⟩ := atPile.mp he
  exact mem_image.mpr ⟨e,mem_filter.mpr ⟨ge,sa⟩,ev⟩

theorem rowSingle (z : Shape l r G) (hl : Safe l G s) (hr : Safe r G s)
    (bd : ∀ e ∈ G, s e < 3) (ha : a < 3) :
    (G.image l \ (G.filter fun e => s e = a).image l).card ≤ 1 := by
  let F := G.filter fun e => s e = a
  have sub : F ⊆ G := filter_subset ..
  have inj : Set.InjOn l ↑F := by
    intro i hi j hj eq
    exact hl (sub hi) (sub hj) eq ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have lower : (G.image r).card ≤ F.card := by
    rw [← rowUses z hr bd ha]
    exact card_image_le
  have ct := card_sdiff_add_card_eq_card (image_mono l sub)
  rw [card_image_of_injOn inj,z.sizes.2.2] at ct
  change (G.image l \ F.image l).card ≤ 1
  omega

theorem rows [Fintype E] (z : Shape l r univ)
    (h : LECC.Ports.Fits (bip l r) (boundary w) x s)
    (wt : ∀ i, w i ∈ tips l univ) (inj : Function.Injective w)
    (bd : ∀ e, s e < 3) (bx : ∀ i, x i < 3) : Function.Injective x := by
  intro i j eq
  obtain ⟨hl,hr⟩ := bipProper.mp h.1
  have small := rowSingle z hl hr (fun _ _ => bd _) (bx i)
  have marked (k) (ik : x i = x k) :
      w k ∈ univ.image l \ (univ.filter fun e => s e = x i).image l := by
    refine mem_sdiff.mpr ⟨(tipMem.mp (wt k)).1,?_⟩
    intro m
    obtain ⟨e,he,ew⟩ := mem_image.mp m
    exact h.2.2 k e (by simp [boundary,bip,ew]) (ik.symm.trans (mem_filter.mp he).2.symm)
  exact inj (card_le_one.mp small _ (marked i rfl) _ (marked j eq))

#print axioms rows

end
end LECC.Splice

