import DIRECT_PATH_PIVOT
namespace LECC.JointPivot
open Finset
open scoped Classical
theorem splice (p : Steps) (a b c d u v : ℕ)
    (h : reach p a b) (m : free p c d) (t : reach p u v) :
    reach p c b ∨ reach p u d := by
  induction p generalizing a b c d u v with
  | nil => simp [free] at m
  | cons e p ih =>
    obtain ⟨s,D⟩ := e
    obtain ⟨x,hx,ex,rx⟩ := h
    obtain ⟨y,hy,ey,ry⟩ := t
    rcases m with ⟨z,hz,out,r⟩|⟨mc,r⟩
    · rcases out with o|o
      · exact .inl ⟨x,hx,.inr (.inl o),rx⟩
      · exact .inr ⟨z,hz,.inr (.inr o),r⟩
    · rcases ih x b c d y v rx r ry with l|q
      · exact .inl ⟨c,mc,.inl rfl,l⟩
      · exact .inr ⟨y,hy,ey,q⟩
def Full (p : Steps) (W : Finset ℕ) :=
  ∃ f : ℕ → ℕ, Set.InjOn f W ∧ (∀ x ∈ W, f x ∈ W ∧ reach p x (f x)) ∧
    ∀ x ∈ W, ∃ a ∈ W, reach p a x
theorem half (p : Steps) (W : Finset ℕ) (h : Full p W) :
    W.card ≤ 2 * (W.filter fun x => reach p x x).card := by
  obtain ⟨f,inj,go,back⟩ := h
  let G := W.filter fun x => reach p x x
  have sub : (W \ G).image f ⊆ G := by
    intro y hy
    obtain ⟨x,m,rfl⟩ := mem_image.mp hy
    obtain ⟨wx,n⟩ := mem_sdiff.mp m
    have bad : ¬ reach p x x := fun r => n (mem_filter.mpr ⟨wx,r⟩)
    obtain ⟨w,r⟩ := go x wx
    obtain ⟨a,_,s⟩ := back x wx
    have ne : x ≠ f x := fun e => bad (by rw [← e] at r; exact r)
    exact mem_filter.mpr ⟨w,(splice p a x x (f x) (f x) (f (f x)) s
      (offFree p x (f x) ne r) (go _ w).2).resolve_left bad⟩
  have le := card_le_card sub
  rw [card_image_of_injOn (fun a ha b hb => inj (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1),
    card_sdiff_of_subset (show G ⊆ W from filter_subset _ _)] at le
  change W.card ≤ 2 * G.card
  omega
#print axioms half
theorem twoOdd (p q : Steps) (W : Finset ℕ) (odd : W.card % 2 = 1)
    (hp : Full p W) (hq : Full q W) :
    ∃ x ∈ W, reach p x x ∧ reach q x x := by
  let A := W.filter fun x => reach p x x
  let B := W.filter fun x => reach q x x
  have a : W.card ≤ 2 * A.card := half p W hp
  have b : W.card ≤ 2 * B.card := half q W hq
  have u := card_le_card (show A ∪ B ⊆ W from union_subset (filter_subset _ _) (filter_subset _ _))
  have eq := card_union_add_card_inter A B
  obtain ⟨x,h⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨m,n⟩ := mem_inter.mp h
  exact ⟨x,(mem_filter.mp m).1,(mem_filter.mp m).2,(mem_filter.mp n).2⟩
#print axioms splice
#print axioms twoOdd
end LECC.JointPivot
