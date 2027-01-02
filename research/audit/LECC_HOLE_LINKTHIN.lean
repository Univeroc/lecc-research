import LECC_HOLE_LINKCOMMON

/-! # Three paths with at most one required colour each -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {A B C D : Finset ℕ} {p q s t u v x y z a b c d e f : ℕ}
variable {X Y Z : Link}

def Link.thin (X : Link) := X.M.card ≤ 1

theorem Link.full (h : ¬X.thin) : X.A = X.M ∧ X.B = X.M := by
  unfold Link.thin at h
  exact ⟨(eq_of_subset_of_card_le X.ma (by rw [X.ca]; omega)).symm,
    (eq_of_subset_of_card_le X.mb (by rw [X.cb]; omega)).symm⟩

theorem Link.first (h : X.thin) : ∃ x ∈ X.A, ∀ d, X.covers x d := by
  by_cases hn : X.M.Nonempty
  · obtain ⟨x,hx⟩ := hn
    exact ⟨x,X.ma hx,fun _ _ ht => .inl (card_le_one.mp h _ ht _ hx)⟩
  obtain ⟨x,hx,_⟩ := nextCol X.ca 0
  exact ⟨x,hx,fun _ t ht => (hn ⟨t,ht⟩).elim⟩

theorem Link.last (h : X.thin) : ∃ x ∈ X.B, ∀ a, X.covers a x := by
  obtain ⟨x,hx,h⟩ := Link.first (X := X.flip) h
  exact ⟨x,hx,fun a t ht => (h a ht).symm⟩

theorem Block.pair (h : Block X Y Z) (hz : Z.thin)
    (ha : a ∈ X.A) (hb : b ∈ Y.A) (sa : ∀ d, X.covers a d) (sb : ∀ e, Y.covers b e)
    (ne : a ≠ b) : Z.A = {a,b} := by
  by_contra neq
  obtain ⟨c,hc,ac,bc⟩ := escape Z.ca neq
  obtain ⟨f,hf,sf⟩ := Link.last hz
  obtain ⟨d,e,fit⟩ := h.flip.clear.rot.rot.pick X.cb Y.cb hf
  exact h.bad ⟨a,b,c,d,e,f,⟨ha,hb,hc,ne,ac,bc⟩,fit.rot,sa d,sb e,sf c⟩

theorem Block.different (h : Block X Y Z) (hx : X.thin) (hy : Y.thin) (hz : Z.thin)
    (ha : a ∈ X.A) (hb : b ∈ Y.A) (hc : c ∈ Z.A)
    (sa : ∀ d, X.covers a d) (sb : ∀ e, Y.covers b e) (sc : ∀ f, Z.covers c f)
    (ne : a ≠ b) : False := by
  have he := h.pair hz ha hb sa sb ne
  have t := hc
  rw [he,mem_insert,mem_singleton] at t
  rcases t with tac|tbc
  · subst c
    have ex := h.rot.pair hx hb hc sb sc ne.symm
    exact h.clear (t := b) (by simp [ex]) hb (by simp [he])
  subst c
  have ey := h.rev.pair hy ha hc sa sc ne
  exact h.clear ha (by simp [ey]) (by simp [he])

theorem Block.thick (h : Block X Y Z) : ¬X.thin ∨ ¬Y.thin ∨ ¬Z.thin := by
  by_contra no
  simp only [not_or,not_not] at no
  obtain ⟨hx,hy,hz⟩ := no
  obtain ⟨a,ha,sa⟩ := Link.first hx
  obtain ⟨b,hb,sb⟩ := Link.first hy
  obtain ⟨c,hc,sc⟩ := Link.first hz
  by_cases ab : a = b
  · by_cases ac : a = c
    · exact h.clear ha (ab.symm ▸ hb) (ac.symm ▸ hc)
    exact h.rev.different hx hz hy ha hc hb sa sc sb ac
  exact h.different hx hy hz ha hb hc sa sb sc ab

#print axioms Block.thick

end
end LECC.Splice

