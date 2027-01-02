import LECC_HOLE_LINKTHIN

/-! # Two paths requiring both of their colours -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {A B C D : Finset ℕ} {p q s t u v x y z a b c d e f : ℕ}
variable {X Y Z : Link}

theorem Link.force (X : Link) (a d : ℕ) (ex : X.M = {a,d}) :
    a ∈ X.A ∧ d ∈ X.B ∧ X.covers a d := by
  refine ⟨X.ma (by simp [ex]),X.mb (by simp [ex]),?_⟩
  intro t ht
  rwa [ex,mem_insert,mem_singleton] at ht

theorem Block.twoNeeded (h : Block X Y Z)
    (ex : X.M = {a,d}) (ey : Y.M = {b,e})
    (nad : a ≠ d) (nbe : b ≠ e) (ab : a ≠ b) (de : d ≠ e) :
    Z.A = {a,b} ∨ Z.B = {d,e} := by
  by_contra no
  obtain ⟨na,nb⟩ := not_or.mp no
  obtain ⟨c,hc,ac,bc⟩ := escape Z.ca na
  obtain ⟨f,hf,df,ef⟩ := escape Z.cb nb
  obtain ⟨ha,hd,sa⟩ := X.force a d ex
  obtain ⟨hb,he,sb⟩ := Y.force b e ey
  by_cases cover : Z.covers c f
  · exact h.bad ⟨a,b,c,d,e,f,⟨ha,hb,hc,ab,ac,bc⟩,⟨hd,he,hf,de,df,ef⟩,sa,sb,cover⟩
  unfold Link.covers at cover
  push Not at cover
  obtain ⟨t,ht,ntc,ntf⟩ := cover
  have atz := Z.ma ht
  have btz := Z.mb ht
  have ax : a ≠ t ∨ d ≠ t := by grind
  have by' : b ≠ t ∨ e ≠ t := by grind
  have ae : a ≠ t ∨ e ≠ t := by
    by_contra bad
    obtain ⟨at',et⟩ := not_or.mp bad
    exact h.clear (X.ma (by simp [ex,not_not.mp at'])) (Y.ma (by simp [ey,not_not.mp et])) atz
  have bd : b ≠ t ∨ d ≠ t := by
    by_contra bad
    obtain ⟨bt,dt⟩ := not_or.mp bad
    exact h.clear (X.ma (by simp [ex,not_not.mp dt])) (Y.ma (by simp [ey,not_not.mp bt])) atz
  have alt : (a ≠ t ∧ b ≠ t) ∨ (d ≠ t ∧ e ≠ t) := by grind
  rcases alt with ⟨at',bt⟩|⟨dt,et⟩
  · apply h.bad
    refine ⟨a,b,t,d,e,f,⟨ha,hb,atz,ab,at',bt⟩,⟨hd,he,hf,de,df,ef⟩,sa,sb,?_⟩
    intro v hv
    have vv := Z.mb hv
    rwa [twoMem Z.cb btz hf ntf,mem_insert,mem_singleton] at vv
  apply h.bad
  refine ⟨a,b,c,d,e,t,⟨ha,hb,hc,ab,ac,bc⟩,⟨hd,he,btz,de,dt,et⟩,sa,sb,?_⟩
  intro v hv
  have vv := Z.ma hv
  rwa [twoMem Z.ca hc atz ntc.symm,mem_insert,mem_singleton] at vv

theorem Block.disjoint (h : Block X Y Z) (nx : ¬X.thin) (ny : ¬Y.thin) :
    Disjoint X.M Y.M := by
  apply disjoint_left.mpr
  intro t xt yt
  have cx : X.M.card = 2 := (Link.full nx).1 ▸ X.ca
  have cy : Y.M.card = 2 := (Link.full ny).1 ▸ Y.ca
  obtain ⟨a,na,ex⟩ := restPair cx xt
  obtain ⟨b,nb,ey⟩ := restPair cy yt
  rcases h.twoNeeded ex (ey.trans (pair_comm ..)) na.symm nb nb.symm na with az|bz
  · exact h.clear (X.ma xt) (Y.ma yt) (by simp [az])
  exact h.flip.clear (X.mb xt) (Y.mb yt) (by change t ∈ Z.B; simp [bz])

theorem Block.restThin (h : Block X Y Z) (nx : ¬X.thin) : Y.thin := by
  by_contra ny
  have dj := disjoint_left.mp (h.disjoint nx ny)
  have cx : X.M.card = 2 := (Link.full nx).1 ▸ X.ca
  have cy : Y.M.card = 2 := (Link.full ny).1 ▸ Y.ca
  obtain ⟨a,d,nad,ex⟩ := card_eq_two.mp cx
  obtain ⟨b,e,nbe,ey⟩ := card_eq_two.mp cy
  have ab : a ≠ b := fun eq => dj (a := a) (by simp [ex]) (by simp [ey,eq])
  have ae : a ≠ e := fun eq => dj (a := a) (by simp [ex]) (by simp [ey,eq])
  have db : d ≠ b := fun eq => dj (a := d) (by simp [ex]) (by simp [ey,eq])
  have de : d ≠ e := fun eq => dj (a := d) (by simp [ex]) (by simp [ey,eq])
  have h₁ := h.twoNeeded ex ey nad nbe ab de
  have h₂ := h.twoNeeded ex (ey.trans (pair_comm ..)) nad nbe.symm ae db
  have h₃ := h.twoNeeded (ex.trans (pair_comm ..)) ey nad.symm nbe db ae
  have n₁ : ({a,b} : Finset ℕ) ≠ {a,e} := fun eq =>
    (by have hh : b ∈ ({a,e} : Finset ℕ) := eq ▸ (by simp : b ∈ ({a,b} : Finset ℕ))
        simp [ab.symm,nbe] at hh)
  have n₂ : ({a,b} : Finset ℕ) ≠ {d,b} := fun eq =>
    (by have hh : a ∈ ({d,b} : Finset ℕ) := eq ▸ (by simp : a ∈ ({a,b} : Finset ℕ))
        simp [nad,ab] at hh)
  have n₃ : ({a,e} : Finset ℕ) ≠ {d,b} := fun eq =>
    (by have hh : a ∈ ({d,b} : Finset ℕ) := eq ▸ (by simp : a ∈ ({a,e} : Finset ℕ))
        simp [nad,ab] at hh)
  have n₄ : ({d,e} : Finset ℕ) ≠ {d,b} := fun eq =>
    (by have hh : e ∈ ({d,b} : Finset ℕ) := eq ▸ (by simp : e ∈ ({d,e} : Finset ℕ))
        simp [de.symm,nbe.symm] at hh)
  have n₅ : ({d,e} : Finset ℕ) ≠ {a,e} := fun eq =>
    (by have hh : d ∈ ({a,e} : Finset ℕ) := eq ▸ (by simp : d ∈ ({d,e} : Finset ℕ))
        simp [nad.symm,de] at hh)
  grind

#print axioms Block.restThin

end
end LECC.Splice

