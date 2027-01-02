import LECC_HOLE_LINK

/-! # A common colour on one side of an unsolved system -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {A B C D : Finset ℕ} {p q s t u v x y z a b c d e f : ℕ}
variable {X Y Z : Link}

theorem Link.ask (X : Link) (p : ℕ) (hp : p ∈ X.A) : ∃ d ∈ X.B, d ≠ p ∧ X.covers p d := by
  by_cases has : ∃ d ∈ X.M, d ≠ p
  · obtain ⟨d,hd,dp⟩ := has
    refine ⟨d,X.mb hd,dp,?_⟩
    intro t ht
    by_cases eq : t = p
    · exact .inl eq
    have hm := X.ma ht
    rw [twoMem X.ca hp (X.ma hd) dp.symm,mem_insert,mem_singleton] at hm
    exact hm
  obtain ⟨d,hd,dp⟩ := nextCol X.cb p
  exact ⟨d,hd,dp,fun t ht => .inl (by_contra fun np => has ⟨t,ht,np⟩)⟩

theorem Link.leftOther (ht : t ∈ X.A) (hp : p ∈ X.A) (ne : p ≠ t)
    (avoid : t ∈ X.B → q = t) : X.covers p q := by
  intro w hw
  have hw' := X.ma hw
  rw [twoMem X.ca hp ht ne,mem_insert,mem_singleton] at hw'
  rcases hw' with e|rfl
  · exact .inl e
  exact .inr (avoid (X.mb hw)).symm

theorem Block.commonStep (h : Block X Y Z) (tx : t ∈ X.A) (ty : t ∈ Y.A) (tz : t ∈ Z.A)
    (ayz : Y.A ≠ Z.A) (byz : Y.B ≠ Z.B) (nz : t ∉ Z.B) : False := by
  obtain ⟨b,hb,nb⟩ := nextCol Y.ca t
  obtain ⟨c,hc,nc⟩ := nextCol Z.ca t
  have bc : b ≠ c := by
    rintro rfl
    exact ayz ((twoMem Y.ca ty hb nb.symm).trans (twoMem Z.ca tz hc nc.symm).symm)
  obtain ⟨d,hd,nd,cover⟩ := X.ask t tx
  apply h.bad
  by_cases yt : t ∈ Y.B
  · obtain ⟨f,hf,nf⟩ := nextCol Z.cb d
    exact ⟨t,b,c,d,t,f,⟨tx,hb,hc,nb.symm,nc.symm,bc⟩,
      ⟨hd,yt,hf,nd,nf.symm,fun eq => nz (eq.symm ▸ hf)⟩,cover,
      Link.leftOther ty hb nb (fun _ => rfl),Link.leftOther tz hc nc (fun hy => (nz hy).elim)⟩
  obtain ⟨e,he,f,hf,de,df,ef⟩ := twoFree Y.cb Z.cb byz d
  exact ⟨t,b,c,d,e,f,⟨tx,hb,hc,nb.symm,nc.symm,bc⟩,⟨hd,he,hf,de,df,ef⟩,cover,
    Link.leftOther ty hb nb (fun hy => (yt hy).elim),Link.leftOther tz hc nc (fun hy => (nz hy).elim)⟩

theorem Block.commonEnd (h : Block X Y Z) (tx : t ∈ X.A) (ty : t ∈ Y.A) (tz : t ∈ Z.A)
    (nz : t ∉ Z.B) : False := by
  by_cases byz : Y.B = Z.B
  · have bxz : X.B ≠ Z.B := fun xz => h.rot.vb byz (byz.trans xz.symm)
    have ny : t ∉ Y.B := fun yy => nz (byz ▸ yy)
    by_cases axz : X.A = Z.A
    · exact h.rot.rot.commonStep tz tx ty (fun xy => h.va xy axz)
        (fun xy => bxz (xy.trans byz)) ny
    exact h.rot.rev.commonStep ty tx tz axz bxz nz
  by_cases ayz : Y.A = Z.A
  · have axz : X.A ≠ Z.A := fun xz => h.rot.va ayz (ayz.trans xz.symm)
    by_cases bxz : X.B = Z.B
    · exact h.rot.rot.rev.commonStep tz ty tx
        (fun yx => axz (yx.symm.trans ayz)) (fun yx => byz (yx.trans bxz))
        (fun xx => nz (bxz ▸ xx))
    exact h.rot.rev.commonStep ty tx tz axz bxz nz
  exact h.commonStep tx ty tz ayz byz nz

theorem Block.clear (h : Block X Y Z) : Clear X.A Y.A Z.A := by
  intro t tx ty tz
  apply h.empty tx ty tz
  · exact by_contra (h.rot.commonEnd ty tz tx)
  · exact by_contra (h.rot.rot.commonEnd tz tx ty)
  exact by_contra (h.commonEnd tx ty tz)

theorem Clear.pick (h : Clear A B C) (cb : B.card = 2) (cc : C.card = 2)
    (ha : a ∈ A) : ∃ b c, Take A B C a b c := by
  by_cases ab : a ∈ B
  · obtain ⟨b,hb,nb⟩ := nextCol cb a
    obtain ⟨c,hc,nc⟩ := nextCol cc b
    exact ⟨b,c,ha,hb,hc,nb.symm,fun eq => h ha ab (eq.symm ▸ hc),nc.symm⟩
  obtain ⟨c,hc,nc⟩ := nextCol cc a
  obtain ⟨b,hb,nb⟩ := nextCol cb c
  exact ⟨b,c,ha,hb,hc,fun eq => ab (eq.symm ▸ hb),nc.symm,nb⟩

#print axioms Block.clear
#print axioms Clear.pick

end
end LECC.Splice

