import LECC_HOLE_FIXED

/-! # The two endpoint edges of every return lie at opposite ends of the starting hole -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

theorem Span.pickPort (A : Span g L k e c) (tr : Travel g L e c e d) (ue : u ∈ g e) :
    ∃ f, Port g e u f ∧ d f ∈ moves g L e d := by
  obtain ⟨v,eq,_⟩ := A.ends ue
  obtain ⟨f,_,_,uf,nv,mv,_⟩ := A.direct tr eq
  obtain ⟨w,fw,wu⟩ := A.ends uf
  refine ⟨f,⟨ue,w,?_,fw⟩,mv⟩
  rw [eq,Sym2.mem_iff]
  exact fun h => nv (by rw [fw,h.resolve_left wu]; simp)

theorem Return.otherEnd {j' : E} {b' : E → ℕ}
    (R : Return g L e c d u f v h X b)
    (S : Return g L e c s x j y j' Y b') (nj : j ∉ X) : j' ∉ X := by
  intro here
  exact nj ((S.path.rewind _ R.closed here) S.path.first)

theorem Return.noLoop (R : Return g L e c d u f u h X b) (A : Span g L k e c) : False := by
  obtain ⟨v,eq,vu⟩ := A.ends R.source.atE
  obtain ⟨p,hp,adj,thin,_⟩ := A.ins.thinAt A.base A.rows (R.start.stays R.openAt)
  have lp : p ∈ lanes g L e c := mem_erase.mpr ⟨adj.1.symm,hp⟩
  obtain ⟨_,z,ze,zp⟩ := adj
  rw [eq,Sym2.mem_iff] at ze
  have vp : v ∈ g p := (ze.resolve_left (fun a =>
    R.noThinLoop A lp (a ▸ zp) thin)) ▸ zp
  have ve : v ∈ g e := by simp [eq]
  obtain ⟨j,pj,mj⟩ := A.pickPort R.start ve
  obtain ⟨y,i,Y,t,S⟩ := A.rotate R.start pj mj
  have ye := S.target.atE
  rw [eq,Sym2.mem_iff] at ye
  rcases ye with rfl|rfl
  · have nj : j ∉ X := by
      intro jx
      have one := R.path.anchor j jx v pj.atF ve
      exact vu (one.elim And.right And.right)
    have nx := R.otherEnd S nj
    have ii := A.limit (R.path.sub R.path.first) (R.path.sub R.path.last)
      (S.path.sub S.path.last) R.source.atF R.target.atF S.target.atF R.diff.symm
    exact nx (ii.elim (fun a => a.symm ▸ R.path.first) (fun a => a.symm ▸ R.path.last))
  exact S.noThinLoop A lp vp thin

theorem Return.opposite (R : Return g L e c d u f v h X b) (A : Span g L k e c) :
    g e = s(u,v) ∧ v ≠ u := by
  obtain ⟨y,eq,yu⟩ := A.ends R.source.atE
  have ve := R.target.atE
  rw [eq,Sym2.mem_iff] at ve
  rcases ve with rfl|rfl
  · exact (R.noLoop A).elim
  exact ⟨eq,yu⟩

theorem Return.narrow (R : Return g L e c d u f v h X b) (A : Span g L k e c) :
    Narrow g L e c f ∨ Narrow g L e c h :=
  R.crossNarrow A (R.opposite A).1

theorem Return.mate {b' : E → ℕ}
    (R : Return g L e c d u f v h X b)
    (S : Return g L e c s x h y j Y b') : j = f :=
  (R.partner S R.path.last).resolve_right S.diff

theorem Return.flipped {b' : E → ℕ}
    (R : Return g L e c d u f v h X b)
    (S : Return g L e c s x f y j Y b') : j = h :=
  (R.partner S R.path.first).resolve_left S.diff

theorem Return.apart (R : Return g L e c d u f v h X b) (A : Span g L k e c) :
    u ∉ g h ∧ v ∉ g f := by
  have ne := (R.opposite A).2
  exact ⟨fun h => ne (R.target.only R.source.atE h).symm,
    fun h => ne (R.source.only R.target.atE h)⟩

#print axioms Return.opposite
#print axioms Return.narrow

end
end LECC.Hole
