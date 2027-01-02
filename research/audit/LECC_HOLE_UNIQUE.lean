import LECC_HOLE_PARTNER

/-! # At a return state only the paired path can supply nonparallel neighbours -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

theorem Return.sameSource (R : Return g L e c d u f v h X b)
    (A : Span g L k e c) (thin : Narrow g L e c f)
    (hp : p ∈ lanes g L e c) (up : u ∈ g p) (pf : p ≠ f)
    (tr : Travel g L e c e s) (sf : s f = d f) (sh : s h = d h) :
    s p = d p := R.fixSource A thin hp up pf tr (R.persists A tr sf sh)

theorem Return.sameTarget (R : Return g L e c d u f v h X b)
    (A : Span g L k e c) (thin : Narrow g L e c h)
    (hp : p ∈ lanes g L e c) (vp : v ∈ g p) (ph : p ≠ h)
    (tr : Travel g L e c e s) (sf : s f = d f) (sh : s h = d h) :
    s p = d p := by
  have pf : p ≠ f := fun he => (R.apart A).2 (he ▸ vp)
  have adj : Adj g e p := ⟨(laneNe hp).symm,v,R.target.atE,vp⟩
  exact (R.rev.fixSource A thin hp vp ph tr (R.persists A tr sf sh).symm).trans
    (R.fresh adj pf ph)

theorem Return.openPair (R : Return g L e c d u f v h X b)
    (A : Span g L k e c) (port : Port g e x p) (mp : d p ∈ moves g L e d) :
    p = f ∨ p = h := by
  by_contra! no
  have nx : p ∉ X := fun hx => no.2 ((R.pair hx port.adj).resolve_left no.1)
  obtain ⟨y,j,Y,t,S⟩ := A.rotate R.start port mp
  have nj := R.otherEnd S nx
  have jf : j ≠ f := fun eq => nj (eq.symm ▸ R.path.first)
  have jh : j ≠ h := fun eq => nj (eq.symm ▸ R.path.last)
  have sf := S.fresh R.source.adj no.1.symm jf.symm
  have sh := S.fresh R.target.adj no.2.symm jh.symm
  have dh : t j ≠ d j := by rw [S.took]; exact S.distinct.symm
  have ends := (S.opposite A).1
  rcases R.narrow A with thin | thin
  · have ue := R.source.atE
    rw [ends,Sym2.mem_iff] at ue
    rcases ue with rfl|rfl
    · exact S.other (R.sameSource A thin (S.path.sub S.path.first)
        S.source.atF no.1 S.done sf sh)
    exact dh (R.sameSource A thin (S.path.sub S.path.last)
      S.target.atF jf S.done sf sh)
  have ve := R.target.atE
  rw [ends,Sym2.mem_iff] at ve
  rcases ve with rfl|rfl
  · exact S.other (R.sameTarget A thin (S.path.sub S.path.first)
      S.source.atF no.2 S.done sf sh)
  exact dh (R.sameTarget A thin (S.path.sub S.path.last)
    S.target.atF jh S.done sf sh)

theorem Return.both (R : Return g L e c d u f v h X b) (A : Span g L k e c) :
    d h ∈ moves g L e d ∧ b f ∈ moves g L e b := by
  constructor
  · obtain ⟨j,pj,mj⟩ := A.pickPort R.start R.target.atE
    have jh := (R.openPair A pj mj).resolve_left fun eq => (R.apart A).2 (eq ▸ pj.atF)
    exact jh ▸ mj
  obtain ⟨j,pj,mj⟩ := A.pickPort R.done R.source.atE
  have jf := (R.rev.openPair A pj mj).resolve_left fun eq => (R.apart A).1 (eq ▸ pj.atF)
  exact jf ▸ mj

#print axioms Return.openPair
#print axioms Return.both

end
end LECC.Hole
