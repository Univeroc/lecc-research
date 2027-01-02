import LECC_HOLE_SURPLUS

/-! # A possible extra edge parallel to the original hole cannot give a third choice -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

theorem Return.noTwinSpare (R : Return g L e c d u f v h X b)
    (A : Span g L k e c) (wide : ¬ Narrow g L e c f)
    (hp : p ∈ lanes g L e c) (pf : p ≠ f) (up : u ∈ g p) (vp : v ∈ g p) :
    False := by
  have thin := (R.narrow A).resolve_left wide
  have ph : p ≠ h := fun eq => (R.apart A).1 (eq ▸ up)
  have now := A.doubleSlide R.start R.source R.openAt wide hp up pf
  have ends : g p = s(v,u) := by
    obtain ⟨z,pz,_⟩ := A.ends vp
    rw [pz,Sym2.mem_iff] at up
    rw [← up.resolve_left (R.opposite A).2.symm] at pz
    exact pz
  obtain ⟨j,hj,pj,vj,nu,mv,_⟩ := A.direct now ends
  have lj : j ∈ lanes g L e c := mem_erase.mpr ⟨fun eq => nu (eq.symm ▸ R.source.atE),hj⟩
  have jh := (A.limit hp (R.path.sub R.path.last) lj vp R.target.atF vj ph).resolve_left pj.symm
  subst j
  have adj : Adj g p h := ⟨ph,v,vp,R.target.atF⟩
  have fin := now.step adj mv
  have back := slideBack (now.near A.base) adj
  let a := twice d e f p
  have src : Function.update a p (a h) p ∈ moves g L h (Function.update a p (a h)) := by
    rw [Function.update_self]
    exact back
  have ban := A.lone fin thin ph.symm R.target.atF vp src R.target.adj.1.symm
    R.target.atE (laneNe hp)
  rw [Function.update_of_ne (laneNe hp).symm] at ban
  have inside := R.done.legal A.base R.target.adj.1.symm
  rw [R.took] at inside
  apply ban
  simpa [twice,R.source.adj.1] using inside

theorem Return.narrowFirst (R : Return g L e c d u f v h X b)
    (A : Span g L k e c) : Narrow g L e c f := by
  by_contra wide
  obtain ⟨p,hp,pf,up⟩ := A.sibling R.source (R.path.sub R.path.first) wide
  obtain ⟨y,eq,yu⟩ := A.ends up
  by_cases ye : y ∈ g e
  · rw [(R.opposite A).1,Sym2.mem_iff] at ye
    have vp : v ∈ g p := by rw [eq,ye.resolve_left yu]; simp
    exact R.noTwinSpare A wide hp pf up vp
  exact R.noSingleSpare A wide hp pf ⟨R.source.atE,y,ye,eq⟩

theorem Return.narrowBoth (R : Return g L e c d u f v h X b)
    (A : Span g L k e c) : Narrow g L e c f ∧ Narrow g L e c h :=
  ⟨R.narrowFirst A,R.rev.narrowFirst A⟩

theorem Return.avoidTwin (R : Return g L e c d u f v h X b)
    (A : Span g L k e c) (hp : p ∈ lanes g L e c) (par : g p = g e)
    (lj : j ∈ lanes g L e c) (jp : j ≠ p) (ej : Adj g e j) :
    d p ∉ room g L e c j := by
  have up : u ∈ g p := par.symm ▸ R.source.atE
  have vp : v ∈ g p := par.symm ▸ R.target.atE
  obtain ⟨_,x,xe,xj⟩ := ej
  rw [(R.opposite A).1,Sym2.mem_iff] at xe
  rcases xe with rfl|rfl
  · have pf : p ≠ f := fun he => (R.apart A).2 (he ▸ vp)
    have jf := (A.limit hp (R.path.sub R.path.first) lj up R.source.atF xj pf).resolve_left jp
    rw [jf]
    exact (mem_sdiff.mp (A.shade R.start R.source R.openAt (R.narrowFirst A) hp up pf)).2
  have ph : p ≠ h := fun he => (R.apart A).1 (he ▸ up)
  have jh := (A.limit hp (R.path.sub R.path.last) lj vp R.target.atF xj ph).resolve_left jp
  rw [jh]
  exact (mem_sdiff.mp (A.shade R.start R.target (R.both A).1 (R.rev.narrowFirst A) hp vp ph)).2

#print axioms Return.narrowBoth
#print axioms Return.avoidTwin

end
end LECC.Hole
