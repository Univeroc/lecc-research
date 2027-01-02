import LECC_HOLE_OPPOSITE

/-! # Both directions of a return and persistence of a choice after a separate change -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

theorem Return.distinct (R : Return g L e c d u f v h X b) : d h ≠ d f := by
  intro eq
  have hit : h ∈ blockers g e d (d f) := blockerMem.mpr ⟨R.target.adj,eq⟩
  rw [oneBlock R.openAt (blockerMem.mpr ⟨R.source.adj,rfl⟩),mem_singleton] at hit
  exact R.diff hit

theorem Return.rev (R : Return g L e c d u f v h X b) :
    Return g L e c b v h u f X d := by
  have path : Strand g e (lanes g L e c) v h f u X := by
    refine ⟨R.path.sub,R.path.last,R.path.first,R.source.atF,?_,
      fun off => (off R.source.atE).elim,?_,R.path.rewind,R.path.follow⟩
    · exact fun z hz y yz ye => (R.path.anchor z hz y yz ye).symm
    exact fun z hz y yz oy _ => R.closed z hz y yz oy
  obtain ⟨x,y,ox,oy,fx,hy,al⟩ := R.same
  refine ⟨R.done,R.target,R.reverseAt,path,R.source,R.diff.symm,R.start,R.took.symm,
    ?_,fun j nj je => (R.untouched j nj je).symm,R.openAt,
    y,x,oy,ox,hy,fx,al.symm⟩
  rw [R.took]
  exact R.distinct

theorem Return.persists (R : Return g L e c d u f v h X b)
    (A : Span g L k e c) (tr : Travel g L e c e s)
    (sf : s f = d f) (sh : s h = d h) :
    s f ∈ moves g L e s ∨ s h ∈ moves g L e s := by
  by_cases mh : s h ∈ moves g L e s
  · exact .inr mh
  have ends := (R.opposite A).1
  obtain ⟨j,rj,ej,vj,_,mj,nu⟩ := A.direct tr (ends.trans Sym2.eq_swap)
  have jh : j ≠ h := fun eq => mh (eq ▸ mj)
  have nj : s j ≠ s f := fun eq => nu
    (rimMem.mpr ⟨f,R.source.adj.1.symm,R.source.atF,eq.symm⟩)
  have nh : s h ≠ s f := by rw [sh,sf]; exact R.distinct
  have absent : s f ∉ rim g e s v := by
    intro mem
    obtain ⟨z,ze,vz,eq⟩ := rimMem.mp mem
    by_cases live : z ∈ region g L e c
    · have both := A.limit (mem_erase.mpr ⟨ej.symm,rj⟩)
        (R.path.sub R.path.last) (mem_erase.mpr ⟨ze,live⟩) vj R.target.atF vz jh
      rcases both with rfl|rfl
      · exact nj eq
      exact nh eq
    have hit : z ∈ blockers g e d (d f) := blockerMem.mpr
          ⟨⟨ze.symm,v,R.target.atE,vz⟩,
            ((R.start.away live).trans (tr.away live).symm).trans (eq.trans sf)⟩
    rw [oneBlock R.openAt (blockerMem.mpr ⟨R.source.adj,rfl⟩),mem_singleton] at hit
    exact live (hit.symm ▸ laneIn (R.path.sub R.path.first))
  have mem : s f ∈ L e := sf.symm ▸ (mem_filter.mp R.openAt).1
  exact .inl (missing A.ins.bad (tr.near A.base) (ends.trans Sym2.eq_swap) mem absent).1

theorem Return.fixSource (R : Return g L e c d u f v h X b)
    (A : Span g L k e c) (thin : Narrow g L e c f)
    (hp : p ∈ lanes g L e c) (up : u ∈ g p) (pf : p ≠ f)
    (tr : Travel g L e c e s)
    (hit : s f ∈ moves g L e s ∨ s h ∈ moves g L e s) : s p = d p := by
  rcases hit with mf|mh
  · exact A.pin R.start tr R.source R.openAt mf thin hp up pf
  obtain ⟨y,j,Y,t,S⟩ := A.rotate tr R.target mh
  have jf := R.mate S
  subst j
  have ph : p ≠ h := fun eq => (R.apart A).1 (eq ▸ up)
  have adj : Adj g e p := ⟨(laneNe hp).symm,u,R.source.atE,up⟩
  exact (S.fresh adj ph pf).symm.trans (A.pin R.start S.done R.source R.openAt
    S.reverseAt thin hp up pf)

#print axioms Return.rev
#print axioms Return.persists
#print axioms Return.fixSource

end
end LECC.Hole
