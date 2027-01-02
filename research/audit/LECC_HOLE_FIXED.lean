import LECC_HOLE_CROSSING

/-! # A second edge at a tight end is fixed whenever that end supplies the original hole -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

theorem Span.shade (A : Span g L k e c) (tr : Travel g L e c e d)
    (port : Port g e u f) (mv : d f ∈ moves g L e d) (thin : Narrow g L e c f)
    (hp : p ∈ lanes g L e c) (up : u ∈ g p) (pf : p ≠ f) :
    d p ∈ L f \ room g L e c f := by
  have step := tr.step port.adj mv
  have e' := port.adj.1.symm
  let b := Function.update d e (d f)
  have back : b e ∈ moves g L f b := by
    unfold b
    rw [Function.update_self]
    exact slideBack (tr.near A.base) port.adj
  have no := A.lone step thin e' port.atF port.atE back pf.symm up (laneNe hp).symm
  have le : (moves g L f b).card ≤ 2 := by rw [A.tight step thin]; exact Eq.le thin
  have mem := A.ins.rimSub (step.near A.base) le port.atF
    (rimMem.mpr ⟨p,pf,up,(Function.update_of_ne (laneNe hp) ..)⟩)
  rw [Function.update_of_ne (laneNe hp)] at no
  exact mem_sdiff.mpr ⟨mem,no⟩

theorem Span.shadeWall (A : Span g L k e c) (tr : Travel g L e c e d)
    (port : Port g e u f) (mv : d f ∈ moves g L e d) (thin : Narrow g L e c f)
    (hp : p ∈ lanes g L e c) (up : u ∈ g p) (pf : p ≠ f)
    (ox : x ∉ g e) (xf : x ∈ g f) : d p ∈ wall g L e c x := by
  have step := tr.step port.adj mv
  apply A.coreWall step xf ox
  rw [core,A.tight step thin]
  exact A.shade tr port mv thin hp up pf

theorem Span.pin (A : Span g L k e c) (tr : Travel g L e c e d) (tr' : Travel g L e c e b)
    (port : Port g e u f) (mv : d f ∈ moves g L e d) (mb : b f ∈ moves g L e b)
    (thin : Narrow g L e c f) (hp : p ∈ lanes g L e c) (up : u ∈ g p) (pf : p ≠ f) :
    b p = d p := by
  have step := tr'.step port.adj mb
  have col : d p ∈ core g L f (Function.update b e (b f)) := by
    rw [core,A.tight step thin]
    exact A.shade tr port mv thin hp up pf
  obtain ⟨z,zf,uz,eq⟩ := rimMem.mp (A.ins.coreSub (step.near A.base) port.atF col)
  have live : z ∈ region g L e c := by
    by_contra nz
    rw [step.away nz] at eq
    exact tr.notWall A.base (laneIn hp) (laneNe hp) up (wallMem.mpr ⟨z,nz,uz,eq⟩)
  have ze : z ≠ e := by
    intro he
    subst z
    rw [Function.update_self] at eq
    exact (mem_sdiff.mp col).2 (eq ▸ slideBack (tr'.near A.base) port.adj)
  have zp := (A.limit (mem_erase.mpr ⟨port.adj.1.symm,step.here⟩) hp
    (mem_erase.mpr ⟨ze,live⟩) port.atF up uz pf.symm).resolve_left zf
  rw [Function.update_of_ne ze,zp] at eq
  exact eq

theorem Return.loopWide (R : Return g L e c d u f u h X b) (A : Span g L k e c) :
    ¬ Narrow g L e c f ∧ ¬ Narrow g L e c h := by
  obtain ⟨x,y,ox,oy,fx,hy,eq⟩ := R.same
  have fx' : x ∈ g f := by simp [fx]
  have hy' : y ∈ g h := by simp [hy]
  have lf := R.path.sub R.path.first
  have lh := R.path.sub R.path.last
  constructor
  · intro thin
    have aux := A.shadeWall R.start R.source R.openAt thin lh R.target.atF R.diff ox fx'
    rw [eq] at aux
    exact R.start.notWall A.base (laneIn lh) (laneNe lh) hy' aux
  intro thin
  have aux := A.shadeWall R.done R.target R.reverseAt thin lf R.source.atF R.diff.symm oy hy'
  rw [← eq] at aux
  exact R.done.notWall A.base (laneIn lf) (laneNe lf) fx' aux

theorem Return.noThinLoop (R : Return g L e c d u f u h X b) (A : Span g L k e c)
    (hp : p ∈ lanes g L e c) (up : u ∈ g p) (thin : Narrow g L e c p) : False := by
  rcases A.limit (R.path.sub R.path.first) (R.path.sub R.path.last) hp
    R.source.atF R.target.atF up R.diff.symm with rfl|rfl
  · exact (R.loopWide A).1 thin
  exact (R.loopWide A).2 thin

#print axioms Span.pin
#print axioms Return.noThinLoop

end
end LECC.Hole
