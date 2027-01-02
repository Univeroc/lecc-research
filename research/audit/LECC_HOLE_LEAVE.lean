import LECC_HOLE_PARALLEL

/-! # A mixed orbit has no two-row cover even after the starting hole is removed -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

def Clear (g : E → Sym2 V) (L : E → Finset ℕ) (e : E)
    (c : E → ℕ) (i : E) (d : E → ℕ) : Prop :=
  ∀ x ∈ g i, x ∉ g e → d e ∉ wall g L e c x

theorem Span.returnReady (A : Span g L k e c) (tr : Travel g L e c i d)
    (good : Clear g L e c i d) (ei : Adj g e i) :
    d e ∈ moves g L i d ∧ Narrow g L e c i := by
  obtain ⟨ne,u,ue,ui⟩ := ei
  have li : i ∈ lanes g L e c := mem_erase.mpr ⟨ne.symm,tr.here⟩
  have port := A.asPort li ue ui
  obtain ⟨x,ox,ix⟩ := port.far
  have xi : x ∈ g i := by simp [ix]
  have mv := A.moveOfFar tr ox xi ui ue startMem ne.symm (good x xi ox)
  have next := tr.step (flip port.adj) mv
  have back : Function.update d i (d e) i ∈ moves g L e (Function.update d i (d e)) := by
    rw [Function.update_self]
    exact slideBack (tr.near A.base) (flip port.adj)
  obtain ⟨v,h,X,b,R⟩ := A.rotate next port back
  exact ⟨mv,R.narrowFirst A⟩

theorem Span.clear (A : Span g L k e c) (tr : Travel g L e c i d) :
    Clear g L e c i d := by
  induction tr with
  | start => exact fun _ xe ox => (ox xe).elim
  | @step i j d prev adj mv ih =>
    intro x xj ox
    by_cases ie : i = e
    · subst i
      rw [Function.update_self]
      exact prev.notWall A.base (prev.there adj mv) adj.1.symm xj
    rw [Function.update_of_ne (Ne.symm ie)]
    have je : j ≠ e := fun he => ox (he ▸ xj)
    have rj := prev.there adj mv
    obtain ⟨ij,y,yi,yj⟩ := adj
    have oy : y ∉ g e := by
      intro ye
      have ready := A.returnReady prev ih ⟨Ne.symm ie,y,ye,yi⟩
      exact A.lone prev ready.2 ie yi ye ready.1 ij yj je.symm (prev.stays mv)
    by_cases xy : x = y
    · subst x; exact ih y yi oy
    obtain ⟨v,jv,_⟩ := A.ends yj
    have eq : g j = s(x,y) := by
      rw [jv,Sym2.mem_iff] at xj
      rw [jv,xj.resolve_left xy]
      exact Sym2.eq_swap
    exact fun h => ih y yi oy (A.sameWall rj eq ox oy h)

theorem Span.locked (A : Span g L k e c) : Locked g L e c := by
  refine ⟨A.base,?_⟩
  intro i d tr
  by_cases ie : i = e
  · subst i; exact A.twoAtRoot tr
  by_cases ei : Adj g e i
  · have ready := A.returnReady tr (A.clear tr) ei
    exact (card_le_card tr.stays).trans (Eq.le ready.2)
  exact A.smallAway tr ei ie

theorem Instance.leaveTwo (H : Instance g L k) (nl : ∀ z, ¬ (g z).IsDiag)
    (base : Near g L e c) (diff : ∃ i ∈ region g L e c, L i ≠ L e)
    (rows : TwoRows g T) :
    ∃ j d, j ≠ e ∧ j ∉ T ∧ Travel g L e c j d ∧ Near g L j d := by
  by_contra no
  have sub : lanes g L e c ⊆ T := by
    intro i hi
    by_contra out
    obtain ⟨d,tr⟩ := regionMem.mp (laneIn hi)
    exact no ⟨i,d,laneNe hi,out,tr,tr.near base⟩
  have A : Span g L k e c := ⟨H,base,rows.shrink sub,nl⟩
  obtain ⟨i,hi,ne⟩ := diff
  exact ne (A.locked.allAgree H hi).symm

theorem Instance.leaveFork (H : Instance g L k) (nl : ∀ z, ¬ (g z).IsDiag)
    (base : Near g L e c) (tr : Travel g L e c i b)
    (fork : 3 ≤ (moves g L i b).card) (rows : TwoRows g T) :
    ∃ j d, j ≠ e ∧ j ∉ T ∧ Travel g L e c j d ∧ Near g L j d := by
  by_contra no
  have sub : lanes g L e c ⊆ T := by
    intro z hz
    by_contra out
    obtain ⟨d,tz⟩ := regionMem.mp (laneIn hz)
    exact no ⟨z,d,laneNe hz,out,tz,tz.near base⟩
  have A : Span g L k e c := ⟨H,base,rows.shrink sub,nl⟩
  have le := A.locked.two tr
  omega

#print axioms Span.clear
#print axioms Span.locked
#print axioms Instance.leaveTwo
#print axioms Instance.leaveFork

end
end LECC.Hole
