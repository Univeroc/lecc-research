import LECC_HOLE_UNIQUE

/-! # An extra choice at one end forces the same second neighbour to be usable twice -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

theorem Span.sibling (A : Span g L k e c) (port : Port g e u f)
    (hf : f ∈ lanes g L e c) (wide : ¬ Narrow g L e c f) :
    ∃ p ∈ lanes g L e c, p ≠ f ∧ u ∈ g p := by
  by_contra no
  obtain ⟨d,tr⟩ := regionMem.mp (laneIn hf)
  obtain ⟨x,ox,eq⟩ := port.far
  have xf : x ∈ g f := by simp [eq]
  obtain ⟨h,rh,fh,xh,_⟩ := A.directAt tr xf
  have lh : h ∈ lanes g L e c := mem_erase.mpr ⟨fun a => ox (a ▸ xh),rh⟩
  have sub : room g L e c f ⊆ ({d e,d h} : Finset ℕ) := by
    intro t ht
    obtain ⟨j,rj,adj,rfl⟩ := tr.get A.base ht A.ins.bad
    by_cases je : j = e
    · simp [je]
    have lj : j ∈ lanes g L e c := mem_erase.mpr ⟨je,rj⟩
    obtain ⟨fj,y,yf,yj⟩ := adj
    rw [eq,Sym2.mem_iff] at yf
    have xj : x ∈ g j := (yf.resolve_left fun he => no ⟨j,lj,fj.symm,he ▸ yj⟩) ▸ yj
    have jh := (A.limit hf lh lj xf xh xj fh).resolve_left fj.symm
    simp [jh]
  exact wide (le_antisymm ((card_le_card sub).trans card_le_two) (A.ins.roomSize A.base tr.here))

theorem Span.recover (A : Span g L k e c) (tr : Travel g L e c p d)
    (tr' : Travel g L e c p b) (port : Port g e u p)
    (eq : ∀ j, Adj g p j → j ≠ e → b j = d j) : b e = d e := by
  by_cases mv : d e ∈ moves g L p d
  · obtain ⟨j,hj⟩ := occupied A.ins.bad (tr'.near A.base) (mem_filter.mp mv).1
    obtain ⟨pj,hit⟩ := blockerMem.mp hj
    by_cases je : j = e
    · exact je ▸ hit
    have old : j ∈ blockers g p d (d e) :=
      blockerMem.mpr ⟨pj,(eq j pj je).symm.trans hit⟩
    rw [oneBlock mv (blockerMem.mpr ⟨flip port.adj,rfl⟩),mem_singleton] at old
    exact (je old).elim
  have lp : p ∈ lanes g L e c := mem_erase.mpr ⟨port.adj.1.symm,tr.here⟩
  have two := A.nonmove tr lp startMem (flip port.adj) mv
  have mem := A.ins.rimSub (tr.near A.base) two port.atF
    (rimMem.mpr ⟨e,port.adj.1,port.atE,rfl⟩)
  obtain ⟨x,ox,px⟩ := port.far
  have xp : x ∈ g p := by simp [px]
  have meq : moves g L p b = moves g L p d :=
    (A.roomEq tr' xp ox).trans (A.roomEq tr xp ox).symm
  have core' : d e ∈ core g L p b := by
    rw [core,meq]
    exact mem_sdiff.mpr ⟨mem,mv⟩
  obtain ⟨j,jp,uj,hit⟩ := rimMem.mp (A.ins.coreSub (tr'.near A.base) port.atF core')
  by_cases je : j = e
  · exact je ▸ hit
  rw [eq j ⟨jp.symm,u,port.atF,uj⟩ je] at hit
  exact (tr.ne A.base jp port.adj.1 ⟨je,u,uj,port.atE⟩ hit).elim

def twice (d : E → ℕ) (e f p : E) := Function.update (Function.update d e (d f)) f (d p)

theorem Span.doubleSlide (A : Span g L k e c) (tr : Travel g L e c e d)
    (port : Port g e u f) (mv : d f ∈ moves g L e d) (wide : ¬ Narrow g L e c f)
    (hp : p ∈ lanes g L e c) (up : u ∈ g p) (pf : p ≠ f) :
    Travel g L e c p (twice d e f p) := by
  have step := tr.step port.adj mv
  have adj : Adj g f p := ⟨pf.symm,u,port.atF,up⟩
  have use := step.step adj (A.wideMove step port wide (laneIn hp) adj)
  rw [Function.update_of_ne (laneNe hp)] at use
  exact use

theorem Return.noSingleSpare (R : Return g L e c d u f v h X b)
    (A : Span g L k e c) (wide : ¬ Narrow g L e c f)
    (hp : p ∈ lanes g L e c) (pf : p ≠ f) (port : Port g e u p) : False := by
  have ph : p ≠ h := fun eq => (R.apart A).1 (eq ▸ port.atF)
  have nx : p ∉ X := fun h => ph ((R.pair h port.adj).resolve_left pf)
  have same := R.untouched p nx (laneNe hp)
  have first := A.doubleSlide R.start R.source R.openAt wide hp port.atF pf
  have last := A.doubleSlide R.done R.source (R.both A).2 wide hp port.atF pf
  apply R.other
  have help : ∀ j, Adj g p j → j ≠ e → twice b e f p j = twice d e f p j := by
    intro j pj je
    by_cases jf : j = f
    · simp [twice,jf,same]
    have out : j ∉ X := by
      intro jx
      obtain ⟨np,x,xp,xj⟩ := pj
      by_cases xe : x ∈ g e
      · have xu := port.only xe xp
        subst x
        exact jf ((A.limit hp (R.path.sub R.path.first) (R.path.sub jx)
          port.atF R.source.atF xj pf).resolve_left np.symm)
      exact nx (R.closed j jx x xj xe _ hp xp)
    simp [twice,jf,je,R.untouched j out je]
  have eq := A.recover first last port help
  simpa [twice,R.source.adj.1] using eq

#print axioms Span.recover
#print axioms Return.noSingleSpare

end
end LECC.Hole
