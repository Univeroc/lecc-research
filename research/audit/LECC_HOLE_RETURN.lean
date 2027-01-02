import LECC_HOLE_TRACE

/-! # A rotation along a path avoiding the two original endpoints -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

structure Return (g : E → Sym2 V) (L : E → Finset ℕ) (e : E)
    (c d : E → ℕ) (u : V) (f : E) (v : V) (h : E) (X : Finset E) (b : E → ℕ) : Prop where
  start : Travel g L e c e d
  source : Port g e u f
  openAt : d f ∈ moves g L e d
  path : Strand g e (lanes g L e c) u f h v X
  target : Port g e v h
  diff : h ≠ f
  done : Travel g L e c e b
  took : b h = d f
  other : b f ≠ d f
  untouched : ∀ j, j ∉ X → j ≠ e → b j = d j
  reverseAt : b h ∈ moves g L e b
  same : ∃ x y, x ∉ g e ∧ y ∉ g e ∧ g f = s(u,x) ∧ g h = s(v,y) ∧
    wall g L e c x = wall g L e c y

theorem Span.rotate (A : Span g L k e c) (tr : Travel g L e c e d)
    (p : Port g e u f) (mv : d f ∈ moves g L e d) :
    ∃ v h X b, Return g L e c d u f v h X b := by
  obtain ⟨w,ow,eq⟩ := p.far
  let all := (lanes g L e c).powerset.filter fun X =>
    ∃ i x a, Trace g L e c d u w f i x X a
  have seed := firstTrace tr p.atE ow eq mv
  have init : {f} ∈ all := mem_filter.mpr ⟨mem_powerset.mpr seed.path.sub,f,w,_,seed⟩
  obtain ⟨X,hX,m⟩ := exists_max_image all Finset.card ⟨_,init⟩
  obtain ⟨_,h,v,a,P⟩ := mem_filter.mp hX
  have ve : v ∈ g e := by
    by_contra nv
    obtain ⟨j,y,b,nj,ext⟩ := P.advance A nv
    have mem : insert j X ∈ all := mem_filter.mpr ⟨mem_powerset.mpr ext.path.sub,j,y,b,ext⟩
    have le := m _ mem
    rw [card_insert_of_notMem nj] at le
    omega
  obtain ⟨y,oy,hy⟩ := show ∃ y, y ∉ g e ∧ g h = s(v,y) from by
    obtain ⟨y,either⟩ := P.rear
    exact ⟨y,either.resolve_right fun q => q.1 ve⟩
  have target : Port g e v h := ⟨ve,y,oy,hy⟩
  have yh : y ∈ g h := by simp [hy]
  have align := P.align y yh oy
  have safe : a e ∉ wall g L e c y := by
    rw [align,P.held]
    exact tr.notWall A.base (laneIn (P.path.sub P.path.first)) p.adj.1.symm (by simp [eq])
  have go := A.moveOfFar P.reached oy yh target.atF ve startMem target.adj.1.symm safe
  have hf : h ≠ f := fun h => P.backOff h ve
  refine ⟨v,h,X,_,tr,p,mv,P.path,target,hf,P.reached.step (flip target.adj) go,?_,?_,?_,?_,
    ⟨w,y,ow,oy,eq,hy,align.symm⟩⟩
  · rw [Function.update_self,P.held]
  · rw [Function.update_of_ne hf.symm]
    exact P.changed hf
  · intro j nj je
    rw [Function.update_of_ne (show j ≠ h from fun h => nj (h.symm ▸ P.path.last))]
    exact P.untouched j nj je
  · rw [Function.update_self]
    exact slideBack (P.reached.near A.base) (flip target.adj)

theorem Return.closed (R : Return g L e c d u f v h X b) :
    Saturated g e (lanes g L e c) X := R.path.endSeal R.target.atE

theorem Return.pair (R : Return g L e c d u f v h X b)
    (ji : j ∈ X) (adj : Adj g e j) : j = f ∨ j = h := by
  obtain ⟨_,x,xe,xj⟩ := adj
  exact (R.path.anchor _ ji _ xj xe).imp And.left And.left

theorem Return.fresh (R : Return g L e c d u f v h X b)
    (adj : Adj g e j) (jf : j ≠ f) (jh : j ≠ h) : b j = d j :=
  R.untouched _ (fun hj => jh ((R.pair hj adj).resolve_left jf)) adj.1.symm

theorem Return.partner {p' : E → ℕ} (R : Return g L e c d u f v h X b)
    (S : Return g L e c s x j y i Y p') (hj : j ∈ X) :
    i = f ∨ i = h :=
  R.pair ((S.path.follow _ R.closed hj) S.path.last) S.target.adj

#print axioms Span.rotate
#print axioms Return.partner

end
end LECC.Hole
