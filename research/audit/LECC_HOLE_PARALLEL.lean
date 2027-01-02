import LECC_HOLE_TWIN

/-! # No second reachable edge can have exactly the endpoints of the starting hole -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

theorem Span.noParallel (A : Span g L k e c)
    (hp : p ∈ lanes g L e c) (par : g p = g e) : False := by
  obtain ⟨⟨u,w⟩,eq⟩ := Sym2.mk_surjective (g e)
  change s(u,w) = g e at eq
  obtain ⟨f,pf,mv⟩ := A.pickPort (.start) (show u ∈ g e by simp [← eq])
  obtain ⟨v,h,X,b,R⟩ := A.rotate (.start) pf mv
  have up : u ∈ g p := par.symm ▸ R.source.atE
  have vp : v ∈ g p := par.symm ▸ R.target.atE
  have fp : f ≠ p := fun he => (R.apart A).2 (he.symm ▸ vp)
  have hp' : h ≠ p := fun he => (R.apart A).1 (he.symm ▸ up)
  let N (j : E) := if j = p then ({c f,c h} : Finset ℕ) else room g L e c j
  have large (j) (lj : j ∈ lanes g L e c) : 2 ≤ (N j).card := by
    unfold N
    split
    · rw [card_pair R.distinct.symm]
    exact A.ins.roomSize A.base (laneIn lj)
  obtain ⟨a,good⟩ := A.rows.solve large
  have ca : a p = c f ∨ a p = c h := by
    have h := good.1 _ hp
    simpa [N] using h
  have ap : a p ∈ room g L e c e := by
    rcases ca with h|h
    · rw [h]; exact R.start.stays R.openAt
    rw [h]; exact R.start.stays (R.both A).1
  have diff : a p ≠ c p := by
    rcases ca with h1|h1
    · rw [h1]; exact R.start.ne A.base R.source.adj.1.symm (laneNe hp)
        ⟨fp,u,R.source.atF,up⟩
    rw [h1]; exact R.start.ne A.base R.target.adj.1.symm (laneNe hp)
      ⟨hp',v,R.target.atF,vp⟩
  let d := Function.update a p (c p)
  have stay (j) (lj : j ∈ lanes g L e c) : d j ∈ room g L e c j := by
    by_cases he : j = p
    · subst j
      rw [show d p = c p from Function.update_self ..]
      exact R.start.legal A.base (laneNe hp)
    rw [show d j = a j from Function.update_of_ne he ..]
    simpa [N,he] using good.1 _ lj
  have free (j) (lj : j ∈ lanes g L e c) (adj : Adj g p j) : d p ≠ d j := by
    rw [show d p = c p from Function.update_self ..]
    have aej : Adj g e j := ⟨(laneNe lj).symm,par ▸ adj.2⟩
    exact fun h => R.avoidTwin A hp par lj adj.1.symm aej (h.symm ▸ stay _ lj)
  have old : Valid g (lanes g L e c) (room g L e c) d := by
    refine ⟨stay,?_⟩
    intro i li j lj adj
    by_cases ip : i = p
    · subst i; exact free _ lj adj
    by_cases jp : j = p
    · subst j; exact (free _ li (flip adj)).symm
    simp only [d,Function.update_of_ne ip,Function.update_of_ne jp]
    exact good.2 i li j lj adj
  apply A.ins.nofit A.base
  refine ⟨_,old.add ap ?_⟩
  intro j hj
  obtain ⟨rj,ej⟩ := nbrMem.mp hj
  by_cases jp : j = p
  · simpa [d,jp] using diff
  rw [show d j = a j from Function.update_of_ne jp ..]
  exact good.2 p hp j (mem_erase.mpr ⟨ej.1.symm,rj⟩)
    ⟨Ne.symm jp,par.symm ▸ ej.2⟩

theorem Span.asPort (A : Span g L k e c) (hi : i ∈ lanes g L e c)
    (ue : u ∈ g e) (ui : u ∈ g i) : Port g e u i := by
  obtain ⟨x,ix,xu⟩ := A.ends ui
  refine ⟨ue,x,?_,ix⟩
  intro xe
  obtain ⟨v,ev,_⟩ := A.ends ue
  rw [ev,Sym2.mem_iff] at xe
  exact A.noParallel hi (by rw [ix,ev,xe.resolve_left xu])

theorem Span.twoAtRoot (A : Span g L k e c) (tr : Travel g L e c e d) :
    (moves g L e d).card ≤ 2 := by
  obtain ⟨⟨u,w⟩,eq⟩ := Sym2.mk_surjective (g e)
  change s(u,w) = g e at eq
  obtain ⟨f,pf,mv⟩ := A.pickPort tr (show u ∈ g e by simp [← eq])
  obtain ⟨v,h,X,b,R⟩ := A.rotate tr pf mv
  have sub : moves g L e d ⊆ ({d f,d h} : Finset ℕ) := by
    intro t ht
    obtain ⟨j,hj⟩ := occupied A.ins.bad (tr.near A.base) (mem_filter.mp ht).1
    obtain ⟨ad,rfl⟩ := blockerMem.mp hj
    have lj := mem_erase.mpr ⟨ad.1.symm,tr.there ad ht⟩
    obtain ⟨_,x,xe,xj⟩ := ad
    rcases R.openPair A (A.asPort lj xe xj) ht with he|he <;> simp [he]
  exact (card_le_card sub).trans card_le_two

#print axioms Span.noParallel
#print axioms Span.twoAtRoot

end
end LECC.Hole
