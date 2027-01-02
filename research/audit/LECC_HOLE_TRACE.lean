import LECC_HOLE_STRAND

/-! # Extending a vacancy along one run of the two rows -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

structure Port (g : E → Sym2 V) (e : E) (u : V) (f : E) : Prop where
  atE : u ∈ g e
  far : ∃ w, w ∉ g e ∧ g f = s(u,w)

omit [Fintype E] in
theorem Port.atF (p : Port g e u f) : u ∈ g f := by
  obtain ⟨w,_,eq⟩ := p.far
  simp [eq]

omit [Fintype E] in
theorem Port.adj (p : Port g e u f) : Adj g e f := by
  obtain ⟨w,ow,eq⟩ := p.far
  exact ⟨fun h => ow (by rw [h,eq]; simp),u,p.atE,p.atF⟩

omit [Fintype E] in
theorem Port.only (p : Port g e u f) (ve : v ∈ g e) (vf : v ∈ g f) : v = u := by
  obtain ⟨w,ow,eq⟩ := p.far
  rw [eq,Sym2.mem_iff] at vf
  exact vf.resolve_right fun h => ow (h ▸ ve)

structure Trace (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c d : E → ℕ)
    (u w : V) (f i : E) (x : V) (X : Finset E) (b : E → ℕ) : Prop where
  origin : Travel g L e c e d
  path : Strand g e (lanes g L e c) u f i x X
  reached : Travel g L e c i b
  held : b e = d f
  changed : i ≠ f → b f ≠ d f
  untouched : ∀ j, j ∉ X → j ≠ e → b j = d j
  rear : ∃ y, y ∉ g e ∧ g i = s(x,y) ∨ x ∉ g e ∧ g i = s(x,y)
  align : ∀ z ∈ g i, z ∉ g e → wall g L e c z = wall g L e c w
  backOff : i = f → x ∉ g e

theorem firstTrace
    (tr : Travel g L e c e d) (ue : u ∈ g e) (ow : w ∉ g e) (eq : g f = s(u,w))
    (mv : d f ∈ moves g L e d) :
    Trace g L e c d u w f f w {f} (Function.update d e (d f)) := by
  have port : Port g e u f := ⟨ue,w,ow,eq⟩
  have go := tr.step port.adj mv
  have hf : f ∈ lanes g L e c := mem_erase.mpr ⟨port.adj.1.symm,go.here⟩
  refine ⟨tr,Strand.beginning ue hf eq ow,go,Function.update_self ..,
    fun n => (n rfl).elim,fun _ _ je => Function.update_of_ne je ..,
    ⟨u,.inr ⟨ow,eq.trans Sym2.eq_swap⟩⟩,?_,fun _ => ow⟩
  intro z hz oz
  rw [eq,Sym2.mem_iff] at hz
  rw [hz.resolve_left fun a => oz (a.symm ▸ ue)]

theorem Trace.advance (P : Trace g L e c d u w f i x X b)
    (A : Span g L k e c) (ox : x ∉ g e) :
    ∃ j y b', j ∉ X ∧ Trace g L e c d u w f j y (insert j X) b' := by
  obtain ⟨j,hj,ij,xj,mv⟩ := A.directAt P.reached P.path.whereAt
  have nj : j ∉ X := fun h => ij (P.path.front ox j h xj).symm
  have je : j ≠ e := fun a => ox (a ▸ xj)
  have lj : j ∈ lanes g L e c := mem_erase.mpr ⟨je,hj⟩
  obtain ⟨y,eq,yx⟩ := A.ends xj
  have a : Adj g i j := ⟨ij,x,P.path.whereAt,xj⟩
  refine ⟨j,y,_,nj,P.origin,P.path.advance A ox lj nj eq yx.symm,P.reached.step a mv,?_,?_,?_,
    ⟨x,.inl ⟨ox,eq.trans Sym2.eq_swap⟩⟩,?_,?_⟩
  · rw [Function.update_of_ne (laneNe (P.path.sub P.path.last)).symm,P.held]
  · intro _
    by_cases fi : f = i
    · subst i
      rw [Function.update_self,P.untouched _ nj je]
      exact (P.origin.ne A.base je (laneNe (P.path.sub P.path.first)) (flip a))
    rw [Function.update_of_ne fi]
    exact P.changed (Ne.symm fi)
  · intro z out ze
    rw [Function.update_of_ne (show z ≠ i from
      fun h => out (mem_insert_of_mem (h.symm ▸ P.path.last)))]
    exact P.untouched _ (fun h => out (mem_insert_of_mem h)) ze
  · intro z hz oz
    rw [eq,Sym2.mem_iff] at hz
    have al := P.align x P.path.whereAt ox
    rcases hz with rfl | rfl
    · exact al
    rw [← al]
    exact Subset.antisymm (A.sameWall hj (eq.trans Sym2.eq_swap) oz ox)
      (A.sameWall hj eq ox oz)
  · exact fun jf => (nj (jf.symm ▸ P.path.first)).elim

#print axioms Trace.advance

end
end LECC.Hole
