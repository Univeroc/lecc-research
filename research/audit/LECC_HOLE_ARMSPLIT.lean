import LECC_HOLE_CENTERTURN

/-! # Separating arms at a right vertex and locating a boundary turn -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {A B L : Finset U} {x y v : U}
variable {K I J' : Finset E} {w : U} {α β γ : ℕ}
variable {H₁ H₂ : Finset V} {R R' : Prop}


theorem Part.disjoint (a : Part l r T O S i j) (b : Part l r T O D k n)
    (z : Mesh l r T O) (hi : i ∉ D) : Disjoint S D := by
  have all := a.line.spread (fun i => i ∉ D) hi
    (fun _ _ h _ eq ne td => ne (b.withLeft z td (a.sub h) eq.symm))
    (fun _ _ h g eq ne td => ne (b.withRight z td (mem_sdiff.mp (a.inner g)).2
      (mem_sdiff.mp (a.inner h)).1 (mem_sdiff.mp (a.inner h)).2 eq.symm))
  exact disjoint_left.mpr fun _ he => all _ he

theorem Arm.apart (h : Arm l r G K u v S i j) (h' : Arm l r G K u w D k n)
    (d : Band l r G M K u) (ne : v ≠ w) : Apart r S D := by
  have endI := h.path.first
  have off : i ∉ D := by
    intro e
    rcases (h'.path.doors e).mp endI with eq|eq
    · exact ne (h.left.symm.trans ((congrArg l eq).trans h'.left))
    exact d.other h.tip (h.left.symm.trans ((congrArg l eq).trans h'.right))
  have dj := h.path.disjoint h'.path d.mesh off
  exact fun _ _ ts td eq => disjoint_left.mp dj
    (h.path.withLeft d.mesh ts (h'.path.sub td) eq) td

theorem Arm.hitTip (h : Arm l r G K u v S i j) (d : Band l r G M K u)
    (e : E) (he : e ∈ S) (ht : l e ∈ tips l G) : e = i := by
  have a := (h.path.doors he).mp (endAt.mpr ⟨h.path.sub he,.inr ht⟩)
  exact a.resolve_right (fun eq => d.other ht ((congrArg l eq).trans h.right))

theorem Arm.hitRoot (h : Arm l r G K u v S i j) (d : Band l r G M K u)
    (e : E) (he : e ∈ S) (ht : l e = u) : e = j := by
  have a := (h.path.doors he).mp (endAt.mpr ⟨h.path.sub he,.inl ht⟩)
  exact a.resolve_left (fun eq => d.other h.tip
    (h.left.symm.trans ((congrArg l eq.symm).trans ht)))

theorem Turn.either (w : Turn l r S M P i j D X) (p : Cord r l S i j)
    (a : Alternates r S M) (he : e ∈ S) (ex : r e = X) :
    e ∈ D ↔ (e ∈ M ↔ i ∈ M) := by
  obtain ⟨k,hk,n,hn,kx,nx,dk,dn,km,_,_⟩ := w.split
  have kn : k ≠ n := fun eq => dn (eq ▸ dk)
  have eq := kx.trans nx.symm
  rcases p.left.unique hk hn kn eq he (kx.trans ex.symm) with ek|en
  · rw [ek]; exact iff_of_true dk km
  have mn := a hk hn kn eq
  rw [en]
  exact iff_of_false dn (by grind)

theorem Turn.mixed (w : Turn l r S M P i j D X) (sub : S ⊆ G) :
    X ∈ S.image r ∧ Varied P (pile r G X) ∧ ∃ e ∈ pile r G X, P e = P i := by
  obtain ⟨k,hk,n,hn,kx,nx,_,_,_,pk,pn⟩ := w.split
  have kg := atPile.mpr ⟨sub hk,kx⟩
  have ng := atPile.mpr ⟨sub hn,nx⟩
  exact ⟨mem_image.mpr ⟨k,hk,kx⟩,fun D all =>
    pn ((all _ ng).trans ((all _ kg).symm.trans pk)),k,kg,pk⟩

#print axioms Arm.apart
#print axioms Turn.either

end
end LECC.Splice

