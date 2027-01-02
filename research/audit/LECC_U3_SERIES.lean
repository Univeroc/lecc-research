import LECC_U3_TWIN

/-!
# A strict shortening when two consecutive two-port pieces exchange two colours

An unconditional statement about the lists of two actual graphs. We may
rename the second graph by one permutation of the colour names. Ordinary
row names are independent of the list colours. A single connecting edge
can then be used in place of a four-edge connection.
-/

open LECC.General LECC.Twin Finset
namespace LECC.Series
variable {V W E D : Type} {g : E → Sym2 V} {h : D → Sym2 W}
  {a b : V} {u v : W} {L : E → Finset ℕ} {M : D → Finset ℕ}
  {x y r t e z i j w l n : ℕ}

def paint (L : E → Finset ℕ) (f : Equiv.Perm ℕ) (d : E) := (L d).map f.toEmbedding

theorem back (f : Equiv.Perm ℕ) (x y : ℕ)
    (p : Realizes g a b (paint L f) (f x) (f y)) :
    Realizes g a b L x y := by
  obtain ⟨c,⟨ok,dx,dy,xy⟩,mem⟩ := p
  refine ⟨f.symm ∘ c,⟨?_,?_,?_,?_⟩,?_⟩
  · intro d d' adj
    exact f.symm.injective.ne (ok d d' adj)
  · intro d hd same
    exact dx d hd (by simpa [Function.comp] using congrArg f same)
  · intro d hd same
    exact dy d hd (by simpa [Function.comp] using congrArg f same)
  · exact fun eq bad => xy eq (congrArg f bad)
  · intro d
    obtain ⟨m,hm,hm'⟩ := mem_map.mp (mem d)
    change f m = c d at hm'
    rw [Function.comp_apply,← hm',Equiv.symm_apply_apply]
    exact hm

/-- Common forbidden output e, and another forbidden output r on row y. -/
def Corner (R : ℕ → ℕ → Prop) (x y r e : ℕ) := ¬R x e ∧ ¬R y e ∧ ¬R y r

/-- A pair of rows forced to r,t in the triple r,t,e. -/
structure Forces (R : ℕ → ℕ → Prop) (x y r t e : ℕ) : Prop where
  xy : x ≠ y
  rt : r ≠ t
  re : r ≠ e
  te : t ≠ e
  first : Corner R x y r e
  second : Corner R y x t e

variable {R S : ℕ → ℕ → Prop}

theorem Forces.reverse (h : Forces R x y r t e) : Forces R y x t r e :=
  ⟨h.xy.symm,h.rt.symm,h.te,h.re,h.second,h.first⟩

theorem Corner.relabel (h : Corner (Realizes g a b L) x y r e)
    (f : Equiv.Perm ℕ) :
    Corner (Realizes g a b (paint L f)) (f x) (f y) (f r) (f e) :=
  ⟨fun p => h.1 (back f _ _ p),fun p => h.2.1 (back f _ _ p),
   fun p => h.2.2 (back f _ _ p)⟩

theorem Forces.relabel (h : Forces (Realizes g a b L) x y r t e)
    (f : Equiv.Perm ℕ) :
    Forces (Realizes g a b (paint L f)) (f x) (f y) (f r) (f t) (f e) :=
  ⟨f.injective.ne h.xy,f.injective.ne h.rt,f.injective.ne h.re,f.injective.ne h.te,
   h.first.relabel f,h.second.relabel f⟩

/-- Prescribing the images of three different natural numbers. -/
theorem perm3 (xy : x ≠ y) (xr : x ≠ r) (yr : y ≠ r)
    (ij : i ≠ j) (iw : i ≠ w) (jw : j ≠ w) :
    ∃ f : Equiv.Perm ℕ, f x = i ∧ f y = j ∧ f r = w := by
  let f := Equiv.swap x i
  have hx : f x = i := Equiv.swap_apply_left _ _
  let p := f.trans (Equiv.swap (f y) j)
  have px : p x = i := by
    have h : i ≠ f y := hx ▸ f.injective.ne xy
    change Equiv.swap (f y) j (f x) = i
    rw [hx,Equiv.swap_apply_of_ne_of_ne h ij]
  have py : p y = j := Equiv.swap_apply_left _ _
  refine ⟨p.trans (Equiv.swap (p r) w),?_,?_,Equiv.swap_apply_left _ _⟩
  · have h : i ≠ p r := px ▸ p.injective.ne xr
    change Equiv.swap (p r) w (p x) = i
    rw [px,Equiv.swap_apply_of_ne_of_ne h iw]
  · have h : j ≠ p r := py ▸ p.injective.ne yr
    change Equiv.swap (p r) w (p y) = j
    rw [py,Equiv.swap_apply_of_ne_of_ne h jw]

/-- A fourth image need only avoid one value. -/
theorem avoid4 (xy : x ≠ y) (xr : x ≠ r) (yr : y ≠ r)
    (ij : i ≠ j) (iw : i ≠ w) (jw : j ≠ w)
    (zr : z ≠ r) (zx : z = x → i ≠ e) (zy : z = y → j ≠ e) :
    ∃ f : Equiv.Perm ℕ, f x = i ∧ f y = j ∧ f r = w ∧ f z ≠ e := by
  obtain ⟨p,hx,hy,hr⟩ := perm3 xy xr yr ij iw jw
  by_cases hz : p z = e
  · have ie : i ≠ e := by
      intro eq
      exact zx (p.injective (by rw [hz,hx,eq])) eq
    have je : j ≠ e := by
      intro eq
      exact zy (p.injective (by rw [hz,hy,eq])) eq
    have we : w ≠ e := by
      intro eq
      exact zr (p.injective (by rw [hz,hr,eq]))
    let b := i + j + w + e + 1
    have ib : i ≠ b := by unfold b; omega
    have jb : j ≠ b := by unfold b; omega
    have wb : w ≠ b := by unfold b; omega
    have eb : b ≠ e := by unfold b; omega
    refine ⟨p.trans (Equiv.swap e b),?_,?_,?_,?_⟩
    · simp only [Equiv.trans_apply,hx,Equiv.swap_apply_of_ne_of_ne ie ib]
    · simp only [Equiv.trans_apply,hy,Equiv.swap_apply_of_ne_of_ne je jb]
    · simp only [Equiv.trans_apply,hr,Equiv.swap_apply_of_ne_of_ne we wb]
    · simpa only [Equiv.trans_apply,hz,Equiv.swap_apply_left] using eb
  exact ⟨p,hx,hy,hr,hz⟩

theorem alignSide (p : Forces R x y r t e) (q : Forces (Realizes h u v M) r t y x z)
    (rx : r ≠ x) (ry : r ≠ y) :
    ∃ f : Equiv.Perm ℕ, f z ≠ e ∧ r ≠ f z ∧
      Corner (Realizes h u v (paint M f)) x y r (f z) := by
  have xy := p.xy
  have rt := p.rt
  have te := p.te
  have xz := q.te
  have yz := q.re
  by_cases yes : t ≠ y ∧ (z = r → x ≠ e) ∧ (z = t → y ≠ e)
  · obtain ⟨f,fr,ft,fy,fe⟩ := avoid4 rt ry yes.1 xy rx.symm ry.symm
      yz.symm yes.2.1 yes.2.2
    have cc := q.first.relabel f
    rw [fr,ft,fy] at cc
    exact ⟨f,fe,fy ▸ f.injective.ne yz,cc⟩
  have no : t ≠ x ∧ (z = t → x ≠ e) ∧ (z = r → y ≠ e) := by grind
  obtain ⟨f,ft,fr,fx,fe⟩ := avoid4 rt.symm no.1 rx xy rx.symm ry.symm
    xz.symm no.2.1 no.2.2
  have cc := q.second.relabel f
  rw [ft,fr,fx] at cc
  exact ⟨f,fe,fx ▸ f.injective.ne xz,cc⟩

variable [Fintype V] [Fintype W] [Fintype E] [Fintype D]

theorem clash (sm : Small 3 n) (less : Fintype.card E + Fintype.card D + 3 < n)
    (ng : ∀ d, ¬ (g d).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (rg : Rows g a b 3 i j) (rh : Rows h u v 3 w l) (diff : i ≠ j ∨ w ≠ l)
    (lg : ∀ d, (L d).card = 3) (lh : ∀ d, (M d).card = 3)
    (xy : x ≠ y) (re : r ≠ e) (rz : r ≠ z) (ez : e ≠ z)
    (p : Corner (Realizes g a b L) x y r e)
    (q : Corner (Realizes h u v M) x y r z) : False := by
  have ht : ({r,e,z} : Finset ℕ).card = 3 := card_eq_three.mpr ⟨r,e,z,re,rz,ez,rfl⟩
  have hq := mixedThree (Q := {r,e,z}) sm less ng nh cg ch rg rh diff lg lh xy
    (by
      intro c hc
      simp only [mem_insert,mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨Or.inr q.2.2,Or.inl p.2.2⟩
      · exact ⟨Or.inl p.1,Or.inl p.2.1⟩
      · exact ⟨Or.inr q.2.1,Or.inr q.1⟩)
  omega

/-- When the first tracked colour exits the two-element input set,
a valid two-piece three-edge joint would strictly shorten the bad instance. -/
theorem outside (sm : Small 3 n) (less : Fintype.card E + Fintype.card D + 3 < n)
    (ng : ∀ d, ¬ (g d).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (rg : Rows g a b 3 i j) (rh : Rows h u v 3 w l)
    (lg : ∀ d, (L d).card = 3) (lh : ∀ d, (M d).card = 3)
    (p : Forces (Realizes g a b L) x y r t e)
    (q : Forces (Realizes h u v M) r t y x z)
    (rx : r ≠ x) (ry : r ≠ y) : i = j ∧ w = l := by
  obtain ⟨f,ne,rf,c⟩ := alignSide p q rx ry
  have lhc (d) : (paint M f d).card = 3 := by rw [paint,card_map,lh]
  by_contra bad
  exact clash sm less ng nh cg ch rg rh (by omega) lg lhc p.xy p.re rf ne.symm p.first c

#print axioms back
#print axioms avoid4
#print axioms alignSide
#print axioms clash
#print axioms outside

end LECC.Series