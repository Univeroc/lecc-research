import LECC_OMIT_PAINT

/-! # A single degree-one end and a remote pair of incident edges -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}

variable {ρ ξ η : E → E} {p : E → ℕ}

def Solo (g : E → Sym2 V) (H : Finset E) (r : E) (v : V) : Prop :=
  v ∈ g r ∧ ∀ i ∈ H, v ∈ g i → i = r

def JointEnd (g : E → Sym2 V) (e x y : E) : Prop :=
  ∃ v, v ∈ g e ∧ v ∈ g x ∧ v ∈ g y

structure Gate (g : E → Sym2 V) (H : Finset E) (e r x y : E) : Prop where
  root : r ∈ H
  low : ∃ v, v ∈ g e ∧ Solo g H r v
  left : x ∈ H
  right : y ∈ H
  link : Adj g x y
  high : JointEnd g e x y
  cover : nb g H e ⊆ {r,x,y}

theorem Gate.rev (G : Gate g H e r x y) : Gate g H e r y x := by
  obtain ⟨v,ve,vx,vy⟩ := G.high
  exact ⟨G.root,G.low,G.right,G.left,LECC.PaletteBlocks.rev G.link,⟨v,ve,vy,vx⟩,
    by rw [pair_comm y x]; exact G.cover⟩

theorem Matching.noTriple (m : Matching g A) (n : Matching g B)
    (xi : x ∈ A ∪ B) (yi : y ∈ A ∪ B) (zi : z ∈ A ∪ B)
    (xy : Adj g x y) (xz : Adj g x z) (yz : Adj g y z) : False := by
  rcases mem_union.mp xi with xa | xb
  · have yb := (mem_union.mp yi).resolve_left fun t => m _ xa _ t xy
    have zb := (mem_union.mp zi).resolve_left fun t => m _ xa _ t xz
    exact n _ yb _ zb yz
  have ya := (mem_union.mp yi).resolve_right fun t => n _ xb _ t xy
  have za := (mem_union.mp zi).resolve_right fun t => n _ xb _ t xz
  exact m _ ya _ za yz

theorem Solo.leaf (s : Solo g H r v) (m : Matching g A) (n : Matching g B)
    (sub : H ⊆ A ∪ B) (rh : r ∈ H) : (nb g H r).card ≤ 1 := by
  let w := Sym2.Mem.other s.1
  have other (x) (hx : x ∈ nb g H r) : w ∈ g x := by
    obtain ⟨xh,nx,u,ur,ux⟩ := mem_nb.mp hx
    rw [← Sym2.other_spec s.1,Sym2.mem_iff] at ur
    rcases ur with rfl | eq
    · exact False.elim (nx (s.2 _ xh ux).symm)
    change u = w at eq
    exact eq ▸ ux
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xh,rx⟩ := mem_nb.mp hx
  obtain ⟨yh,ry⟩ := mem_nb.mp hy
  by_contra ne
  exact m.noTriple n (sub rh) (sub xh) (sub yh) rx ry ⟨ne,w,other _ hx,other _ hy⟩

theorem Run.noParallel (go : Run g H R S h) (m : Matching g A) (n : Matching g B)
    (sub : H ⊆ A ∪ B) (sol : ∀ r ∈ R, r ∈ H ∧ ∃ v, Solo g H r v)
    (xs : x ∈ S) (yh : y ∈ H) (xy : Adj g x y) : g x ≠ g y := by
  intro same
  let X := H \ {x,y}
  have roots : R ⊆ X := by
    intro r hr
    obtain ⟨rh,v,vr,one⟩ := sol _ hr
    refine mem_sdiff.mpr ⟨rh,?_⟩
    intro p
    rcases mem_insert.mp p with rfl | u
    · exact xy.1 (one _ yh (same ▸ vr)).symm
    rw [mem_singleton] at u
    subst r
    exact xy.1 (one _ (go.sub xs) (same.symm ▸ vr))
  have closed : Closed g H X := by
    intro i hi j jh ij
    obtain ⟨ih,out⟩ := mem_sdiff.mp hi
    have ix : i ≠ x := fun eq => out (mem_insert.mpr (.inl eq))
    have iy : i ≠ y := fun eq => out (mem_insert.mpr (.inr (mem_singleton.mpr eq)))
    refine mem_sdiff.mpr ⟨jh,?_⟩
    intro p
    obtain ⟨_,v,vi,vj⟩ := ij
    have vx : v ∈ g x := by
      rcases mem_insert.mp p with rfl | q
      · exact vj
      rw [mem_singleton] at q
      exact same.symm ▸ (show v ∈ g y from q ▸ vj)
    exact m.noTriple n (sub ih) (sub (go.sub xs)) (sub yh)
      ⟨ix,v,vi,vx⟩ ⟨iy,v,vi,same ▸ vx⟩ xy
  exact (mem_sdiff.mp (go.reach X roots closed xs)).2 (mem_insert_self ..)

theorem JointEnd.unique (one : JointEnd g e x y) (two : JointEnd g f x y)
    (m : Matching g D) (ed : e ∈ D) (fd : f ∈ D) (ne : g x ≠ g y) : e = f := by
  obtain ⟨v,ve,vx,vy⟩ := one
  obtain ⟨u,uf,ux,uy⟩ := two
  by_cases eq : v = u
  · exact m.ends ed fd ve (eq.symm ▸ uf)
  exact False.elim (ne (Sym2.eq_of_ne_mem eq vx ux vy uy))

#print axioms Solo.leaf
#print axioms Run.noParallel
#print axioms JointEnd.unique

end
end LECC.OmitRows
