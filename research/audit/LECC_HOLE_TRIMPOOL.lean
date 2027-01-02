import LECC_HOLE_TRIMSTEP

/-! # Layers reachable through one fixed pair type -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {R R' : V → Prop} {d : ℕ}


def Uniform (r : E → V) (G : Finset E) (P : E → Finset ℕ) (C : Finset ℕ) (Z : V) :=
  ∀ ⦃e⦄, e ∈ G → r e = Z → P e = C

/-- Always use the initial missing edges to define the next layer. -/
def layer (l : E → U) (r : E → V) (G T : Finset E) (P : E → Finset ℕ)
    (X : V) (C : Finset ℕ) : ℕ → V → Prop
  | 0, Z => Z = X
  | n+1, Z => layer l r G T P X C n Z ∨
      ∃ i ∈ G, ∃ j ∈ G, P i = C ∧ j ∉ T ∧ l i = l j ∧ r j = Z ∧ layer l r G T P X C n (r i)

theorem layer.next (h : layer l r G T P X C d Z) : layer l r G T P X C (d+1) Z := by
  rw [layer]
  exact .inl h

structure Moved (l : E → U) (r : E → V) (G T N : Finset E) (P : E → Finset ℕ)
    (Y Z : V) (C : Finset ℕ) (R : V → Prop) : Prop where
  trim : Trim l r G N Z Y
  same : ∀ ⦃i⦄, (P i ≠ C ∨ ¬R (r i)) → (i ∈ T ↔ i ∈ N)

theorem Moved.sub (m : Moved l r G T N P Y Z C R) (ss : ∀ v, R v → R' v) :
    Moved l r G T N P Y Z C R' :=
  ⟨m.trim,fun i h => m.same (h.imp_right fun n t => n (ss (r i) t))⟩

theorem Moved.add (m : Moved l r G T N P Y (r i) C R)
    (b : Board l r G P) (hi : i ∈ G) (hj : j ∈ G) (eq : l i = l j)
    (pi : P i = C) (nj : j ∉ T) (ri : R (r i)) (rj : ¬R (r j))
    (ss : ∀ v, R v → R' v) (hit : R' (r j)) :
    Moved l r G T (insert j (N.erase i)) P Y (r j) C R' := by
  have nj' : j ∉ N := fun jn => nj ((m.same (.inr rj)).mpr jn)
  have pj := (b.lab.eq hi hj eq).symm.trans pi
  refine ⟨m.trim.step b hi rfl hj nj' eq,?_⟩
  intro e he
  have ni : e ≠ i := by
    intro h
    subst e
    exact he.elim (· pi) (· (ss _ ri))
  have ne : e ≠ j := by
    intro h
    subst e
    exact he.elim (· pj) (· hit)
  simpa [mem_erase,ni,ne] using (m.sub ss).same he

theorem Moved.change (m : Moved l r G T N P Y Z C R) (xz : X ≠ Z)
    (pure : ∀ v, R v → v ≠ X → v ≠ Z → Uniform r G P C v) (d : Trim l r G T X Y) :
    Shift r P T N X Y Z C := by
  refine ⟨xz,m.trim.ne.symm,fun _ ne => m.same (.inl ne),?_⟩
  intro i j ti ni ix iz tj eq
  have outside : ¬R (r j) := fun h => ni (pure _ (eq.symm ▸ h) ix iz (d.sub ti) rfl)
  exact (m.same (.inr outside)).mp tj

#print axioms Moved.add
#print axioms Moved.change

end
end LECC.Splice

