import LECC_HOLE_ARMCHOICE

/-! # Change of a matching along a single arm -/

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


structure Flip (l : E → U) (r : E → V) (G M K : Finset E) (u v : U)
    (R : Prop) (D : Finset E) (H : Finset V) : Prop where
  path : ∃ S i j, Arm l r G K u v S i j ∧ Choice l r S M i j R D H

namespace Flip
variable (d : Band l r G M K u) (a' : Flip l r G M K u v R D H₁)
include a'

theorem sub : D ⊆ K := by
  obtain ⟨_,_,_,a,c⟩ := a'.path
  exact c.sub.trans a.path.sub

theorem pool : H₁ ⊆ K.image r := by
  obtain ⟨_,_,_,a,c⟩ := a'.path
  exact c.pool.trans (image_mono r a.path.sub)

include d

theorem tip (e : E) (ke : e ∈ K) (vt : l e ∈ tips l G) :
    e ∈ D ↔ l e = v ∧ R := by
  obtain ⟨S,i,j,a,c⟩ := a'.path
  constructor
  · intro he
    have eq := a.hitTip d e (c.sub he) vt
    subst e
    exact ⟨a.left,c.use.mp he⟩
  rintro ⟨ev,yes⟩
  have low := (d.tip a.tip).1
  have eq := card_le_one.mp low.le e (atPile.mpr ⟨ke,ev⟩) i
    (atPile.mpr ⟨a.path.sub a.path.line.ends.1,a.left⟩)
  exact eq.symm ▸ c.use.mpr yes

theorem one : (pile l D u).card = 1 := by
  obtain ⟨S,i,j,a,c⟩ := a'.path
  rw [card_eq_one]
  refine ⟨j,?_⟩
  ext e
  rw [atPile,mem_singleton]
  exact ⟨fun ⟨he,eu⟩ => a.hitRoot d e (c.sub he) eu,fun ej =>
    ej.symm ▸ (show j ∈ D ∧ l j = u from ⟨c.end',a.right⟩)⟩

theorem inner : Stable l (K \ endsAt l G K u) D := by
  obtain ⟨S,i,j,a,c⟩ := a'.path
  have fwd (e f) (ke : e ∈ K \ endsAt l G K u) (kf : f ∈ K \ endsAt l G K u)
      (eq : l e = l f) (de : e ∈ D) : f ∈ D := by
    have se := c.sub de
    have sf := a.path.withRight d.mesh se (mem_sdiff.mp ke).2 (mem_sdiff.mp kf).1
      (mem_sdiff.mp kf).2 eq
    exact (c.inner (by rw [a.path.middle]; exact mem_sdiff.mpr ⟨se,(mem_sdiff.mp ke).2⟩)
      (by rw [a.path.middle]; exact mem_sdiff.mpr ⟨sf,(mem_sdiff.mp kf).2⟩) eq).mp de
  exact fun _ _ e f eq => ⟨fwd _ _ e f eq,fwd _ _ f e eq.symm⟩

theorem side (he : e ∈ K) (hf : f ∈ K) (eq : r e = r f) (n : r e ∉ H₁) :
    e ∈ D ↔ f ∈ D := by
  obtain ⟨S,i,j,a,c⟩ := a'.path
  constructor
  · intro de
    have se := c.sub de
    exact (c.side se (a.path.withLeft d.mesh se hf eq) eq n).mp de
  intro df
  have sf := c.sub df
  exact (c.side (a.path.withLeft d.mesh sf he eq.symm) sf eq n).mpr df

theorem high (he : e ∈ K) (n : r e ∈ H₁) : e ∈ D ↔ e ∈ M := by
  obtain ⟨S,i,j,a,c⟩ := a'.path
  obtain ⟨f,sf,eq⟩ := mem_image.mp (c.pool n)
  exact c.high (a.path.withLeft d.mesh sf he eq) n

theorem separate (b' : Flip l r G M K u w R' F H₂) (ne : v ≠ w) :
    Disjoint D F ∧ Disjoint H₁ H₂ ∧ Disjoint (D.image r) H₂ := by
  obtain ⟨S,i,j,a,c⟩ := a'.path
  obtain ⟨T,k,m,b,g⟩ := b'.path
  have apart := a.apart b d ne
  have dis : Disjoint (S.image r) (T.image r) := by
    apply disjoint_left.mpr
    intro x xs xt
    obtain ⟨e,he,ex⟩ := mem_image.mp xs
    obtain ⟨f,hf,fx⟩ := mem_image.mp xt
    exact apart he hf (ex.trans fx.symm)
  exact ⟨(apart.sub c.sub g.sub).dj,dis.mono c.pool g.pool,dis.mono (image_mono r c.sub) g.pool⟩

end Flip

#print axioms Flip.separate

end
end LECC.Splice

