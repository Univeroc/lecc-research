import LECC_HOLE_CORDNOSHIFT

/-! # Leaving two incidences at every left vertex and all three at two right vertices -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}


theorem inImage (l : E → U) (hi : i ∈ G) : l i ∈ G.image l := mem_image.mpr ⟨i,hi,rfl⟩

theorem belongs (hi : i ∈ pile l G u) : u ∈ G.image l :=
  mem_image.mpr ⟨i,atPile.mp hi⟩

def tips (l : E → U) (G : Finset E) :=
  (G.image l).filter fun u => (pile l G u).card = 2

structure Board (l : E → U) (r : E → V) (G : Finset E) (P : E → Finset ℕ) : Prop where
  left : ∀ u ∈ G.image l, (pile l G u).card ≤ 3
  right : ∀ v ∈ G.image r, (pile r G v).card = 3
  three : (tips l G).card = 3
  lab : Labels l G P

structure Trim (l : E → U) (r : E → V) (G T : Finset E) (X Y : V) : Prop where
  sub : T ⊆ G
  left : ∀ u ∈ G.image l, (pile l T u).card = 2
  right : ∀ v ∈ G.image r, (pile r T v).card = if v = X ∨ v = Y then 3 else 2
  first : X ∈ G.image r
  last : Y ∈ G.image r
  ne : X ≠ Y

def Paintable (l : E → U) (r : E → V) (T : Finset E) (P : E → Finset ℕ) :=
  ∃ c, Ink l r P T ∅ c

def Denied (l : E → U) (r : E → V) (G : Finset E) (P : E → Finset ℕ) :=
  ∀ ⦃T X Y⦄, Trim l r G T X Y → ¬Paintable l r T P

namespace Trim

theorem swap (d : Trim l r G T X Y) : Trim l r G T Y X :=
  ⟨d.sub,d.left,fun v hv => by simp only [d.right v hv,or_comm],d.last,d.first,d.ne.symm⟩

theorem twins (d : Trim l r G T X Y) : Twins l T :=
  fun _ hi => d.left _ (inImage l (d.sub hi))

theorem top (d : Trim l r G T X Y) : (pile r T X).card = 3 := by
  rw [d.right X d.first,ite_eq_left (.inl rfl)]

theorem full (d : Trim l r G T X Y) (b : Board l r G P) : pile r T X = pile r G X :=
  eq_of_subset_of_card_le (pileSub _ _ d.sub) (by rw [d.top,b.right _ d.first])

theorem all (d : Trim l r G T X Y) (b : Board l r G P) (hi : i ∈ G) (eq : r i = X) :
    i ∈ T := by
  have t : i ∈ pile r T X := by rw [d.full b]; exact atPile.mpr ⟨hi,eq⟩
  exact (atPile.mp t).1

theorem separately (d : Trim l r G T X Y) : Disjoint (pile r T X) (pile r T Y) :=
  disjoint_left.mpr fun _ hx hy => d.ne ((atPile.mp hx).2.symm.trans (atPile.mp hy).2)

theorem mesh (d : Trim l r G T X Y) : Mesh l r T (ports r T X Y) := by
  refine ⟨fun _ hi => (memPorts.mp hi).1,d.twins,?_⟩
  intro i hi
  obtain ⟨ti,ni⟩ := mem_sdiff.mp hi
  have low : ¬ (r i = X ∨ r i = Y) := fun eq => ni (memPorts.mpr ⟨ti,eq⟩)
  have same : pile r (T \ ports r T X Y) (r i) = pile r T (r i) := by
    apply Subset.antisymm (pileSub r _ sdiff_subset)
    intro e he
    obtain ⟨te,eq⟩ := atPile.mp he
    exact atPile.mpr ⟨mem_sdiff.mpr ⟨te,fun h => low (eq ▸ (memPorts.mp h).2)⟩,eq⟩
  rw [same,d.right _ (inImage r (d.sub ti)),ite_eq_right low]

theorem fail (d : Trim l r G T X Y) (b : Board l r G P) (no : Denied l r G P)
    (vx : Varied P (pile r T X)) (vy : Varied P (pile r T Y))
    (empty : ∀ t, Miss P (pile r T X) t ∨ Miss P (pile r T Y) t) :
    Bad l r T P X Y := by
  refine ⟨d.mesh,b.lab.sub d.sub,d.separately,d.top,d.swap.top,vx,vy,empty,?_⟩
  intro c ok x y
  apply no d
  refine ⟨c,ok.shut d.mesh.sub ?_ ?_⟩
  · intro i j hi hj eq
    obtain ⟨tj,nj⟩ := mem_sdiff.mp hj
    exact nj (memPorts.mpr ⟨tj,eq ▸ (memPorts.mp hi).2⟩)
  intro i j hi hj eq cc
  obtain ⟨tj,_⟩ := memPorts.mp hj
  rcases mem_union.mp hi with h|h
  · exact x h (atPile.mpr ⟨tj,eq.symm.trans (atPile.mp h).2⟩) cc
  exact y h (atPile.mpr ⟨tj,eq.symm.trans (atPile.mp h).2⟩) cc

end Trim

#print axioms Trim.fail

end
end LECC.Splice

