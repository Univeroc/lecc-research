import LECC_HOLE_CENTERBAND

/-! # Every open alternating path from a terminal ends at the centre -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {A B L : Finset U} {x y v : U}
variable {K I J' : Finset E} {w : U} {α β γ : ℕ}


theorem splitTwo (l : E → U) (sub : M ⊆ K)
    (hi : i ∈ K) (hj : j ∈ K) (ij : i ≠ j) (eq : l i = l j)
    (ck : (pile l K (l i)).card = 2) (cm : (pile l M (l i)).card = 1) :
    i ∈ M ↔ j ∉ M := by
  constructor
  · exact fun mi mj => ij (card_le_one.mp cm.le _ (atPile.mpr ⟨mi,rfl⟩) _
      (atPile.mpr ⟨mj,eq.symm⟩))
  intro nj
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (pile l M (l i)).card by omega)
  obtain ⟨mm,me⟩ := atPile.mp hm
  have same := eq_of_subset_of_card_le (twoSub (S := pile l K (l i)) (i := i) (j := j)
    (atPile.mpr ⟨hi,rfl⟩) (atPile.mpr ⟨hj,eq.symm⟩)) (by rw [card_pair ij,ck])
  have t : m ∈ ({i,j} : Finset E) := by rw [same]; exact atPile.mpr ⟨sub mm,me⟩
  rcases mem_insert.mp t with h|h
  · exact h ▸ mm
  exact (nj (mem_singleton.mp h ▸ mm)).elim

def Alternates (l : E → U) (K M : Finset E) :=
  ∀ ⦃i j⦄, i ∈ K → j ∈ K → i ≠ j → l i = l j → (i ∈ M ↔ j ∉ M)

theorem Alternates.sub (a : Alternates l K M) (s : S ⊆ K) : Alternates l S M :=
  fun _ _ hi hj => a (s hi) (s hj)

theorem Band.altR (d : Band l r G M K u) : Alternates r K M :=
  fun _ _ hi hj ne eq => splitTwo r d.redIn hi hj ne eq (d.right _ (inImage r (d.sub hi)))
    (d.red.right _ (inImage r (d.sub hi)))

theorem Band.altL (d : Band l r G M K u) : Alternates l (K \ endsAt l G K u) M := by
  intro i j hi hj ne eq
  exact splitTwo l d.redIn (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 ne eq
    (d.inner hi).2.2.1 (d.inner hi).2.2.2

theorem Cord.opposite (h : Cord r l S i j) (a : Alternates r S M)
    (b : Alternates l (S \ {i,j}) M) : i ∈ M ↔ j ∉ M := by
  induction h with
  | @one i j ne eq => exact a (by simp) (by simp) ne eq
  | @more i k n j S ne eq kn er al ar tail ih =>
    rw [tail.middle ne al] at b
    have first := a (by simp) (by simp) ne eq
    have mid := b (by simp) (by simp) kn er
    have last := ih (a.sub subset_union_right) (b.sub subset_union_right)
    exact first.trans ((not_congr mid).trans (not_not.trans last))

structure Arm (l : E → U) (r : E → V) (G K : Finset E) (u v : U)
    (S : Finset E) (i j : E) : Prop where
  path : Part r l K (endsAt l G K u) S i j
  left : l i = v
  right : l j = u
  tip : v ∈ tips l G

theorem Band.arm (d : Band l r G M K u) (h : v ∈ tips l G) :
    ∃ S i j, Arm l r G K u v S i j := by
  obtain ⟨i,ki,li⟩ := d.openTip h
  have tip : l i ∈ tips l G := li.symm ▸ h
  obtain ⟨S,j,p⟩ := d.mesh.draw (endAt.mpr ⟨ki,.inr tip⟩)
  have opp := p.line.opposite (d.altR.sub p.sub) (d.altL.sub p.inner)
  have jm : j ∈ M := by_contra (fun n => d.blueTip tip (opp.mpr n))
  have lj := (endAt.mp p.last).2.resolve_right (fun t => d.blueTip t jm)
  exact ⟨S,i,j,p,li,lj,h⟩

#print axioms Band.arm

end
end LECC.Splice

