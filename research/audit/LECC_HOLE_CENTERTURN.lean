import LECC_HOLE_CENTERARM

/-! # First variation of a left list along an alternating arm -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {A B L : Finset U} {x y v : U}
variable {K I J' : Finset E} {w : U} {α β γ : ℕ}


def Stable (l : E → U) (S D : Finset E) :=
  ∀ ⦃i j⦄, i ∈ S → j ∈ S → l i = l j → (i ∈ D ↔ j ∈ D)

def StableOff (r : E → V) (S D : Finset E) (X : V) :=
  ∀ ⦃i j⦄, i ∈ S → j ∈ S → r i = r j → r i ≠ X → (i ∈ D ↔ j ∈ D)

structure Turn (l : E → U) (r : E → V) (S M : Finset E) (P : E → Finset ℕ)
    (i j : E) (D : Finset E) (X : V) : Prop where
  sub : D ⊆ S
  yes : i ∈ D
  no : j ∉ D
  left : Stable l (S \ {i,j}) D
  right : StableOff r S D X
  split : ∃ e ∈ S, ∃ f ∈ S, r e = X ∧ r f = X ∧ e ∈ D ∧ f ∉ D ∧ (e ∈ M ↔ i ∈ M) ∧
    P e = P i ∧ P f ≠ P i

theorem Turn.first (h : Cord r l S i j) (hi : i ∈ S) (hk : k ∈ S)
    (ne : i ≠ k) (eq : r i = r k) (diff : P i ≠ P k) (M : Finset E) :
    Turn l r S M P i j {i} (r i) := by
  refine ⟨singleton_subset_iff.mpr hi,mem_singleton_self _,by simp [h.ends.2.2.symm],?_,?_,
    i,hi,k,hk,rfl,eq.symm,mem_singleton_self _,by simp [ne.symm],Iff.rfl,rfl,diff.symm⟩
  · intro e f he hf _
    simp only [mem_sdiff,mem_insert,mem_singleton] at *
    grind
  intro e f _ _ ef ex
  simp only [mem_singleton]
  grind

theorem Turn.extend (h : Cord r l S n j) (ne : i ≠ k)
    (al : Apart r {i,k} S) (ar : Apart l {k,n} (S \ {n,j}))
    (t : Turn l r S M P n j D X) (pn : P i = P n) (mn : i ∈ M ↔ n ∈ M) :
    Turn l r ({i,k} ∪ S) M P i j ({i,k} ∪ D) X := by
  obtain ⟨e,he,f,hf,ex,fx,ed,fd,em,pe,pf⟩ := t.split
  have none (m) (hm : m ∈ S) : m ∉ ({i,k} : Finset E) :=
    fun h => al h hm rfl
  have same (m) (hm : m ∈ S) : m ∈ {i,k} ∪ D ↔ m ∈ D :=
    ⟨fun u => (mem_union.mp u).resolve_left (none m hm),mem_union_right _⟩
  refine ⟨union_subset_union (Subset.refl _) t.sub,by simp,fun v => t.no
    ((same _ h.ends.2.1).mp v),?_,?_,e,mem_union_right _ he,f,mem_union_right _ hf,ex,fx,
    mem_union_right _ ed,fun v => fd ((same _ hf).mp v),em.trans mn.symm,pe.trans pn.symm,by rwa [pn]⟩
  · rw [h.middle ne al]
    have pair : ({k,n} : Finset E) ⊆ {i,k} ∪ D := twoSub (by simp) (mem_union_right _ t.yes)
    intro a b ha hb ab
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact iff_of_true (pair ha) (pair hb)
    · exact (ar ha hb ab).elim
    · exact (ar hb ha ab.symm).elim
    rw [same a (mem_sdiff.mp ha).1,same b (mem_sdiff.mp hb).1]
    exact t.left ha hb ab
  intro a b ha hb ab ax
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact iff_of_true (mem_union_left _ ha) (mem_union_left _ hb)
  · exact (al ha hb ab).elim
  · exact (al hb ha ab.symm).elim
  rw [same a ha,same b hb]
  exact t.right ha hb ab ax

theorem Cord.turn (h : Cord r l S i j) (a : Alternates r S M)
    (b : Alternates l (S \ {i,j}) M)
    (same : ∀ ⦃e f⦄, e ∈ S \ {i,j} → f ∈ S \ {i,j} → l e = l f → P e = P f)
    (diff : P i ≠ P j) : ∃ D X, Turn l r S M P i j D X := by
  induction h with
  | @one i j ne eq =>
    exact ⟨_,_,Turn.first (.one ne eq) (by simp) (by simp) ne eq diff M⟩
  | @more i k n j S ne eq kn er al ar tail ih =>
    by_cases pe : P i = P k
    · rw [tail.middle ne al] at b same
      have ik := a (by simp) (by simp) ne eq
      have nk := b (by simp) (by simp) kn er
      have mn : i ∈ M ↔ n ∈ M := ik.trans ((not_congr nk).trans not_not)
      have pn := pe.trans (same (by simp) (by simp) er)
      obtain ⟨D,X,t⟩ := ih (a.sub subset_union_right) (b.sub subset_union_right)
        (fun _ _ u v => same (mem_union_right _ u) (mem_union_right _ v))
        (fun x => diff (pn.trans x))
      exact ⟨_,_,t.extend tail ne al ar pn mn⟩
    exact ⟨_,_,Turn.first (.more ne eq kn er al ar tail) (by simp) (by simp) ne eq pe M⟩

#print axioms Cord.turn

end
end LECC.Splice

