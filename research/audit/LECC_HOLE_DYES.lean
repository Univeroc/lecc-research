import LECC_HOLE_DRAW

/-! # Colouring conventions for open subgraphs -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c d : E → ℕ} {x y a b t : ℕ}


def Safe (l : E → U) (T : Finset E) (c : E → ℕ) :=
  ∀ ⦃i j⦄, i ∈ T → j ∈ T → l i = l j → c i = c j → i = j

theorem Safe.sub (z : Safe l T c) (s : S ⊆ T) : Safe l S c :=
  fun _ _ u v => z (s u) (s v)

theorem Safe.keep (z : Safe l T c) (w : ∀ i ∈ T, d i = c i) : Safe l T d :=
  fun _ _ u v e a => z u v e (by rwa [← w _ u,← w _ v])

theorem Safe.add (z : Safe l T c) (s : Safe l S c) (a : Apart l T S) : Safe l (T ∪ S) c := by
  intro i j hi hj eq cc
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact z hi hj eq cc
  · exact (a hi hj eq).elim
  · exact (a hj hi eq.symm).elim
  exact s hi hj eq cc

theorem safePair (l : E → U) (ne : c i ≠ c j) : Safe l {i,j} c := by
  intro m n hm hn _ eq
  simp only [mem_insert,mem_singleton] at hm hn
  grind

structure Ink (l : E → U) (r : E → V) (P : E → Finset ℕ) (T O : Finset E)
    (c : E → ℕ) : Prop where
  listed : ∀ ⦃i⦄, i ∈ T → c i ∈ P i
  left : Safe l T c
  right : Safe r (T \ O) c

theorem Ink.keep (z : Ink l r P T O c) (w : ∀ i ∈ T, d i = c i) :
    Ink l r P T O d :=
  ⟨fun i hi => (w i hi).symm ▸ z.listed hi,z.left.keep w,
   z.right.keep (fun i hi => w i (mem_sdiff.mp hi).1)⟩

structure Labels (l : E → U) (T : Finset E) (P : E → Finset ℕ) : Prop where
  two : ∀ ⦃i⦄, i ∈ T → (P i).card = 2
  eq : ∀ ⦃i j⦄, i ∈ T → j ∈ T → l i = l j → P i = P j

theorem Labels.sub (z : Labels l T P) (s : S ⊆ T) : Labels l S P :=
  ⟨fun _ u => z.two (s u),fun _ _ u v => z.eq (s u) (s v)⟩

def through (P : E → Finset ℕ) (T : Finset E) (i : E) :=
  (P i).filter fun t => ∀ e ∈ T, t ∈ P e

theorem passes : t ∈ through P T i ↔ t ∈ P i ∧ ∀ e ∈ T, t ∈ P e := mem_filter

def Cord.link (p : Cord l r S i j) (w : Labels l S P) : Link :=
  ⟨P i,P j,through P S i,w.two p.ends.1,w.two p.ends.2.1,
   fun _ h => (passes.mp h).1,fun _ h => (passes.mp h).2 j p.ends.2.1⟩

theorem Cord.linkFirst (p : Cord l r S i j) (w : Labels l S P) (t : ℕ) :
    t ∈ (p.link w).M ↔ ∀ e ∈ S, t ∈ P e :=
  ⟨fun h => (passes.mp h).2,fun h => passes.mpr ⟨h i p.ends.1,h⟩⟩

theorem Cord.propagate (p : Cord l r S i j) (w : Labels l S P)
    (hy : y ∈ P j) (ok : ∀ ⦃t⦄, (∀ e ∈ S, t ∈ P e) → t = x → t = y) :
    ∃ a ∈ P i, a ≠ x ∧ (p.link w).covers a y := by
  by_cases has : ∃ a ∈ (p.link w).M, a ≠ y
  · obtain ⟨a,ha,ne⟩ := has
    have aj := (p.link w).mb ha
    refine ⟨a,(p.link w).ma ha,fun ax => ne (ok ((p.linkFirst w a).mp ha) ax),?_⟩
    intro t ht
    have hj : t ∈ P j := (p.link w).mb ht
    rw [twoMem (w.two p.ends.2.1) aj hy ne,mem_insert,mem_singleton] at hj
    exact hj
  obtain ⟨a,ha,ne⟩ := nextCol (w.two p.ends.1) x
  exact ⟨a,ha,ne,fun t ht => .inr (by_contra fun ny => has ⟨t,ht,ny⟩)⟩

#print axioms Cord.propagate

end
end LECC.Splice

