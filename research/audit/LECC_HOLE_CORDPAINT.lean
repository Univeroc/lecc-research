import LECC_HOLE_DYES

/-! # The path constraint is sufficient, including paths on one left star -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c d : E → ℕ} {x y a b t : ℕ}


def Realize (l : E → U) (r : E → V) (P : E → Finset ℕ) (S : Finset E)
    (i j : E) (x y : ℕ) := ∃ c, Ink l r P S {i,j} c ∧ c i = x ∧ c j = y

theorem Cord.paint (p : Cord l r S i j) (w : Labels l S P) (hx : x ∈ P i) (hy : y ∈ P j)
    (cover : (p.link w).covers x y) : Realize l r P S i j x y := by
  induction p generalizing x with
  | @one i j ne eq =>
    have ij := w.eq (i := i) (j := j) (by simp) (by simp) eq
    have xy : x ≠ y := by
      intro same
      obtain ⟨a,ha,na⟩ := nextCol (w.two (i := i) (by simp)) x
      apply na
      apply (cover (t := a) ?_).elim id (fun t => t.trans same.symm)
      apply passes.mpr
      refine ⟨ha,?_⟩
      intro e he
      rcases mem_insert.mp he with e|e
      · rwa [e]
      rwa [mem_singleton.mp e,← ij]
    let d (e : E) := if e = i then x else y
    have di : d i = x := by simp [d]
    have dj : d j = y := by simp [d,ne.symm]
    refine ⟨d,⟨?_,safePair _ (by rwa [di,dj]),by simp [Safe]⟩,di,dj⟩
    intro e he
    rcases mem_insert.mp he with h|h
    · rwa [h,di]
    rwa [mem_singleton.mp h,dj]
  | @more i k n j S ne eq kn er al ar tail ih =>
    have wi := w.two (i := i) (by simp)
    have ik := w.eq (i := i) (j := k) (by simp) (by simp) eq
    obtain ⟨b,hb,nb⟩ := nextCol wi x
    have wk : b ∈ P k := ik ▸ hb
    have ws := w.sub (show S ⊆ {i,k} ∪ S from subset_union_right)
    have ok : ∀ ⦃t⦄, (∀ e ∈ S, t ∈ P e) → t = b → t = y := by
      intro t ht tb
      subst t
      apply Or.resolve_left (cover (t := b) ?_) nb
      apply passes.mpr
      refine ⟨hb,?_⟩
      intro e he
      rcases mem_union.mp he with h|h
      · rcases mem_insert.mp h with h|h
        · rwa [h]
        rwa [mem_singleton.mp h]
      exact ht e h
    obtain ⟨a,ha,na,cv⟩ := tail.propagate ws hy ok
    obtain ⟨c,good,cn,cj⟩ := ih ws ha hy cv
    let d (e : E) := if e = i then x else if e = k then b else c e
    have di : d i = x := by simp [d]
    have dk : d k = b := by simp [d,ne.symm]
    have ss (e) (he : e ∈ S) : d e = c e := by
      have ni : e ≠ i := fun ei => al (i := i) (by simp) he (congrArg l ei.symm)
      have nk : e ≠ k := fun ek => al (i := k) (by simp) he (congrArg l ek.symm)
      simp [d,ni,nk]
    have safe := good.keep ss
    have dn := (ss n tail.ends.1).trans cn
    refine ⟨d,⟨?_,(safePair _ (by rw [di,dk]; exact nb.symm)).add safe.left al,?_⟩,
      di,(ss j tail.ends.2.1).trans cj⟩
    · intro e he
      rcases mem_union.mp he with h|h
      · rcases mem_insert.mp h with h|h
        · rwa [h,di]
        rwa [mem_singleton.mp h,dk]
      exact safe.listed h
    rw [tail.middle ne al]
    exact (safePair _ (by rw [dk,dn]; exact na.symm)).add safe.right ar

#print axioms Cord.paint

end
end LECC.Splice

