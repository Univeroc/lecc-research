import LECC_HOLE_CORDJOIN

/-! # Closing the components without any free end -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c d : E → ℕ} {x y a b t : ℕ}

theorem Mesh.cycles (z : Mesh l r T ∅) (w : Labels l T P) : ∃ c, Ink l r P T ∅ c := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he|⟨i,hi⟩
    · subst T
      exact ⟨fun _ => 0,by constructor <;> simp [Safe]⟩
    have rr : Twins r T := by simpa using z.right
    obtain ⟨j,hj,ne,eq⟩ := rr.mate hi
    have sj := twoSub hi hj
    have pair := twinPair ne.symm eq
    have o : Mesh l r T {i,j} := ⟨sj,z.left,rr.rest sj pair⟩
    obtain ⟨S,k,p⟩ := o.draw (i := i) (by simp)
    have kj : k = j := (mem_singleton.mp ((mem_insert.mp p.last).resolve_left p.line.ends.2.2.symm))
    subst k
    have lt : T \ S ⊂ T := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨i,hi,fun h => (mem_sdiff.mp h).2 p.line.ends.1⟩
    have rs := p.rest o
    rw [sdiff_self] at rs
    obtain ⟨c,hc⟩ := ih _ lt rs (w.sub sdiff_subset)
    obtain ⟨x,hx,_⟩ := nextCol (w.two hi) 0
    obtain ⟨y,hy,ne',ok⟩ := (p.line.link (w.sub p.sub)).ask x hx
    have real := p.line.paint (w.sub p.sub) hx hy ok
    obtain ⟨d,hd,di,dj,_⟩ := p.join o real (c := c) (by rwa [sdiff_self])
    exact ⟨d,hd.shut sj (rr.off sj pair) (safePair _ (by rw [di,dj]; exact ne'.symm))⟩

theorem Mesh.two (z : Mesh l r T {i,j}) (w : Labels l T P) :
    ∃ S, Part l r T {i,j} S i j ∧
      ∀ x y, Realize l r P S i j x y → Realize l r P T i j x y := by
  obtain ⟨S,k,p⟩ := z.draw (i := i) (by simp)
  have kj : k = j := mem_singleton.mp ((mem_insert.mp p.last).resolve_left p.line.ends.2.2.symm)
  subst k
  have rs := p.rest z
  rw [sdiff_self] at rs
  obtain ⟨c,hc⟩ := rs.cycles (w.sub sdiff_subset)
  refine ⟨S,p,?_⟩
  intro x y real
  obtain ⟨d,hd,di,dj,_⟩ := p.join z real (c := c) (by rwa [sdiff_self])
  exact ⟨d,hd,di,dj⟩

#print axioms Mesh.cycles
#print axioms Mesh.two

end
end LECC.Splice

