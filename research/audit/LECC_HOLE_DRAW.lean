import LECC_HOLE_CORD

/-! # Following an open path through pairs of incidences -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c d : E → ℕ} {x y a b t : ℕ}


structure Mesh (l : E → U) (r : E → V) (T O : Finset E) : Prop where
  sub : O ⊆ T
  left : Twins l T
  right : Twins r (T \ O)

structure Part (l : E → U) (r : E → V) (T O S : Finset E) (i j : E) : Prop where
  line : Cord l r S i j
  sub : S ⊆ T
  doors : ∀ ⦃e⦄, e ∈ S → (e ∈ O ↔ e = i ∨ e = j)

theorem Part.first (p : Part l r T O S i j) : i ∈ O :=
  (p.doors p.line.ends.1).mpr (.inl rfl)

theorem Part.last (p : Part l r T O S i j) : j ∈ O :=
  (p.doors p.line.ends.2.1).mpr (.inr rfl)

theorem Part.inner (p : Part l r T O S i j) : S \ {i,j} ⊆ T \ O := by
  intro e he
  obtain ⟨hs,ne⟩ := mem_sdiff.mp he
  exact mem_sdiff.mpr ⟨p.sub hs,fun h => ne (by simpa using (p.doors hs).mp h)⟩

theorem Mesh.draw (z : Mesh l r T O) (hi : i ∈ O) : ∃ S j, Part l r T O S i j := by
  induction T using Finset.strongInductionOn generalizing O i with
  | _ T ih =>
    have ti := z.sub hi
    obtain ⟨k,tk,ki,eq⟩ := z.left.mate ti
    have sub := twoSub ti tk
    have pair := twinPair ki.symm eq
    by_cases ok : k ∈ O
    · refine ⟨{i,k},k,.one ki.symm eq,sub,?_⟩
      intro e he
      simp only [mem_insert,mem_singleton] at he
      grind
    have uk := mem_sdiff.mpr ⟨tk,ok⟩
    obtain ⟨n,un,nk,er⟩ := z.right.mate uk
    obtain ⟨tn,no⟩ := mem_sdiff.mp un
    let J := T \ {i,k}
    let H := insert n (O.erase i)
    have nj : n ∈ J := mem_sdiff.mpr ⟨tn,by
      simp only [mem_insert,mem_singleton]
      grind⟩
    have id : J \ H = (T \ O) \ {k,n} := by
      ext e
      simp only [J,H,mem_sdiff,mem_erase,mem_insert,mem_singleton]
      grind
    have sub' : H ⊆ J := by
      apply insert_subset_iff.mpr
      refine ⟨nj,?_⟩
      intro e he
      obtain ⟨en,eo⟩ := mem_erase.mp he
      exact mem_sdiff.mpr ⟨z.sub eo,by simp [en,show e ≠ k by grind]⟩
    have zh : Mesh l r J H :=
      ⟨sub',z.left.rest sub pair,by rw [id]; exact z.right.rest (twoSub uk un) (twinPair nk.symm er)⟩
    have lt : J ⊂ T :=
      (ssubset_iff_of_subset sdiff_subset).mpr ⟨i,ti,fun h => (mem_sdiff.mp h).2 (by simp)⟩
    obtain ⟨S,j,p⟩ := ih J lt zh (show n ∈ H by simp [H])
    have al := (z.left.off sub pair).sub (Subset.refl _) p.sub
    have subr := p.inner
    rw [id] at subr
    have ar := (z.right.off (twoSub uk un) (twinPair nk.symm er)).sub (Subset.refl _) subr
    have jj := p.last
    have nd := p.line.ends.2.2
    simp only [H,mem_insert,mem_erase] at jj
    refine ⟨{i,k} ∪ S,j,.more ki.symm eq nk.symm er al ar p.line,
      union_subset sub (p.sub.trans sdiff_subset),?_⟩
    intro e he
    rcases mem_union.mp he with u|u
    · simp only [mem_insert,mem_singleton] at u
      grind
    have w := p.doors u
    have a := p.sub u
    simp only [H,J,mem_insert,mem_erase,mem_sdiff,mem_singleton] at w a
    grind

#print axioms Mesh.draw

end
end LECC.Splice

