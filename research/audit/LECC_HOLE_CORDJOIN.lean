import LECC_HOLE_CORDPAINT

/-! # Separating and restoring a whole path -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c d : E → ℕ} {x y a b t : ℕ}


namespace Part

theorem boundary (p : Part l r T O S i j) : O \ {i,j} = O \ S := by
  ext e
  have a := @p.doors e
  have ⟨b,c,_⟩ := p.line.ends
  simp only [mem_sdiff,mem_insert,mem_singleton]
  grind

theorem middle (p : Part l r T O S i j) : S \ {i,j} = S \ O := by
  ext e
  have a := @p.doors e
  simp only [mem_sdiff,mem_insert,mem_singleton]
  grind

theorem restEq (p : Part l r T O S i j) :
    (T \ S) \ (O \ {i,j}) = (T \ O) \ (S \ {i,j}) := by
  rw [p.boundary,p.middle]
  ext e
  simp only [mem_sdiff]
  grind

theorem rest (p : Part l r T O S i j) (z : Mesh l r T O) :
    Mesh l r (T \ S) (O \ {i,j}) := by
  refine ⟨?_,z.left.rest p.sub p.line.left,?_⟩
  · rw [p.boundary]
    intro e he
    obtain ⟨eo,ns⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨z.sub eo,ns⟩
  rw [p.restEq]
  exact z.right.rest p.inner p.line.right

theorem before (p : Part l r (T \ D) (O \ {k,m}) S i j) (p₀ : Part l r T O D k m) :
    Part l r T O S i j := by
  refine ⟨p.line,p.sub.trans sdiff_subset,?_⟩
  intro e he
  rw [← p.doors he,p₀.boundary]
  exact ⟨fun eo => mem_sdiff.mpr ⟨eo,(mem_sdiff.mp (p.sub he)).2⟩,
    fun es => (mem_sdiff.mp es).1⟩

theorem join (p : Part l r T O S i j) (z : Mesh l r T O)
    (a : Realize l r P S i j x y)
    (b : Ink l r P (T \ S) (O \ {i,j}) c) :
    ∃ d, Ink l r P T O d ∧ d i = x ∧ d j = y ∧ ∀ e ∈ O \ {i,j}, d e = c e := by
  obtain ⟨q,hq,qi,qj⟩ := a
  let d (e) := if e ∈ S then q e else c e
  have s (e) (he : e ∈ S) : d e = q e := ite_eq_left he
  have o (e) (he : e ∈ T \ S) : d e = c e := ite_eq_right (mem_sdiff.mp he).2
  have u := hq.keep s
  have v := b.keep o
  refine ⟨d,⟨?_,?_,?_⟩,(s i p.line.ends.1).trans qi,
    (s j p.line.ends.2.1).trans qj,fun e he => o e ((p.rest z).sub he)⟩
  · intro e he
    by_cases es : e ∈ S
    · exact u.listed es
    exact v.listed (mem_sdiff.mpr ⟨he,es⟩)
  · have left := u.left.add v.left (z.left.off p.sub p.line.left)
    rwa [union_sdiff_of_subset p.sub] at left
  have right := v.right
  rw [p.restEq] at right
  have all := u.right.add right (z.right.off p.inner p.line.right)
  rwa [union_sdiff_of_subset p.inner] at all

end Part

theorem Ink.shut (z : Ink l r P T O c) (s : O ⊆ T)
    (a : Apart r O (T \ O)) (ok : Safe r O c) : Ink l r P T ∅ c := by
  have all := ok.add z.right a
  rw [union_sdiff_of_subset s] at all
  exact ⟨z.listed,z.left,by rwa [sdiff_empty]⟩

theorem Ink.plain (z : Ink l r P T ∅ c) : Safe r T c := by
  simpa using z.right

#print axioms Part.rest
#print axioms Part.join

end
end LECC.Splice

