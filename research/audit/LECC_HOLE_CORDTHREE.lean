import LECC_HOLE_CORDBRIDGE

/-! # Three crossing paths give the two-row constraint -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c d : E → ℕ} {x y a b t : ℕ}
variable {A B : Finset E} {u v w s z : ℕ}


theorem Trio.off (t : Trio A i k n) (u : Trio B j m e) (dj : Disjoint A B) :
    ((A ∪ B) \ {i,j}) \ {k,m} = ({n,e} : Finset E) := by
  have ⟨_,_,_,_⟩ := t
  have ⟨_,_,_,_⟩ := u
  have nj : n ≠ j := fun h => disjoint_left.mp dj t.third (h.symm ▸ u.first)
  have nm : n ≠ m := fun h => disjoint_left.mp dj t.third (h.symm ▸ u.second)
  have ei : e ≠ i := fun h => disjoint_left.mp dj (h.symm ▸ t.first) u.third
  have ek : e ≠ k := fun h => disjoint_left.mp dj (h.symm ▸ t.second) u.third
  ext x
  simp only [mem_sdiff,mem_union,t.mem,u.mem,mem_insert,mem_singleton]
  grind

theorem Trio.filled (t : Trio A i k n) (h : Miss P A a)
    (hi : a ∈ P i) (hk : a ∈ P k) (hn : a ∈ P n) : False :=
  (t.lacks h hi).elim (· hk) (· hn)

theorem Stuck.blocks (s : Stuck l r T P A B)
    (t : Trio A i k n) (u : Trio B j m e)
    (p : Part l r T (A ∪ B) S i j)
    (q : Part l r (T \ S) ((A ∪ B) \ {i,j}) D k m)
    (h : Part l r ((T \ S) \ D) (((A ∪ B) \ {i,j}) \ {k,m}) H n e) :
    Block (p.link s.lab) ((q.before p).link s.lab)
      (((h.before q).before p).link s.lab) := by
  refine ⟨t.varied s.va,u.varied s.vb,?_,?_⟩
  · intro a ai ak an aj am ae
    rcases s.miss a with miss|miss
    · exact t.filled miss ai ak an
    exact u.filled miss aj am ae
  rintro ⟨x,y,z,a,b,f,⟨hx,hy,hz,xyz⟩,⟨ha,hb,hf,abf⟩,xa,yb,zf⟩
  have z' := p.rest s.mesh
  have z'' := q.rest z'
  have z''' := h.rest z''
  have eq := t.off u s.dis
  have ee : (((A ∪ B) \ {i,j}) \ {k,m}) \ {n,e} = ∅ := by simp [eq]
  rw [ee] at z'''
  have lab := ((s.lab.sub (show T \ S ⊆ T from sdiff_subset)).sub
    (show (T \ S) \ D ⊆ T \ S from sdiff_subset)).sub
    (show ((T \ S) \ D) \ H ⊆ (T \ S) \ D from sdiff_subset)
  obtain ⟨c,hc⟩ := z'''.cycles lab
  obtain ⟨d,hd,dn,de,_⟩ := h.join z''
    (((h.before q).before p).paint s.lab hz hf zf) (c := c) (by rwa [ee])
  obtain ⟨d',hh,dk,dm,old⟩ := q.join z' ((q.before p).paint s.lab hy hb yb) hd
  obtain ⟨g,hg,gi,gj,keep⟩ := p.join s.mesh (p.paint s.lab hx ha xa) hh
  have nn : n ∈ ((A ∪ B) \ {i,j}) \ {k,m} := by simp [eq]
  have en : e ∈ ((A ∪ B) \ {i,j}) \ {k,m} := by simp [eq]
  have gn := (keep n (mem_sdiff.mp nn).1).trans ((old n nn).trans dn)
  have ge := (keep e (mem_sdiff.mp en).1).trans ((old e en).trans de)
  exact s.bad g hg (t.colors xyz gi ((keep k q.first).trans dk) gn)
    (u.colors abf gj ((keep m q.last).trans dm) ge)

theorem Stuck.three (s : Stuck l r T P A B) :
    ∃ i j k m n e S D H, Trio A i k n ∧ Trio B j m e ∧
      ∃ (p : Part l r T (A ∪ B) S i j) (q : Part l r T (A ∪ B) D k m)
        (h : Part l r T (A ∪ B) H n e),
        Block (p.link s.lab) (q.link s.lab) (h.link s.lab) := by
  obtain ⟨i,k,n,t⟩ := Trio.any s.ca
  obtain ⟨S,j,p⟩ := s.mesh.draw (mem_union_left B t.first)
  have jb := s.cross p t.first
  have jk : k ≠ j := fun eq => disjoint_left.mp s.dis t.second (eq.symm ▸ jb)
  have jn : n ≠ j := fun eq => disjoint_left.mp s.dis t.third (eq.symm ▸ jb)
  have kk := mem_sdiff.mpr ⟨mem_union_left B t.second,show k ∉ ({i,j} : Finset E)
    by simp [t.ij.symm,jk]⟩
  obtain ⟨D,m,q⟩ := (p.rest s.mesh).draw kk
  have mb := s.cross (q.before p) t.second
  have mn : n ≠ m := fun eq => disjoint_left.mp s.dis t.third (eq.symm ▸ mb)
  have ns := mem_sdiff.mpr ⟨mem_union_left B t.third,show n ∉ ({i,j} : Finset E)
    by simp [t.ik.symm,jn]⟩
  have nn := mem_sdiff.mpr ⟨ns,show n ∉ ({k,m} : Finset E) by simp [t.jk.symm,mn]⟩
  obtain ⟨H,e,h⟩ := (q.rest (p.rest s.mesh)).draw nn
  have eb := s.cross ((h.before q).before p) t.third
  have mj := (mem_sdiff.mp q.last).2
  have ej := (mem_sdiff.mp (mem_sdiff.mp h.last).1).2
  have em := (mem_sdiff.mp h.last).2
  simp only [mem_insert,mem_singleton,not_or] at mj ej em
  have u := Trio.make s.cb jb mb eb (Ne.symm mj.2) (Ne.symm ej.2) (Ne.symm em.2)
  exact ⟨i,j,k,m,n,e,S,D,H,t,u,p,q.before p,(h.before q).before p,s.blocks t u p q h⟩

#print axioms Stuck.three

end
end LECC.Splice

