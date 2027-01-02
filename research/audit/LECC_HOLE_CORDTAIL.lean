import LECC_HOLE_CORDSTAR

/-! # A path with fixed initial colour attached to a three-valent end -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c d : E → ℕ} {x y a b t : ℕ}
variable {A B : Finset E} {u v w s z : ℕ}


def Part.link (p : Part l r T O S i j) (w : Labels l T P) : Link :=
  p.line.link (w.sub p.sub)

theorem Part.paint (p : Part l r T O S i j) (w : Labels l T P)
    (hx : x ∈ P i) (hy : y ∈ P j) (ok : (p.link w).covers x y) :
    Realize l r P S i j x y := p.line.paint (w.sub p.sub) hx hy ok

theorem Mesh.tail (z : Mesh l r T (insert i A)) (w : Labels l T P)
    (ca : A.card = 3) (ni : i ∉ A) (ha : a ∈ P i)
    (vary : Varied P A) (free : ∀ t ∈ P i, t ≠ a → Miss P A t) :
    ∃ c, Ink l r P T (insert i A) c ∧ c i = a ∧ Different A c := by
  obtain ⟨S,j,p⟩ := z.draw (i := i) (by simp)
  have hj := (mem_insert.mp p.last).resolve_left p.line.ends.2.2.symm
  obtain ⟨k,m,f⟩ := Trio.around ca hj
  have so : insert i A \ {i,j} = ({k,m} : Finset E) := by
    have ⟨_,jk,jm,km⟩ := f
    ext e
    rw [mem_sdiff,mem_insert,f.mem]
    simp only [mem_insert,mem_singleton]
    have ik : i ≠ k := fun h => ni (h.symm ▸ f.second)
    have im : i ≠ m := fun h => ni (h.symm ▸ f.third)
    grind
  have z' := p.rest z
  rw [so] at z'
  have w' := w.sub (show T \ S ⊆ T from sdiff_subset)
  obtain ⟨D,q,join⟩ := z'.two w'
  have pass : ∀ ⦃t⦄, t ∈ (p.link w).M → t ≠ a → (q.link w').allows t := by
    intro t ht nt
    exact f.lacks (free t ((p.link w).ma ht) nt) ((p.link w).mb ht)
  obtain ⟨b,hb,allow,ab⟩ := (p.link w).tail (q.link w') ha (f.varied vary) pass
  obtain ⟨u,hu,v,hv,sep,hv'⟩ := (q.link w').run allow
  obtain ⟨c,ok,ck,cm⟩ := join u v (q.paint w' hu hv hv')
  obtain ⟨d,valid,di,dj,old⟩ := p.join z (p.paint w ha hb ab) (c := c) (by rwa [so])
  rw [so] at old
  exact ⟨d,valid,di,f.colors sep dj ((old k (by simp)).trans ck) ((old m (by simp)).trans cm)⟩

#print axioms Mesh.tail

end
end LECC.Splice

