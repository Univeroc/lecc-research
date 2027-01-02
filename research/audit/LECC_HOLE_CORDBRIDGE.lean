import LECC_HOLE_CORDTAIL

/-! # Two trivalent ends cannot be obstructed by two loops -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c d : E → ℕ} {x y a b t : ℕ}
variable {A B : Finset E} {u v w s z : ℕ}


structure Stuck (l : E → U) (r : E → V) (T : Finset E) (P : E → Finset ℕ)
    (A B : Finset E) : Prop where
  mesh : Mesh l r T (A ∪ B)
  lab : Labels l T P
  dis : Disjoint A B
  ca : A.card = 3
  cb : B.card = 3
  va : Varied P A
  vb : Varied P B
  miss : ∀ t, Miss P A t ∨ Miss P B t
  bad : ∀ c, Ink l r P T (A ∪ B) c → Different A c → Different B c → False

theorem Stuck.symm (s : Stuck l r T P A B) : Stuck l r T P B A := by
  refine ⟨by rw [union_comm]; exact s.mesh,s.lab,s.dis.symm,s.cb,s.ca,s.vb,s.va,
    fun t => (s.miss t).symm,?_⟩
  intro c ok b a
  rw [union_comm] at ok
  exact s.bad c ok a b

theorem Trio.without (f : Trio A i j k) (dj : Disjoint A B) :
    (A ∪ B) \ {j,k} = insert i B := by
  ext e
  rw [mem_sdiff,mem_union,f.mem]
  have nj : j ∉ B := disjoint_left.mp dj f.second
  have nk : k ∉ B := disjoint_left.mp dj f.third
  have ⟨_,_,_,_⟩ := f
  simp only [mem_insert,mem_singleton]
  grind

theorem Trio.remove (f : Trio A i j k) (nb : e ∉ A) :
    insert e A \ {e,i} = ({j,k} : Finset E) := by
  have ⟨_,_,_,_⟩ := f
  have ej : e ≠ j := fun h => nb (h.symm ▸ f.second)
  have ek : e ≠ k := fun h => nb (h.symm ▸ f.third)
  ext m
  rw [mem_sdiff,mem_insert,f.mem]
  simp only [mem_insert,mem_singleton]
  grind

theorem Stuck.cross (s : Stuck l r T P A B)
    (q : Part l r T (A ∪ B) D k m) (hk : k ∈ A) : m ∈ B := by
  by_contra mb
  have hm := (mem_union.mp q.last).resolve_right mb
  obtain ⟨i,t⟩ := Trio.after s.ca hk hm q.line.ends.2.2
  have f := t.rot.rot
  have w := s.lab
  have z' := q.rest s.mesh
  have so := f.without s.dis
  rw [so] at z'
  have w' := w.sub (show T \ D ⊆ T from sdiff_subset)
  obtain ⟨S,j,p⟩ := z'.draw (i := i) (by simp)
  have hj := (mem_insert.mp p.last).resolve_left p.line.ends.2.2.symm
  obtain ⟨n,e,g⟩ := Trio.around s.cb hj
  have nb : i ∉ B := disjoint_left.mp s.dis f.first
  have so' := g.remove nb
  have z'' := p.rest z'
  rw [so'] at z''
  have w'' := w'.sub (show (T \ D) \ S ⊆ T \ D from sdiff_subset)
  obtain ⟨H,h,join⟩ := z''.two w''
  have pass : ∀ ⦃t⦄, t ∈ (p.link w').M → (q.link w).allows t ∨ (h.link w'').allows t := by
    intro t ht
    rcases s.miss t with miss|miss
    · exact .inl (f.lacks miss ((p.link w').ma ht))
    exact .inr (g.lacks miss ((p.link w').mb ht))
  obtain ⟨x,hx,y,hy,ax,ay,ok⟩ := (p.link w').bridge (q.link w) (h.link w'')
    (f.varied s.va) (g.varied s.vb) pass
  obtain ⟨a,ha,b,hb,xab,ab⟩ := (q.link w).run ax
  obtain ⟨u,hu,v,hv,yuv,uv⟩ := (h.link w'').run ay
  obtain ⟨c,vc,cn,ce⟩ := join u v (h.paint w'' hu hv uv)
  obtain ⟨d,vd,di,dj,old⟩ := p.join z' (p.paint w' hx hy ok) (c := c) (by rwa [so'])
  rw [so'] at old
  have right := g.colors yuv dj ((old n (by simp)).trans cn) ((old e (by simp)).trans ce)
  obtain ⟨b',vb,bk,bm,keep⟩ := q.join s.mesh (q.paint w ha hb ab) (c := d) (by rwa [so])
  rw [so] at keep
  exact s.bad b' vb (f.colors xab ((keep i (by simp)).trans di) bk bm)
    (right.keep (fun j hj => keep j (mem_insert_of_mem hj)))

#print axioms Stuck.cross

end
end LECC.Splice

