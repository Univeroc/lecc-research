import LECC_HOLE_LINKDOUBLE

/-! # At least one request cannot be served at either end -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {A B C D : Finset ℕ} {p q s t u v x y z a b c d e f : ℕ}
variable {X Y Z : Link}

def Offers (X Y Z : Link) (a : ℕ) :=
  ∃ b c, Take X.A Y.A Z.A a b c ∧ ∀ e, Y.covers b e

theorem Link.side (h : ∀ e, X.covers b e) (ht : t ∈ X.M) : t = b :=
  (h (t+1) ht).resolve_right (by omega)

theorem Block.split (h : Block X Y Z) (sa : X.covers a d)
    (l : Offers X Y Z a) (r : Offers X.flip Z.flip Y.flip d) : False := by
  obtain ⟨b,c,lc,sb⟩ := l
  obtain ⟨f,e,rc,sf⟩ := r
  exact h.bad ⟨a,b,c,d,e,f,lc,rc.rev,sa,sb e,fun _ ht => (sf c ht).symm⟩

theorem Block.jointPart (h : Block X Y Z) (hd : d ∈ X.B) (sa : X.covers a d)
    (l : Offers X Y Z a) (sc : ∀ f, Z.covers t f) : t ∈ Z.M := by
  obtain ⟨b,c,lc,sb⟩ := l
  by_contra nt
  obtain ⟨e,f,rc⟩ := h.flip.clear.pick Y.cb Z.cb hd
  exact h.bad ⟨a,b,c,d,e,f,lc,rc,sa,sb e,
    fun _ ht => (nt (Link.side sc ht ▸ ht)).elim⟩

theorem Block.joint (h : Block X Y Z) (hd : d ∈ X.B) (sa : X.covers a d)
    (l : Offers X Y Z a) (r : Offers X Z Y a) : False := by
  obtain ⟨b,u,lu,sb⟩ := l
  obtain ⟨c,v,rv,sc⟩ := r
  by_cases bc : b = c
  · subst c
    have hy := h.rev.jointPart hd sa ⟨b,v,rv,sc⟩ sb
    have hz := h.jointPart hd sa ⟨b,u,lu,sb⟩ sc
    have db : d ≠ b := fun eq =>
      h.flip.clear hd (eq.symm ▸ Y.mb hy) (eq.symm ▸ Z.mb hz)
    by_cases dy : d ∈ Y.B
    · obtain ⟨f,hf,nf⟩ := nextCol Z.cb b
      apply h.rev.split sa ⟨b,v,rv,sc⟩
      exact ⟨b,f,⟨hd,Y.mb hy,hf,db,fun eq => h.flip.clear hd dy (eq.symm ▸ hf),nf.symm⟩,
        fun e _ ht => .inl (Link.side sb ht)⟩
    obtain ⟨e,he,ne⟩ := nextCol Y.cb b
    apply h.split sa ⟨b,u,lu,sb⟩
    exact ⟨b,e,⟨hd,Z.mb hz,he,db,fun eq => dy (eq.symm ▸ he),ne.symm⟩,
      fun f _ ht => .inl (Link.side sc ht)⟩
  obtain ⟨e,f,rc⟩ := h.flip.clear.pick Y.cb Z.cb hd
  exact h.bad ⟨a,b,c,d,e,f,⟨lu.1,lu.2.1,rv.2.1,lu.2.2.2.1,rv.2.2.2.1,bc⟩,
    rc,sa,sb e,sc f⟩

theorem Block.lost (h : Block X Y Z)
    (ha : a ∈ X.A) (hd : d ∈ X.B) (sa : X.covers a d) :
    (¬Offers X Y Z a ∧ ¬Offers X.flip Y.flip Z.flip d) ∨
    (¬Offers X Z Y a ∧ ¬Offers X.flip Z.flip Y.flip d) := by
  by_cases oy : Offers X Y Z a
  · exact .inr ⟨h.joint hd sa oy,h.split sa oy⟩
  by_cases ry : Offers X.flip Y.flip Z.flip d
  · exact .inr ⟨fun oz => h.rev.split sa oz ry,
      h.flip.joint ha (fun _ ht => (sa ht).symm) ry⟩
  exact .inl ⟨oy,ry⟩

#print axioms Block.lost

end
end LECC.Splice

