import LECC_HOLE_CORDCYCLE

/-! # Colours at a loop and at the bridge between two loops -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c d : E → ℕ} {x y a b t : ℕ}

variable {A B C D : Finset ℕ} {p q s u v z : ℕ}
variable {X Y Z : Link}

def Link.allows (Y : Link) (t : ℕ) := t ∉ Y.A ∨ t ∉ Y.B

theorem Link.run (Y : Link) (ok : Y.allows t) :
    ∃ u ∈ Y.A, ∃ v ∈ Y.B, Sep t u v ∧ Y.covers u v := by
  rcases ok with na|nb
  · obtain ⟨v,hv,nv⟩ := nextCol Y.cb t
    obtain ⟨u,hu,uv,cv⟩ := Y.flip.ask v hv
    exact ⟨u,hu,v,hv,⟨fun e => na (e.symm ▸ hu),nv.symm,uv⟩,fun _ h => (cv h).symm⟩
  obtain ⟨u,hu,nu⟩ := nextCol Y.ca t
  obtain ⟨v,hv,vu,cv⟩ := Y.ask u hu
  exact ⟨u,hu,v,hv,⟨nu.symm,fun e => nb (e.symm ▸ hv),vu.symm⟩,cv⟩

theorem Link.option (Y : Link) (ca : A.card = 2) (varied : A = Y.A → A ≠ Y.B) :
    ∃ t ∈ A, Y.allows t := by
  by_contra no
  have both (t) (ht : t ∈ A) : t ∈ Y.A ∧ t ∈ Y.B :=
    ⟨by_contra fun ha => no ⟨t,ht,.inl ha⟩,by_contra fun hb => no ⟨t,ht,.inr hb⟩⟩
  apply varied
  · exact eq_of_subset_of_card_le (fun _ ht => (both _ ht).1) (by rw [Y.ca,ca])
  exact eq_of_subset_of_card_le (fun _ ht => (both _ ht).2) (by rw [Y.cb,ca])

theorem Link.bridge (X Y Z : Link)
    (vary : X.A = Y.A → X.A ≠ Y.B) (vary' : X.B = Z.A → X.B ≠ Z.B)
    (free : ∀ ⦃t⦄, t ∈ X.M → Y.allows t ∨ Z.allows t) :
    ∃ x ∈ X.A, ∃ y ∈ X.B, Y.allows x ∧ Z.allows y ∧ X.covers x y := by
  obtain ⟨x,hx,ax⟩ := Y.option X.ca vary
  obtain ⟨y,hy,ay⟩ := Z.option X.cb vary'
  by_cases ok : X.covers x y
  · exact ⟨x,hx,y,hy,ax,ay,ok⟩
  unfold Link.covers at ok
  push Not at ok
  obtain ⟨t,ht,tx,ty⟩ := ok
  rcases free ht with a|a
  · refine ⟨t,X.ma ht,y,hy,a,ay,?_⟩
    intro u hu
    have m := X.mb hu
    rwa [twoMem X.cb (X.mb ht) hy ty,mem_insert,mem_singleton] at m
  refine ⟨x,hx,t,X.mb ht,ax,a,?_⟩
  intro u hu
  have m := X.ma hu
  rwa [twoMem X.ca hx (X.ma ht) tx.symm,mem_insert,mem_singleton] at m

theorem Link.tail (X Y : Link) (ha : a ∈ X.A)
    (vary : X.B = Y.A → X.B ≠ Y.B)
    (free : ∀ ⦃t⦄, t ∈ X.M → t ≠ a → Y.allows t) :
    ∃ y ∈ X.B, Y.allows y ∧ X.covers a y := by
  obtain ⟨y,hy,ay⟩ := Y.option X.cb vary
  by_cases ok : X.covers a y
  · exact ⟨y,hy,ay,ok⟩
  unfold Link.covers at ok
  push Not at ok
  obtain ⟨t,ht,ta,_⟩ := ok
  refine ⟨t,X.mb ht,free ht ta,?_⟩
  intro u hu
  have m := X.ma hu
  rwa [twoMem X.ca ha (X.ma ht) ta.symm,mem_insert,mem_singleton] at m

#print axioms Link.bridge
#print axioms Link.tail

end
end LECC.Splice

