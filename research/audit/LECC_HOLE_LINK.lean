import GeneralListEdgeColoringSpec

/-! # Two-element lists at the ends of three paths -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {A B C D : Finset ℕ} {p q s t u v x y z a b c d e f : ℕ}

theorem twoMem (ca : A.card = 2) (hp : p ∈ A) (hq : q ∈ A) (pq : p ≠ q) :
    A = {p,q} :=
  (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hp,singleton_subset_iff.mpr hq⟩)
    (by rw [ca,card_pair pq])).symm

theorem nextCol (ca : A.card = 2) (p : ℕ) : ∃ q ∈ A, q ≠ p :=
  exists_mem_ne (by omega) p

theorem restPair (ca : A.card = 2) (hp : p ∈ A) : ∃ q, q ≠ p ∧ A = {p,q} := by
  obtain ⟨q,hq,np⟩ := nextCol ca p
  exact ⟨q,np,twoMem ca hp hq np.symm⟩

theorem escape (ca : A.card = 2) (ne : A ≠ {p,q}) : ∃ r ∈ A, p ≠ r ∧ q ≠ r := by
  by_contra h
  apply ne
  apply eq_of_subset_of_card_le _ (card_le_two.trans ca.ge)
  intro r hr
  simp only [mem_insert,mem_singleton]
  by_contra n
  exact h ⟨r,hr,Ne.symm (not_or.mp n).1,Ne.symm (not_or.mp n).2⟩

theorem twoFree (ca : A.card = 2) (cb : B.card = 2) (ne : A ≠ B) (p : ℕ) :
    ∃ x ∈ A, ∃ y ∈ B, p ≠ x ∧ p ≠ y ∧ x ≠ y := by
  obtain ⟨x,hx,nx⟩ := nextCol ca p
  by_cases b : B = {p,x}
  · obtain ⟨y,hy,py,xy⟩ := escape ca (ne ∘ (·.trans b.symm))
    exact ⟨y,hy,x,by simp [b],py,nx.symm,xy.symm⟩
  obtain ⟨y,hy,py,xy⟩ := escape cb b
  exact ⟨x,hx,y,hy,nx.symm,py,xy⟩

/-- A and B are endpoint pairs. M consists of the colours present throughout. -/
structure Link where
  A : Finset ℕ
  B : Finset ℕ
  M : Finset ℕ
  ca : A.card = 2
  cb : B.card = 2
  ma : M ⊆ A
  mb : M ⊆ B

variable {X Y Z : Link}

def Link.covers (X : Link) (x y : ℕ) := ∀ ⦃t⦄, t ∈ X.M → t = x ∨ t = y

def Link.flip (X : Link) : Link := ⟨X.B,X.A,X.M,X.cb,X.ca,X.mb,X.ma⟩

def Sep (x y z : ℕ) := x ≠ y ∧ x ≠ z ∧ y ≠ z

def Take (X Y Z : Finset ℕ) (x y z : ℕ) := x ∈ X ∧ y ∈ Y ∧ z ∈ Z ∧ Sep x y z

def Solve (X Y Z : Link) :=
  ∃ a b c d e f, Take X.A Y.A Z.A a b c ∧ Take X.B Y.B Z.B d e f ∧
    X.covers a d ∧ Y.covers b e ∧ Z.covers c f

theorem Take.rot (h : Take A B C a b c) : Take B C A b c a :=
  ⟨h.2.1,h.2.2.1,h.1,h.2.2.2.2.2,h.2.2.2.1.symm,h.2.2.2.2.1.symm⟩

theorem Take.rev (h : Take A B C a b c) : Take A C B a c b :=
  ⟨h.1,h.2.2.1,h.2.1,h.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.2.symm⟩

theorem Solve.rot (h : Solve X Y Z) : Solve Y Z X := by
  obtain ⟨a,b,c,d,e,f,l,r,hx,hy,hz⟩ := h
  exact ⟨b,c,a,e,f,d,l.rot,r.rot,hy,hz,hx⟩

theorem Solve.rev (h : Solve X Y Z) : Solve X Z Y := by
  obtain ⟨a,b,c,d,e,f,l,r,hx,hy,hz⟩ := h
  exact ⟨a,c,b,d,f,e,l.rev,r.rev,hx,hz,hy⟩

theorem Solve.flip (h : Solve X Y Z) : Solve X.flip Y.flip Z.flip := by
  obtain ⟨a,b,c,d,e,f,l,r,hx,hy,hz⟩ := h
  exact ⟨d,e,f,a,b,c,r,l,fun _ ht => (hx ht).symm,fun _ ht => (hy ht).symm,
    fun _ ht => (hz ht).symm⟩

def Clear (A B C : Finset ℕ) := ∀ ⦃t⦄, t ∈ A → t ∈ B → t ∉ C

theorem Clear.rot (h : Clear A B C) : Clear B C A := fun _ hb hc ha => h ha hb hc

theorem Clear.rev (h : Clear A B C) : Clear A C B := fun _ ha hc hb => h ha hb hc

structure Block (X Y Z : Link) : Prop where
  va : X.A = Y.A → X.A ≠ Z.A
  vb : X.B = Y.B → X.B ≠ Z.B
  empty : ∀ ⦃t⦄, t ∈ X.A → t ∈ Y.A → t ∈ Z.A → t ∈ X.B → t ∈ Y.B → t ∉ Z.B
  bad : ¬ Solve X Y Z

theorem Block.rot (h : Block X Y Z) : Block Y Z X :=
  ⟨fun yz yx => h.va yx.symm (yx.symm.trans yz),fun yz yx => h.vb yx.symm (yx.symm.trans yz),
    fun _ b c a e f d => h.empty a b c d e f,fun ok => h.bad ok.rot.rot⟩

theorem Block.rev (h : Block X Y Z) : Block X Z Y :=
  ⟨fun xz xy => h.va xy xz,fun xz xy => h.vb xy xz,
    fun _ a c b d f e => h.empty a b c d e f,fun ok => h.bad ok.rev⟩

theorem Block.flip (h : Block X Y Z) : Block X.flip Y.flip Z.flip :=
  ⟨h.vb,h.va,fun _ d e f a b c => h.empty a b c d e f,fun ok => h.bad ok.flip⟩

#print axioms twoFree
#print axioms Block.flip

end
end LECC.Splice

