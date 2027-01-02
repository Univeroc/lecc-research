import LECC_ROW_LOSS

/-!
# Attaching the third row on the original graph

The hypothesis can be checked edge by edge. It allows mixed reasons for
success on the same row, and never quantifies over list colourings.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.RowReserve
noncomputable section
variable {V F R : Type} {a : F → Sym2 V} {b : R → Sym2 V}
    {A : F → Finset ℕ} {B : R → Finset ℕ}

def Matching (b : R → Sym2 V) : Prop :=
  ∀ e d v, v ∈ b e → v ∈ b d → e = d

def AtMostOneBoth (a : F → Sym2 V) (A : F → Finset ℕ) (v w : V) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Touch a A v x → Touch a A w x →
    Touch a A v y → Touch a A w y → x = y

/-- Only an end incident with an equal list needs to be checked. -/
def Mixed (a : F → Sym2 V) (A : F → Finset ℕ)
    (b : R → Sym2 V) (B : R → Finset ℕ) : Prop :=
  ∀ e v w, b e = s(v,w) → ∀ f, v ∈ a f → A f = B e →
    AtMostOneBoth a A v w (B e)

private theorem tripleFacts {v w : V} {S : Finset ℕ} {x : ℕ} (h : Triple a A v w S x) :
    x ∈ S ∧ ∃ z ∈ S, Touch a A w z ∧ x ≠ z := by
  obtain ⟨f,g,d,_,_,_,_,_,hw,y,z,_,_,hd,hx,_,hz,_,hne,_⟩ := h
  exact ⟨hx,z,hz,⟨d,hw,hd⟩,hne⟩

theorem mixedAvailable (ma : Matching b) (sizeA : ∀ f, (A f).card = 3)
    (sizeB : ∀ e, (B e).card = 3) (mix : Mixed a A b B) : Available a A b B := by
  intro v i hi
  by_contra fail
  have all (x : ℕ) (hx : x ∈ A i) : Demanded a A b B v x := by
    by_contra hn
    exact fail ⟨x,hx,hn⟩
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (A i).card by rw [sizeA]; decide)
  obtain ⟨e,w,he,_⟩ := all t ht
  have every (x : ℕ) (hx : x ∈ A i) : Triple a A v w (B e) x := by
    obtain ⟨d,u,hd,hx'⟩ := all x hx
    have eq : d = e := ma d e v (hd.symm ▸ Sym2.mem_mk_left v u)
      (he.symm ▸ Sym2.mem_mk_left v w)
    subst d
    have uw : u = w := Sym2.congr_right.mp (hd.symm.trans he)
    subst u
    exact hx'
  have sub : A i ⊆ B e := fun _ hx => (tripleFacts (every _ hx)).1
  have eq : A i = B e := eq_of_subset_of_card_le sub (by rw [sizeB, sizeA])
  have localTest := mix e v w he i hi eq
  obtain ⟨_,x,hx,wx,_⟩ := tripleFacts (every t ht)
  obtain ⟨_,y,hy,wy,xy⟩ := tripleFacts (every x (eq.symm ▸ hx))
  exact xy (localTest x hx y hy ⟨i,hi,eq.symm ▸ hx⟩ wx ⟨i,hi,eq.symm ▸ hy⟩ wy)

theorem threeFromTwo {E : Type} [Fintype E] {g : E → Sym2 V} {L : E → Finset ℕ}
    (keep : E → Prop) (nl : ∀ e, ¬ (g e).IsDiag) (sz : ∀ e, (L e).card = 3)
    (row : {i // keep i} → Bool)
    (hr : TwoRows (fun f => g f.val) row)
    (ma : Matching (fun e : {i // ¬ keep i} => g e.val))
    (mix : Mixed (fun f : {i // keep i} => g f.val) (fun f => L f.val)
      (fun e : {i // ¬ keep i} => g e.val) (fun e => L e.val)) :
    ∃ t, Proper g t ∧ ∀ e, t e ∈ L e := by
  refine attachToGraph keep (k := 3) (by decide) nl (fun e => (sz e).ge)
    row hr ?_ ?_
  · exact mixedAvailable ma (fun f => sz f.val) (fun e => sz e.val) mix
  intro D hD
  have nonempty (e) : ∃ x, x ∈ D e := card_pos.mp (hD e)
  choose d hd using nonempty
  refine ⟨d,?_,hd⟩
  rintro i j ⟨ne,v,hi,hj⟩
  exact (ne (ma i j v hi hj)).elim

variable {E : Type} {g : E → Sym2 V} {L : E → Finset ℕ}

/-- The final row is numbered 2. The other two rows are 0 and 1.
The theorem produces a single actual proper list colouring of all edges. -/
theorem threeRows [Fintype E] (nl : ∀ e, ¬ (g e).IsDiag)
    (sz : ∀ e, (L e).card = 3) (ordinary : E → ℕ) (hc : Proper g ordinary)
    (bound : ∀ e, ordinary e < 3)
    (mix : Mixed (fun f : {i // ordinary i < 2} => g f.val) (fun f => L f.val)
      (fun e : {i // ¬ ordinary i < 2} => g e.val) (fun e => L e.val)) :
    ∃ t, Proper g t ∧ ∀ e, t e ∈ L e := by
  let row (f : {i // ordinary i < 2}) := decide (ordinary f.val = 1)
  refine threeFromTwo (fun i => ordinary i < 2) nl sz row ?_ ?_ mix
  · rintro i j ⟨ne,v,hi,hj⟩ heq
    have ij : i.val ≠ j.val := fun h => ne (Subtype.ext h)
    apply hc i.val j.val ⟨ij,v,hi,hj⟩
    have h := Bool.eq_iff_iff.mp heq
    simp only [row,decide_eq_true_eq] at h
    have ci : ordinary i.val < 2 := i.property
    have cj : ordinary j.val < 2 := j.property
    omega
  · intro i j v hi hj
    apply Subtype.ext
    by_contra ne
    apply hc i.val j.val ⟨ne,v,hi,hj⟩
    have ci : ¬ ordinary i.val < 2 := i.property
    have cj : ¬ ordinary j.val < 2 := j.property
    have := bound i.val
    have := bound j.val
    omega

#print axioms mixedAvailable
#print axioms threeRows

end
end LECC.RowReserve
