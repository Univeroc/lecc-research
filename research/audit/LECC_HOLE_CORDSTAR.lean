import LECC_HOLE_CORDLOOP

/-! # Three distinct ports and their list conditions -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c d : E → ℕ} {x y a b t : ℕ}
variable {A B : Finset E} {u v w s z : ℕ}


structure Trio (A : Finset E) (i j k : E) : Prop where
  set : A = {i,j,k}
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

def Varied (P : E → Finset ℕ) (A : Finset E) :=
  ∀ D, ¬∀ e ∈ A, P e = D

def Miss (P : E → Finset ℕ) (A : Finset E) (t : ℕ) :=
  ∃ e ∈ A, t ∉ P e

def Different (A : Finset E) (c : E → ℕ) :=
  ∀ ⦃i j⦄, i ∈ A → j ∈ A → c i = c j → i = j

theorem Different.keep (h : Different A c) (eq : ∀ i ∈ A, d i = c i) : Different A d :=
  fun _ _ a b k => h a b (by rwa [← eq _ a,← eq _ b])

theorem Trio.mem (h : Trio A i j k) : e ∈ A ↔ e = i ∨ e = j ∨ e = k := by
  simp only [h.set,mem_insert,mem_singleton]

theorem Trio.first (h : Trio A i j k) : i ∈ A := h.mem.mpr (.inl rfl)
theorem Trio.second (h : Trio A i j k) : j ∈ A := h.mem.mpr (.inr (.inl rfl))
theorem Trio.third (h : Trio A i j k) : k ∈ A := h.mem.mpr (.inr (.inr rfl))

theorem Trio.rot (h : Trio A i j k) : Trio A j k i := by
  refine ⟨?_,h.jk,h.ij.symm,h.ik.symm⟩
  ext e
  rw [h.mem]
  simp only [mem_insert,mem_singleton]
  grind

theorem Trio.rev (h : Trio A i j k) : Trio A i k j := by
  refine ⟨?_,h.ik,h.ij,h.jk.symm⟩
  ext e
  rw [h.mem]
  simp only [mem_insert,mem_singleton]
  grind

theorem Trio.make (card : A.card = 3) (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : Trio A i j k := by
  refine ⟨(eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hi,twoSub hj hk⟩) ?_).symm,ij,ik,jk⟩
  rw [card,card_insert_of_notMem (by simp [ij,ik]),card_pair jk]

theorem Trio.any (card : A.card = 3) : ∃ i j k, Trio A i j k := by
  obtain ⟨i,j,k,ij,ik,jk,eq⟩ := card_eq_three.mp card
  exact ⟨i,j,k,eq,ij,ik,jk⟩

theorem Trio.around (card : A.card = 3) (hi : i ∈ A) : ∃ j k, Trio A i j k := by
  obtain ⟨e,j,k,h⟩ := Trio.any card
  rcases h.mem.mp hi with he|hj|hk
  · exact ⟨j,k,he.symm ▸ h⟩
  · exact ⟨k,e,hj.symm ▸ h.rot⟩
  exact ⟨e,j,hk.symm ▸ h.rot.rot⟩

theorem Trio.after (card : A.card = 3) (hi : i ∈ A) (hj : j ∈ A) (ij : i ≠ j) :
    ∃ k, Trio A i j k := by
  obtain ⟨e,k,h⟩ := Trio.around card hi
  rcases h.mem.mp hj with he|je|jk
  · exact (ij he.symm).elim
  · exact ⟨k,je.symm ▸ h⟩
  exact ⟨e,jk.symm ▸ h.rev⟩

theorem Trio.varied (h : Trio A i j k) (vary : Varied P A) : P i = P j → P i ≠ P k := by
  intro ij ik
  apply vary (P i)
  intro e he
  rcases h.mem.mp he with a|a|a <;> simp only [a] <;> first | exact ij.symm | exact ik.symm

theorem Trio.lacks (h : Trio A i j k) (miss : Miss P A t) (hi : t ∈ P i) :
    t ∉ P j ∨ t ∉ P k := by
  obtain ⟨e,he,nt⟩ := miss
  rcases h.mem.mp he with a|a|a
  · exact (nt (a.symm ▸ hi)).elim
  · exact .inl (a ▸ nt)
  exact .inr (a ▸ nt)

theorem Trio.colors (h : Trio A i j k) (sep : Sep x y z)
    (hi : c i = x) (hj : c j = y) (hk : c k = z) : Different A c := by
  intro a b ha hb eq
  have am := h.mem.mp ha
  have bm := h.mem.mp hb
  unfold Sep at sep
  grind

#print axioms Trio.colors

end
end LECC.Splice

