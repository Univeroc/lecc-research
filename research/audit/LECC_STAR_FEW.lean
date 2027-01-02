import LECC_STAR_PORTS
open LECC.General Finset
open scoped Classical
namespace LECC.Ports
variable {V W E D I : Type} [Fintype E] [Fintype I] [Fintype D]
  {g : E → Sym2 V} {o : I → V} {k : ℕ}
  {h : D → Sym2 W} {w : I → W} {L : E → Finset ℕ}
  {P : I → Finset ℕ} {J : D → Finset ℕ}

theorem strictFew [Nonempty D]
    (smaller : Smaller k (Fintype.card ((E ⊕ I) ⊕ D)))
    (nl : ∀ e, ¬(g e).IsDiag)
    {s : (E ⊕ I) ⊕ D → ℕ} (hr : Proper (join g o h w) s) (bd : ∀ e, s e < k)
    (inj : Function.Injective fun i => s (.inl (.inr i)))
    (large : ∀ e, k ≤ (L e).card) (ports : ∀ i, k ≤ (P i).card)
    (B : Finset (I → ℕ)) (few : B.card < Fintype.card I)
    (ok : ∀ x : I → ℕ, (∀ i, x i ∈ P i) → x ∉ B →
      ∃ y : D → ℕ, Fits h w x y ∧ ∀ d, y d ∈ J d) :
    ∃ c, Proper (join g o h w) c ∧
      ∀ e, c e ∈ Sum.elim (Sum.elim L P) J e := by
  let A := fun i : I => B.image (fun x => x i)
  let S := fun i => P i \ A i
  apply strict (S := S) (r := 1) smaller nl hr bd inj large ports
  · intro x listed pos
    apply ok x listed
    intro bad
    have empty : (univ.filter fun i => x i ∈ S i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (mem_sdiff.mp (mem_filter.mp hi).2).2 (mem_image.mpr ⟨x,bad,rfl⟩)
    simp [score, empty] at pos
  · exact fun _ => sdiff_subset
  · omega
  · intro i
    have small : (A i).card ≤ B.card := card_image_le
    have lower : (P i).card ≤ (S i).card + (A i).card := card_le_card_sdiff_add_card
    have := ports i
    omega
#print axioms strictFew
end LECC.Ports

