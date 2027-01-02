import LECC_SCALES_ESCAPE

/-!
# A prescribed cyclic transfer cannot be exact under the forest hypothesis

The input can be restricted to the last colour and any two earlier colours.
A single assignment is produced, with no initial list colouring assumed.
-/

open LECC.General LECC.ThreePoints Finset
open scoped Classical
namespace LECC.Scales
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L : E → Finset ℕ}
  {s : E → ℕ} {R : Finset E} {k : ℕ}

def nextColour (k i : ℕ) := if i = k then 1 else i + 1

theorem cyclicDet {x u : ℕ} (xu : x < u) (uk : u < k) :
    det (x : ℤ) (↑(x+1 : ℕ)) u (↑(u+1 : ℕ)) k 1 ≠ 0 := by
  have dk : (k : ℤ) ≠ 0 := by omega
  have du : (u : ℤ) - x ≠ 0 := by omega
  rw [show det (x : ℤ) (↑(x+1 : ℕ)) u (↑(u+1 : ℕ)) k 1 =
    -(k : ℤ) * (u - (x : ℤ)) by simp only [det,Nat.cast_add,Nat.cast_one]; ring]
  exact mul_ne_zero (neg_ne_zero.mpr dk) du

theorem cycleTriple [Fintype E] (a b : E) (p : V) (x u : ℕ)
    (hp : p ∈ g a) (only : ∀ e, p ∈ g e → e = a) (ne : a ≠ b)
    (xu : x < u) (uk : u < k) (inp : {x,u,k} ⊆ L a) (outp : {x+1,u+1,1} ⊆ L b)
    (nl : ∀ e, ¬ (g e).IsDiag) (hr : Proper g s) (bd : ∀ e, s e < k)
    (long : ∀ e, e ≠ a → k ≤ (L e).card)
    (leaf : LeafProperty g R) (split : ∀ e, e ∉ R → SplitAt g L e) :
    ∃ f, Proper g f ∧ (∀ e, f e ∈ L e) ∧ f a ∈ ({x,u,k} : Finset ℕ) ∧
      f b ≠ nextColour k (f a) := by
  have xk := xu.trans uk
  obtain ⟨f,hf,ok,mem,miss⟩ := escapeForest a b p x (x+1) u (u+1) k 1 hp only ne inp
    xu.ne xk.ne uk.ne outp (cyclicDet xu uk) nl hr bd long leaf split
  refine ⟨f,hf,ok,mem,?_⟩
  intro eq
  apply miss
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with hx|hu|hk
  · exact .inl ⟨hx,by simpa [nextColour,hx,xk.ne] using eq⟩
  · exact .inr (.inl ⟨hu,by simpa [nextColour,hu,uk.ne] using eq⟩)
  exact .inr (.inr ⟨hk,by simpa [nextColour,hk] using eq⟩)

/-- The additional hypothesis on the lists is essential to this proof.
The unrestricted theorem about a specified cycle is not asserted. -/
theorem cycleEscape [Fintype E] (a b : E) (p : V)
    (hp : p ∈ g a) (only : ∀ e, p ∈ g e → e = a) (ne : a ≠ b)
    (hk : 3 ≤ k) (inp : ∀ i, 1 ≤ i → i ≤ k → i ∈ L a)
    (outp : ∀ i, 1 ≤ i → i ≤ k → i ∈ L b)
    (nl : ∀ e, ¬ (g e).IsDiag) (hr : Proper g s) (bd : ∀ e, s e < k)
    (long : ∀ e, k ≤ (L e).card)
    (leaf : LeafProperty g R) (split : ∀ e, e ∉ R → SplitAt g L e) :
    ∃ f, Proper g f ∧ (∀ e, f e ∈ L e) ∧
      f a ∈ ({1,2,k} : Finset ℕ) ∧ f b ≠ nextColour k (f a) := by
  apply cycleTriple a b p 1 2 hp only ne (by decide) hk _ _ nl hr bd
    (fun e _ => long e) leaf split
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    exact inp i (by omega) (by omega)
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  exact outp i (by omega) (by omega)

#print axioms cycleTriple
#print axioms cycleEscape

end
end LECC.Scales
