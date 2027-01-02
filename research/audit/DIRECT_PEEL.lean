import DIRECT_GROUP_LAYER
namespace LECC.TwinArc
open General
variable {V E J : Type} {g : E → Sym2 V} {L : E → Finset ℕ}

/-- Larger ranks are peeled earlier. X is the local deficiency witness. -/
theorem peelWhole (q : E → J) (r : J → ℕ) (D X : J → Finset ℕ) (N : J → Finset J)
    (cover : ∀ e f, Adj g e f → r (q f) < r (q e) →
      ∀ a, a ∈ D (q f) → a ∈ X (q e) → q f ∈ N (q e))
    (sep : ∀ e f, Adj g e f → r (q e) ≠ r (q f))
    (room : ∀ j, (N j).card < (X j).card)
    (shrink : ∀ j, X j ⊆ D j)
    (sub : ∀ e, D (q e) ⊆ L e) (n : ℕ) (bound : ∀ e, r (q e) < n) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e := by
  apply groupWhole q r X N _ sep room _ n bound
  · intro e f adj lt a hf he
    exact cover e f adj lt a (shrink _ hf) he
  · exact fun e _ h => sub e (shrink _ h)

def Removable (R : J → J → Prop) (D : J → Finset ℕ) (S : Finset J) (j : J) :=
  ∃ X N, X ⊆ D j ∧ (N : Finset J).card < (X : Finset ℕ).card ∧
    ∀ i ∈ S, R j i → ∀ a ∈ D i, a ∈ X → i ∈ N

theorem staysRemovable {R : J → J → Prop} {D : J → Finset ℕ}
    {S U : Finset J} {j : J} (h : Removable R D S j) (inc : U ⊆ S) :
    Removable R D U j := by
  obtain ⟨X,N,sub,lt,cov⟩ := h
  exact ⟨X,N,sub,lt,fun i hi => cov i (inc hi)⟩
#print axioms peelWhole
#print axioms staysRemovable
end LECC.TwinArc
