import LECC_U3_SHIFT
/-!
# The two short lists and the list of the last edge are not hypotheses

Both pieces are connected graphs, the real bridge carries its own triple.
No relation is assumed beyond the failure of the displayed attachment.
-/
open LECC.General LECC.Twin Finset
namespace LECC.Series

variable {V W E D : Type} {g : E → Sym2 V} {h : D → Sym2 W}
  {a b : V} {u v : W} {L : E → Finset ℕ} {M : D → Finset ℕ}
  {x y r t e z i j w l n : ℕ} {A B Q P : Finset ℕ}

def Refuses (R S : ℕ → ℕ → Prop) (A B Q P : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ m ∈ Q, ∀ z ∈ P, x ≠ y → y ≠ z → R x m → S m z → False

theorem readLists {R S : ℕ → ℕ → Prop}
    (sa : A.card = 2) (sb : B.card = 2) (sp : P.card = 3)
    (lt : ∀ x, ∃ m ∈ Q, R x m)
    (rt : ∀ m, ∃ z ∈ P, S m z)
    (fail : Refuses R S A B Q P) :
    ∃ x y z : ℕ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ A = {x,y} ∧ B = A ∧ P = {x,y,z} ∧
      (∀ m ∈ Q, R x m → ∀ c ∈ ({x,y,z} : Finset ℕ), S m c → c = y) ∧
      (∀ m ∈ Q, R y m → ∀ c ∈ ({x,y,z} : Finset ℕ), S m c → c = x) := by
  have all (x) (hx : x ∈ A) (y) (hy : y ∈ B) (ne : x ≠ y)
      (m) (hm : m ∈ Q) (px : R x m) (c) (hc : c ∈ P) (qc : S m c) : c = y := by
    by_contra h
    exact fail x hx y hy m hm c hc ne (Ne.symm h) px qc
  have sub : A ⊆ B := by
    intro x hx
    obtain ⟨m,hm,px⟩ := lt x
    obtain ⟨c,hc,qc⟩ := rt m
    by_contra bad
    have few : B ⊆ {c} := by
      intro y hy
      have diff : x ≠ y := fun eq => bad (eq ▸ hy)
      exact mem_singleton.mpr (all x hx y hy diff m hm px c hc qc).symm
    have h := card_le_card few
    simp [sb] at h
  have ab : B = A := (eq_of_subset_of_card_le sub (by omega)).symm
  have ap : A ⊆ P := by
    intro y hy
    obtain ⟨x,hx,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({y} : Finset ℕ).card < A.card from by simp [sa])
    obtain ⟨m,hm,px⟩ := lt x
    obtain ⟨c,hc,qc⟩ := rt m
    have eq := all x hx y (sub hy) (fun e => ne (mem_singleton.mpr e)) m hm px c hc qc
    exact eq ▸ hc
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card (show A.card < P.card by omega)
  obtain ⟨x,y,xy,aeq⟩ := card_eq_two.mp sa
  have hx : x ∈ A := by simp [aeq]
  have hy : y ∈ A := by simp [aeq]
  have xz : x ≠ z := fun eq => nz (eq ▸ hx)
  have yz : y ≠ z := fun eq => nz (eq ▸ hy)
  have peq : P = {x,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · intro c hc
      simp only [mem_insert,mem_singleton] at hc
      rcases hc with h|h|h
      · exact h ▸ ap hx
      · exact h ▸ ap hy
      exact h ▸ hz
    · exact sp.trans_le (card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩).symm.le
  refine ⟨x,y,z,xy,xz,yz,aeq,ab,peq,?_,?_⟩
  · intro m hm px c hc
    exact all x hx y (sub hy) xy m hm px c (peq.symm ▸ hc)
  · intro m hm py c hc
    exact all y hy x (sub hx) xy.symm m hm py c (peq.symm ▸ hc)

variable [Fintype V] [Fintype W] [Fintype E] [Fintype D]

theorem fromRefusal (sm : Small 3 n)
    (budget : Fintype.card E + Fintype.card D + 4 ≤ n)
    (ng : ∀ d, ¬ (g d).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (rg : Rows g a b 3 i j) (rh : Rows h u v 3 w l)
    (lg : ∀ d, (L d).card = 3) (lh : ∀ d, (M d).card = 3)
    (sa : A.card = 2) (sb : B.card = 2) (sq : Q.card = 3) (sp : P.card = 3)
    (fail : Refuses (Realizes g a b L) (Realizes h u v M) A B Q P) :
    A = B ∧ A ⊆ P ∧ i = j ∧ w = l ∧ Fintype.card E + Fintype.card D + 4 = n ∧
    ∃ T, Centers.BadAt 3 n (Centers.net g a b h u v) (.inl false) T ∧
      Centers.FullNeighbors (Centers.net g a b h u v) (.inl false) := by
  obtain ⟨x,y,z,xy,xz,yz,aeq,ab,peq,fx,fy⟩ := readLists sa sb sp
    (total sm (by omega) ng cg rg lg sq) (total sm (by omega) nh ch rh lh sp) fail
  have sub : A ⊆ P := by rw [aeq,peq]; simp
  exact ⟨ab.symm,sub,changeRoot sm budget ng nh cg ch rg rh lg lh sq xy xz yz fx fy⟩

#print axioms readLists
#print axioms fromRefusal
end LECC.Series