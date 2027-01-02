import LECC_U3_FACTOR
import LECC_U3_CENTERS
/-!
# Changing to a root with two full neighbours at equal cost

The representatives are not subject to a second independent minimality
assumption. The final instance has the same edge count.
-/
open LECC.General LECC.Twin Finset
namespace LECC.Series

variable {V W E D : Type} {g : E → Sym2 V} {h : D → Sym2 W}
  {a b : V} {u v : W} {L : E → Finset ℕ} {M : D → Finset ℕ}
  {x y r t e z i j w l n : ℕ} {Q : Finset ℕ}

theorem turnSide (p : Forces (Realizes g a b L) x y r t e)
    (q : Forces (Realizes h u v M) r t y x z) (rx : r ≠ x) (ry : r ≠ y) :
    ∃ f : Equiv.Perm ℕ, Forces (Realizes h u v (paint M f)) x y t r (f z) := by
  by_cases tx : t = x
  · subst t
    let f := Equiv.swap r y
    have hx : f x = x := Equiv.swap_apply_of_ne_of_ne rx.symm p.xy
    have hr : f r = y := Equiv.swap_apply_left _ _
    have hy : f y = r := Equiv.swap_apply_right _ _
    have hf := q.reverse.relabel f
    rw [hx,hr,hy] at hf
    exact ⟨f,hf⟩
  let f := (Equiv.swap r x).trans (Equiv.swap t y)
  have fr : f r = x := by
    simp only [f,Equiv.trans_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm tx) p.xy]
  have fx : f x = r := by
    simp only [f,Equiv.trans_apply,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne p.rt ry]
  have ft : f t = y := by
    simp only [f,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne p.rt.symm tx,
      Equiv.swap_apply_left]
  have fy : f y = t := by
    simp only [f,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ry.symm p.xy.symm,
      Equiv.swap_apply_right]
  have hf := q.relabel f
  rw [fr,ft,fy,fx] at hf
  exact ⟨f,hf⟩

theorem Forces.single {R : ℕ → ℕ → Prop} (p : Forces R x y r t e)
    {m : ℕ} (allowed : m ∈ ({r,t,e} : Finset ℕ)) (yes : R x m) : m = r := by
  simp only [mem_insert,mem_singleton] at allowed
  rcases allowed with h | h | h
  · exact h
  · exact (p.second.2.2 (h ▸ yes)).elim
  exact (p.first.1 (h ▸ yes)).elim

theorem opposite (p : Forces (Realizes g a b L) x y r t e)
    (q : Forces (Realizes h u v M) x y t r z) :
    Centers.Collide g a b L h u v M {x,y} {x,y} {r,t,e} {t,r,z} := by
  intro c hc m hm α ha β hb diff left right
  simp only [mem_insert,mem_singleton] at hc hm
  rcases hc with rfl | rfl <;> rcases hm with rfl | rfl
  · exact (diff rfl).elim
  · rw [p.single ha left,q.reverse.single (by simpa only [insert_comm t r] using hb) right]
  · rw [p.reverse.single (by simpa only [insert_comm r t] using ha) left,q.single hb right]
  exact (diff rfl).elim

variable [Fintype V] [Fintype W] [Fintype E] [Fintype D]

theorem changeRoot (sm : Small 3 n) (budget : Fintype.card E + Fintype.card D + 4 ≤ n)
    (ng : ∀ d, ¬ (g d).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (rg : Rows g a b 3 i j) (rh : Rows h u v 3 w l)
    (lg : ∀ d, (L d).card = 3) (lh : ∀ d, (M d).card = 3)
    (sq : Q.card = 3) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (fx : ∀ m ∈ Q, Realizes g a b L x m →
      ∀ c ∈ ({x,y,z} : Finset ℕ), Realizes h u v M m c → c = y)
    (fy : ∀ m ∈ Q, Realizes g a b L y m →
      ∀ c ∈ ({x,y,z} : Finset ℕ), Realizes h u v M m c → c = x) :
    i = j ∧ w = l ∧ Fintype.card E + Fintype.card D + 4 = n ∧
    ∃ T, Centers.BadAt 3 n (Centers.net g a b h u v) (.inl false) T ∧
      Centers.FullNeighbors (Centers.net g a b h u v) (.inl false) := by
  have less : Fintype.card E + Fintype.card D + 3 < n := by omega
  obtain ⟨ij,wl⟩ := onlySame sm less ng nh cg ch rg rh lg lh sq xy xz yz fx fy
  subst j
  subst l
  obtain ⟨r,t,e,p,q,ex⟩ := separate sm less ng nh cg ch rg rh lg lh sq xy xz yz fx fy
  have result : ∃ f : Equiv.Perm ℕ, Forces (Realizes h u v (paint M f)) x y t r (f z) := by
    rcases ex with ⟨rx,ry⟩ | ⟨ty,tx⟩
    · exact turnSide p q rx ry
    obtain ⟨f,hf⟩ := turnSide p.reverse q.reverse ty tx
    exact ⟨f,hf.reverse⟩
  obtain ⟨f,hf⟩ := result
  have left := twoAt sm (by omega) ng cg rg lg p
  have right := twoAt sm (by omega) nh ch rh lh q
  have small : ({x,y} : Finset ℕ).card = 2 := by simp [xy]
  have ps : ({r,t,e} : Finset ℕ).card = 3 :=
    card_eq_three.mpr ⟨r,t,e,p.rt,p.re,p.te,rfl⟩
  have qs : ({t,r,f z} : Finset ℕ).card = 3 :=
    card_eq_three.mpr ⟨t,r,f z,hf.rt,hf.re,hf.te,rfl⟩
  have lhc (d) : (paint M f d).card = 3 := by rw [paint,card_map,lh]
  obtain ⟨sz,fail,full⟩ := Centers.reselect sm budget ng nh cg ch rg rh lg lhc
    small small ps qs (opposite p hf) left right
  exact ⟨rfl,rfl,sz,_,fail,full⟩

#print axioms turnSide
#print axioms opposite
#print axioms changeRoot
end LECC.Series