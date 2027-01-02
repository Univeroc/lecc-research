import LECC_START_KERNEL
namespace LECC.StartWeight
open Finset Submodule
open scoped Classical
variable {E D F N I : Type} [Fintype E] [Fintype D] [Fintype F] [Fintype I]

theorem independentStart (w : E → ℚ) (m : D → ℕ) (y : F → ℚ)
    (f : D → N → ℚ) (B : E → Finset (Option N → ℚ)) (onEdge : E → D → Prop)
    (inc : F → D → ℚ) (threshold : ℚ) (pick : E → I → D)
    (active : ∀ e i, 0 < m (pick e i) ∧ onEdge e (pick e i))
    (hw : ∀ e, 0 ≤ w e)
    (cover : ∀ g, ∑ d, (m d : ℚ) * inc g d = Fintype.card I)
    (dual : ∀ d, (∑ e, w e * (if onEdge e d ∧ aug f d ∉ span ℚ (B e : Set (Option N → ℚ))
      then (1 : ℚ) else 0)) ≤ ∑ g, y g * inc g d)
    (gap : (∑ e, w e * (B e).card) + (Fintype.card I : ℚ) * ∑ g, y g <
      threshold * ∑ e, w e) :
    
    ∃ e, 0 < w e ∧ ∃ J : Finset I, (Fintype.card I : ℚ) - threshold < J.card ∧
      ∃ u : J → I → ℚ, LinearIndependent ℚ u ∧
        ∀ j, ∑ i, u j i = 0 ∧ ∀ n, ∑ i, u j i * f (pick e i) n = 0 := by
  obtain ⟨e,he,S,hS,h⟩ := certifiedKernel w m y f B onEdge inc threshold pick active hw cover dual gap
  let J := Sᶜ
  have hc : (J.card : ℚ) + S.card = Fintype.card I := by
    exact_mod_cast Finset.card_compl_add_card S
  have make (j : J) := h (fun i => if i = j.val then 1 else 0)
  choose u hu using make
  refine ⟨e,he,J,by linarith,u,?_,fun j => (hu j).2⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have eq (l : J) : u l j.val = if j = l then 1 else 0 := by
    rw [(hu l).1 _ (Finset.mem_compl.mp j.property)]
    by_cases hje : j = l
    · subst l; simp
    · rw [ite_eq_right hje, ite_eq_right (show j.val ≠ l.val from fun hval => hje (Subtype.ext hval))]
  simpa [Finset.sum_apply,Pi.smul_apply,eq] using congrFun hg j.val

#print axioms independentStart
end LECC.StartWeight


