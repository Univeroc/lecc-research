import GeneralListEdgeColoringSpec
open LECC.General Finset
open scoped Classical
namespace LECC.Board
theorem ordered {V E : Type} [Fintype E] (g : E → Sym2 V)
    (L R : E → Finset ℕ) (sub : ∀ e, R e ⊆ L e)
    (r : E → ℕ) (inj : Function.Injective r)
    (cap : ∀ e, (univ.filter fun f => Adj g e f ∧ r f < r e ∧
      ∃ x, x ∈ R e ∧ x ∈ R f).card < (R e).card) :
    ∃ c, Proper g c ∧ (∀ e, c e ∈ L e) ∧ ∀ e, c e ∈ R e := by
  let S := fun e => univ.filter fun f => Adj g e f ∧ r f < r e ∧ ∃ x, x ∈ R e ∧ x ∈ R f
  have step (n : ℕ) : ∃ c : E → ℕ,
      (∀ e, r e < n → c e ∈ R e) ∧
      ∀ e, r e < n → ∀ f ∈ S e, c e ≠ c f := by
    induction n with
    | zero => exact ⟨fun _ => 0, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨c,hc,hd⟩ := ih
      have avail (e : E) : ∃ a : ℕ, a ∈ R e ∧ a ∉ (S e).image c := by
        have lt : ((S e).image c).card < (R e).card := lt_of_le_of_lt card_image_le (cap e)
        obtain ⟨x,hx,hy⟩ := exists_mem_notMem_of_card_lt_card lt
        exact ⟨x,⟨hx,hy⟩⟩
      choose a ha using avail
      refine ⟨fun e => if r e = n then a e else c e, ?_, ?_⟩
      · intro e he
        dsimp only
        split
        · exact (ha e).1
        · exact hc e (by omega)
      · intro e he f hf
        have lt := (mem_filter.mp hf).2.2.1
        dsimp only
        rw [ite_eq_right (show r f ≠ n by omega)]

        split
        · intro eq
          exact (ha e).2 (mem_image.mpr ⟨f,hf,eq.symm⟩)
        · exact hd e (by omega) f hf
  obtain ⟨c,hc,hd⟩ := step (univ.sup r + 1)
  have bound (e : E) : r e < univ.sup r + 1 := Nat.lt_succ_of_le (le_sup (mem_univ e))
  refine ⟨c,?_,fun e => sub e (hc e (bound e)),fun e => hc e (bound e)⟩
  intro e f adj eq
  have he := hc e (bound e)
  have hf := hc f (bound f)
  rw [← eq] at hf
  rcases lt_or_gt_of_ne (inj.ne adj.1) with lt|lt
  · obtain ⟨v,hv,hw⟩ := adj.2
    exact hd f (bound f) e (mem_filter.mpr
      ⟨mem_univ _,⟨adj.1.symm,v,hw,hv⟩,lt,c e,hf,he⟩) eq.symm
  · exact hd e (bound e) f (mem_filter.mpr ⟨mem_univ _,adj,lt,c e,he,hf⟩) eq
#print axioms ordered
end LECC.Board
