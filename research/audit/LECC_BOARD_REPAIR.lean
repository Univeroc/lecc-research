import GeneralListEdgeColoringSpec
open LECC.General Finset
open scoped Classical
namespace LECC.Board
theorem repair {V E : Type} [Fintype E] (g : E → Sym2 V)
    (L : E → Finset ℕ) (T : Finset ℕ) (p : E → ℕ)
    (proper : Proper g p) (board : ∀ e, p e ∈ T)
    (r : E → ℕ) (inj : Function.Injective r)
    (cap : ∀ e, p e ∉ L e →
      (univ.filter fun f => Adj g e f ∧ r f < r e ∧ p f ∉ L f).card <
      (L e \ T).card) :
    ∃ c, Proper g c ∧ (∀ e, c e ∈ L e) ∧ ∀ e, p e ∈ L e → c e = p e := by
  let S := fun e => univ.filter fun f => Adj g e f ∧ r f < r e ∧ p f ∉ L f
  have step (n : ℕ) : ∃ c : E → ℕ,
      (∀ e, r e < n → p e ∉ L e → c e ∈ L e \ T) ∧
      ∀ e, r e < n → p e ∉ L e → ∀ f ∈ S e, c e ≠ c f := by
    induction n with
    | zero => exact ⟨p, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨c,hc,hd⟩ := ih
      have avail (e : E) : ∃ a : ℕ, p e ∉ L e → a ∈ L e \ T ∧ a ∉ (S e).image c := by
        by_cases h : p e ∈ L e
        · exact ⟨0,fun h' => (h' h).elim⟩
        have lt : ((S e).image c).card < (L e \ T).card := lt_of_le_of_lt card_image_le (cap e h)
        obtain ⟨x,hx,hy⟩ := exists_mem_notMem_of_card_lt_card lt
        exact ⟨x,fun _ => ⟨hx,hy⟩⟩
      choose a ha using avail
      refine ⟨fun e => if r e = n then a e else c e, ?_, ?_⟩
      · intro e he h
        dsimp only
        split
        · exact (ha e h).1
        · exact hc e (by omega) h
      · intro e he h f hf
        have lt := (mem_filter.mp hf).2.2.1
        dsimp only
        rw [ite_eq_right (show r f ≠ n by omega)]

        split
        · intro eq
          exact (ha e h).2 (mem_image.mpr ⟨f,hf,eq.symm⟩)
        · exact hd e (by omega) h f hf
  obtain ⟨c,hc,hd⟩ := step (univ.sup r + 1)
  have bound (e : E) : r e < univ.sup r + 1 := Nat.lt_succ_of_le (le_sup (mem_univ e))
  refine ⟨fun e => if p e ∈ L e then p e else c e, ?_, ?_, ?_⟩
  · intro e f adj
    dsimp only
    split_ifs with he hf hf
    · exact proper e f adj
    · exact fun eq => (mem_sdiff.mp (hc f (bound f) hf)).2 (eq ▸ board e)
    · exact fun eq => (mem_sdiff.mp (hc e (bound e) he)).2 (eq.symm ▸ board f)
    · rcases lt_or_gt_of_ne (inj.ne adj.1) with lt|lt
      · obtain ⟨v,hv,hw⟩ := adj.2
        exact Ne.symm (hd f (bound f) hf e (mem_filter.mpr
          ⟨mem_univ _,⟨adj.1.symm,v,hw,hv⟩,lt,he⟩))
      · exact hd e (bound e) he f (mem_filter.mpr ⟨mem_univ _,adj,lt,hf⟩)
  · intro e
    dsimp only
    split
    · assumption
    · exact (mem_sdiff.mp (hc e (bound e) (by assumption))).1
  · intro e he
    simp [he]
#print axioms repair
end LECC.Board

