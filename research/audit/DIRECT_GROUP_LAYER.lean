import DIRECT_MIXED_FINISH
namespace LECC.TwinArc
open General TwinJoin
open scoped Classical
variable {V E J : Type} {g : E → Sym2 V} {L : E → Finset ℕ} {P : E → Prop}

theorem groupLayers (q : E → J) (r : J → ℕ) (D : J → Finset ℕ) (N : J → Finset J)
    (cover : ∀ e f, P e → P f → Adj g e f → r (q f) < r (q e) →
      ∀ a, a ∈ D (q f) → a ∈ D (q e) → q f ∈ N (q e))
    (sep : ∀ e f, P e → P f → Adj g e f → r (q e) ≠ r (q f))
    (room : ∀ j, (N j).card < (D j).card) (n : ℕ) :
    ∃ d : J → ℕ, PrefixOK g (fun e => D (q e))
      (fun e => P e ∧ r (q e) < n) (fun e => d (q e)) := by
  induction n with
  | zero => exact ⟨fun _ => 0,fun _ h => by omega,fun _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨c,fit,pr⟩ := ih
    have pick : ∀ j, ∃ x ∈ D j, x ∉ (N j).image c := by
      intro j
      have lt := lt_of_le_of_lt (Finset.card_image_le (s := N j) (f := c)) (room j)
      exact Finset.not_subset.mp (fun sub => (not_le_of_gt lt) (Finset.card_le_card sub))
    choose d hd out using pick
    refine ⟨fun j => if r j < n then c j else d j,?_,?_⟩
    · rintro e ⟨p,h⟩
      dsimp only
      split
      · exact fit e ⟨p,by assumption⟩
      · exact hd _
    · rintro e f ⟨p,h⟩ ⟨s,j⟩ a
      have ne := sep e f p s a
      have rev : Adj g f e := by
        obtain ⟨z,v,u,w⟩ := a
        exact ⟨Ne.symm z,v,w,u⟩
      dsimp only
      split <;> split
      · exact pr e f ⟨p,by assumption⟩ ⟨s,by assumption⟩ a
      · intro eq
        exact out (q f) (Finset.mem_image.mpr ⟨q e,cover f e s p rev (by omega)
          (c (q e)) (fit e ⟨p,by assumption⟩) (eq.symm ▸ hd (q f)),eq⟩)
      · intro eq
        exact out (q e) (Finset.mem_image.mpr ⟨q f,cover e f p s a (by omega)
          (c (q f)) (fit f ⟨s,by assumption⟩) (eq ▸ hd (q e)),eq.symm⟩)
      · omega

theorem groupWhole (q : E → J) (r : J → ℕ) (D : J → Finset ℕ) (N : J → Finset J)
    (cover : ∀ e f, Adj g e f → r (q f) < r (q e) →
      ∀ a, a ∈ D (q f) → a ∈ D (q e) → q f ∈ N (q e))
    (sep : ∀ e f, Adj g e f → r (q e) ≠ r (q f))
    (room : ∀ j, (N j).card < (D j).card)
    (sub : ∀ e, D (q e) ⊆ L e) (n : ℕ) (bound : ∀ e, r (q e) < n) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e := by
  obtain ⟨d,fit,pr⟩ := groupLayers (g:=g) (P:=fun _ => True) q r D N
    (fun e f _ _ => cover e f) (fun e f _ _ => sep e f) room n
  exact ⟨fun e => d (q e),fun e f => pr e f ⟨trivial,bound e⟩ ⟨trivial,bound f⟩,
    fun e => sub e (fit e ⟨trivial,bound e⟩)⟩
#print axioms groupWhole
end LECC.TwinArc
