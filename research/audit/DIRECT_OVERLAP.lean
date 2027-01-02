import DIRECT_MIXED_FINISH
namespace LECC.TwinArc
open General TwinJoin
open scoped Classical
variable {V E I : Type} {g : E → Sym2 V} {L : E → Finset ℕ} {P : E → Prop}

theorem overlapLayers (r : E → ℕ) (D : E → Finset ℕ) (N : E → Finset E)
    (cover : ∀ e f, P e → P f → Adj g e f → r f < r e → ∀ a, a ∈ D f → a ∈ D e → f ∈ N e)
    (sep : ∀ e f, P e → P f → Adj g e f → r e ≠ r f)
    (room : ∀ e, P e → (N e).card < (D e).card) (n : ℕ) :
    ∃ c, PrefixOK g D (fun e => P e ∧ r e < n) c := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0, fun _ h => by omega, fun _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨c,fit,pr⟩ := ih
    have pick : ∀ e, ∃ x : ℕ, P e → x ∈ D e ∧ x ∉ (N e).image c := by
      intro e
      by_cases h : P e
      · have lt := lt_of_le_of_lt (Finset.card_image_le (s := N e) (f := c)) (room e h)
        obtain ⟨x,a,b⟩ := Finset.not_subset.mp
          (show ¬ D e ⊆ (N e).image c from fun sub => (not_le_of_gt lt) (Finset.card_le_card sub))
        exact ⟨x,fun _ => ⟨a,b⟩⟩
      · exact ⟨0,fun p => (h p).elim⟩
    choose d hd using pick
    refine ⟨fun e => if r e < n then c e else d e,?_,?_⟩
    · rintro e ⟨p,h⟩
      dsimp only
      split
      · exact fit e ⟨p,by assumption⟩
      · exact (hd e p).1
    · rintro e f ⟨p,h⟩ ⟨q,j⟩ a
      have ne := sep e f p q a
      have rev : Adj g f e := by
        obtain ⟨z,v,u,w⟩ := a
        exact ⟨Ne.symm z,v,w,u⟩
      dsimp only
      split <;> split
      · exact pr e f ⟨p,by assumption⟩ ⟨q,by assumption⟩ a
      · intro eq
        exact (hd f q).2 (Finset.mem_image.mpr ⟨e,cover f e q p rev (by omega) (c e) (fit e ⟨p,by assumption⟩) (eq.symm ▸ (hd f q).1),eq⟩)
      · intro eq
        exact (hd e p).2 (Finset.mem_image.mpr ⟨f,cover e f p q a (by omega) (c f) (fit f ⟨q,by assumption⟩) (eq ▸ (hd e p).1),eq.symm⟩)
      · omega
#print axioms overlapLayers
end LECC.TwinArc

namespace LECC.TwinArc
open General TwinJoin
open scoped Classical
theorem overlapFinish {V E I : Type} {g : E → Sym2 V} {L : E → Finset ℕ}
    {P : E → Prop} {B : I → Block}
    (r : E → ℕ) (D : E → Finset ℕ) (N : E → Finset E)
    (n : ℕ) (bound : ∀ e, P e → r e < n)
    (cover : ∀ e f, P e → P f → Adj g e f → r f < r e → ∀ a, a ∈ D f → a ∈ D e → f ∈ N e)
    (sep : ∀ e f, P e → P f → Adj g e f → r e ≠ r f)
    (room : ∀ e, P e → (N e).card < (D e).card)
    (sub : ∀ e, P e → D e ⊆ L e)
    (part : {e // ¬ P e} → I) (pos : {e // ¬ P e} → ℕ)
    (len : ∀ e, pos e ≤ (B (part e)).T.length)
    (order : ∀ e f, Adj g e.val f.val → part e = part f ∧
      (Next (B (part e)) (pos e) (pos f) ∨ Next (B (part e)) (pos f) (pos e)))
    (safe : ∀ e a, a ∈ atN (B (part e)).A (B (part e)).T (pos e) →
      a ∈ L e.val ∧ ∀ f, P f → Adj g e.val f → a ∉ D f)
    (h : ∀ i, Budget (B i)) : ∃ w, Proper g w ∧ ∀ e, w e ∈ L e := by
  obtain ⟨c,fit,pr⟩ := overlapLayers r D N cover sep room n
  have m : ∀ e, P e → c e ∈ D e := fun e p => fit e ⟨p,bound e p⟩
  have hp : PrefixOK g L P c :=
    ⟨fun e p => sub e p (m e p),fun e f p q => pr e f ⟨p,bound e p⟩ ⟨q,bound f q⟩⟩
  refine mixedFinish ⟨part,pos,len,?_,order⟩ hp h
  intro e a ha
  obtain ⟨mem,avoid⟩ := safe e a ha
  exact Finset.mem_filter.mpr ⟨mem,fun f p adj eq => avoid f p adj (eq.symm ▸ m f p)⟩
#print axioms overlapFinish
end LECC.TwinArc
