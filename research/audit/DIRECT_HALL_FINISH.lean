import DIRECT_NORMALIZE
import Mathlib.Combinatorics.Hall.Finite
namespace LECC.TwinLayout
open General TwinJoin Finset
open scoped Classical
theorem hallFinish {V E I : Type} [Fintype E] [Finite I]
    (g : E → Sym2 V) (L : E → Finset ℕ) (P : E → Prop)
    (ind : ∀ e f, P e → P f → ¬ Adj g e f)
    (d : Rest P → Bool) (color : ∀ x y : Rest P, Adj g x.val y.val → d x ≠ d y)
    (k : ℕ) (size : ∀ e, P e → k < (L e).card)
    (slots : I → Finset (E × Fin k)) (val : I → E → ℕ)
    (hall : ∀ s : Finset I, s.card ≤ (s.biUnion slots).card)
    (used : ∀ i z, z ∈ slots i → P z.1)
    (cover : ∀ c, PrefixOK g L P c → ∀ Q b, Forced g L P c Q b →
      ∀ x : Rest Q, ¬ (D g L Q b x).Nonempty →
      ∃ i, ∀ z ∈ slots i, c z.1 = val i z.1) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e := by
  obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' slots).mp hall
  let bad (z : E × Fin k) : ℕ :=
    if h : ∃ i, f i = z then val h.choose z.1 else 0
  have hit (i : I) : bad (f i) = val i (f i).1 := by
    have h : ∃ j, f j = f i := ⟨i,rfl⟩
    simp only [bad,dite_eq_left h]
    rw [inj h.choose_spec]
  have pick : ∀ e, ∃ a : ℕ, P e → a ∈ L e ∧ ∀ t, a ≠ bad (e,t) := by
    intro e
    by_cases p : P e
    · let B := univ.image (fun t : Fin k => bad (e,t))
      have le : B.card ≤ k := by
        exact Finset.card_image_le.trans (by simp)
      obtain ⟨a,m,n⟩ := Finset.not_subset.mp (show ¬ L e ⊆ B from
        fun sub => (not_le_of_gt (size e p)) ((card_le_card sub).trans le))
      exact ⟨a,fun _ => ⟨m,fun t eq => n (mem_image.mpr ⟨t,mem_univ _,eq.symm⟩)⟩⟩
    · exact ⟨0,fun h => (p h).elim⟩
  choose c hc using pick
  have hp : PrefixOK g L P c :=
    ⟨fun e p => (hc e p).1,fun e f p q a => (ind e f p q a).elim⟩
  have ok : ∃ w, Extends g L P c w := by
    apply (exactObstruction g L P c hp d color).mpr
    intro Q b h x
    by_contra fail
    obtain ⟨i,pat⟩ := cover c hp Q b h x fail
    exact (hc _ (used i _ (mem i))).2 (f i).2 ((pat _ (mem i)).trans (hit i).symm)
  obtain ⟨w,pr,fit,_⟩ := ok
  exact ⟨w,pr,fit⟩
#print axioms hallFinish
end LECC.TwinLayout
