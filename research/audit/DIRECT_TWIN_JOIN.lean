import GeneralListEdgeColoringSpec

/-!
2027-01-01. Searched both spellings of list edge coloring and precoloring
extension on arXiv (1709.04027, 1711.01066, 2603.23139), Palomar revision
4901, GitHub, Goldbach OneHoleTransfer and Galvin local lists. No verified
general solution located. This is a direct gluing equivalence.
Online: all lists and chosen prefix colors are known before forming residues.
Kernel: no orientation assumption.
DP: equal-name deletion would require the actual correspondence instead.

Edges are indexed by E. No injectivity assumption on endpoints is made.
-/
namespace LECC.TwinJoin
open General
open scoped Classical

variable {V E : Type} (g : E → Sym2 V) (L : E → Finset ℕ) (P : E → Prop)
    (c : E → ℕ)

def PrefixOK : Prop :=
  (∀ e, P e → c e ∈ L e) ∧
  ∀ e f, P e → P f → Adj g e f → c e ≠ c f

noncomputable def residual (e : E) : Finset ℕ :=
  (L e).filter fun a => ∀ f, P f → Adj g e f → a ≠ c f

def tailEnds (e : {e // ¬ P e}) : Sym2 V := g e.val

theorem tailAdj (e f : {e // ¬ P e}) :
    Adj (tailEnds g P) e f ↔ Adj g e.val f.val :=
  ⟨fun h => ⟨fun eq => h.1 (Subtype.ext eq),h.2⟩,
   fun h => ⟨fun eq => h.1 (congrArg Subtype.val eq),h.2⟩⟩

def TailOK (d : {e // ¬ P e} → ℕ) : Prop :=
  Proper (tailEnds g P) d ∧ ∀ e, d e ∈ residual g L P c e.val

noncomputable def join (d : {e // ¬ P e} → ℕ) (e : E) : ℕ :=
  if h : P e then c e else d ⟨e,h⟩

theorem glue (d : {e // ¬ P e} → ℕ) (hp : PrefixOK g L P c)
    (hd : TailOK g L P c d) :
    Proper g (join P c d) ∧ (∀ e, join P c d e ∈ L e) ∧
    ∀ e, P e → join P c d e = c e := by
  have cross (e f) (he : ¬ P e) (hf : P f) (a : Adj g e f) :
      d ⟨e,he⟩ ≠ c f :=
    (Finset.mem_filter.mp (hd.2 ⟨e,he⟩)).2 f hf a
  refine ⟨?_,?_,fun e h => dite_eq_left h⟩
  · intro e f a
    unfold join
    by_cases he : P e
    · rw [dite_eq_left he]
      by_cases hf : P f
      · rw [dite_eq_left hf]
        exact hp.2 e f he hf a
      rw [dite_eq_right hf]
      obtain ⟨v,ve,vf⟩ := a.2
      exact (cross f e hf he ⟨a.1.symm,v,vf,ve⟩).symm
    rw [dite_eq_right he]
    by_cases hf : P f
    · rw [dite_eq_left hf]
      exact cross e f he hf a
    rw [dite_eq_right hf]
    exact hd.1 _ _ ((tailAdj g P _ _).mpr a)
  intro e
  unfold join
  split
  next he => exact hp.1 e he
  next he => exact (Finset.mem_filter.mp (hd.2 ⟨e,he⟩)).1

theorem exactExtension :
    (∃ w, Proper g w ∧ (∀ e, w e ∈ L e) ∧ ∀ e, P e → w e = c e) ↔
      PrefixOK g L P c ∧ ∃ d, TailOK g L P c d := by
  constructor
  · rintro ⟨w,hw,fit,agree⟩
    refine ⟨⟨?_,?_⟩,fun e => w e.val,?_,?_⟩
    · intro e he
      rw [← agree e he]
      exact fit e
    · intro e f he hf a
      rw [← agree e he,← agree f hf]
      exact hw e f a
    · exact fun e f a => hw _ _ ((tailAdj g P e f).mp a)
    intro e
    apply Finset.mem_filter.mpr
    refine ⟨fit _,?_⟩
    intro f hf a
    rw [← agree f hf]
    exact hw _ _ a
  rintro ⟨hp,d,hd⟩
  exact ⟨_,glue g L P c d hp hd⟩

theorem complete (hp : PrefixOK g L P c) (ht : ∃ d, TailOK g L P c d) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e := by
  obtain ⟨w,pr,fit,_⟩ := (exactExtension g L P c).mpr ⟨hp,ht⟩
  exact ⟨w,pr,fit⟩

#print axioms glue
#print axioms exactExtension
#print axioms complete
end LECC.TwinJoin
