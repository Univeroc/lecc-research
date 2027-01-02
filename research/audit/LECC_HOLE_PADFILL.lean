import LECC_HOLE_PADSHAPE

/-! # Forgetting the padded edges preserves the two colours requested at every terminal -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {A B L : Finset U} {x y v : U}
variable {K I J' : Finset E} {w : U} {α β γ : ℕ}
variable {H₁ H₂ : Finset V} {R R' : Prop}
variable {H₀ : Finset V} {Q : U → Prop}
variable {J₀ : U → Finset ℕ} {c' : E → ℕ}
variable {L₀ : U → Finset ℕ}
variable {A' : Finset (U ⊕ U)}
variable {c₀ : (E ⊕ (U × Fin 3)) → ℕ} {y₀ : U → ℕ}

namespace Pad

attribute [local instance 2100] sumChoice

def paint (l : E → U) (L₀ J₀ : U → Finset ℕ) (e : Edge E U) :=
  Sum.elim L₀ J₀ (left l e)

theorem pairUse (ok : Ink (left l) (right r) (paint l L₀ J₀) (graph l G) ∅ c₀)
    (hv : v ∈ tips l G) (two : (J₀ v).card = 2) :
    J₀ v = {c₀ (.inr (v,1)), c₀ (.inr (v,2))} := by
  have f := (new 1).mpr hv
  have g := (new 2).mpr hv
  have ne : c₀ (.inr (v,1)) ≠ c₀ (.inr (v,2)) :=
    fun eq => (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.snd (Sum.inr.inj (ok.left f g rfl eq)))
  exact twoMem two (ok.listed f) (ok.listed g) ne

theorem oldAt (ok : Ink (left l) (right r) (paint l L₀ J₀) (graph l G) ∅ c₀)
    (hv : v ∈ tips l G) (two : (J₀ v).card = 2) (sub : J₀ v ⊆ L₀ v)
    (three : (L₀ v).card = 3) (hi : i ∈ G) (li : l i = v) :
    c₀ (.inl i) ∈ J₀ v := by
  let a := c₀ (.inr (v,0))
  have av : a ∈ L₀ v := ok.listed ((new 0).mpr hv)
  have na : a ∉ J₀ v := by
    rw [pairUse ok hv two,mem_insert,mem_singleton]
    have ne (b : Fin 3) (nb : 0 ≠ b) : a ≠ c₀ (.inr (v,b)) :=
      fun eq => nb (congrArg Prod.snd (Sum.inr.inj
        (ok.plain ((new 0).mpr hv) ((new b).mpr hv) rfl eq)))
    exact not_or.mpr ⟨ne 1 (by decide),ne 2 (by decide)⟩
  have same := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨av,sub⟩)
    (by rw [card_insert_of_notMem na,two,three])
  have cv : c₀ (.inl i) ∈ L₀ v := li ▸ (show c₀ (.inl i) ∈ L₀ (l i) from ok.listed (old.mpr hi))
  rw [← same,mem_insert] at cv
  apply cv.resolve_left
  intro eq
  cases ok.left (old.mpr hi) ((new 0).mpr hv) (by simp [left,li]) eq

theorem unpad (ok : Complete (left l) (right r) (graph l G) (paint l L₀ J₀))
    (three : ∀ v ∈ G.image l, (L₀ v).card = 3)
    (short : ∀ v ∈ tips l G, (J₀ v).card = 2 ∧ J₀ v ⊆ L₀ v) :
    Complete l r G (fun e => if l e ∈ tips l G then J₀ (l e) else L₀ (l e)) := by
  obtain ⟨c,hc⟩ := ok
  refine ⟨fun e => c (.inl e),⟨?_,?_,?_⟩⟩
  · intro e he
    by_cases ht : l e ∈ tips l G
    · rw [ite_eq_left ht]
      exact oldAt hc ht (short _ ht).1 (short _ ht).2 (three _ (inImage _ he)) he rfl
    rw [ite_eq_right ht]
    exact hc.listed (old.mpr he)
  · intro i j hi hj eq cc
    exact Sum.inl.inj (hc.left (old.mpr hi) (old.mpr hj) (congrArg Sum.inl eq) cc)
  rw [sdiff_empty]
  intro i j hi hj eq cc
  exact Sum.inl.inj (hc.plain (old.mpr hi) (old.mpr hj) (congrArg Sum.inl eq) cc)

end Pad

#print axioms Pad.unpad

end
end LECC.Splice

