import GeneralListEdgeColoringSpec
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# An obstruction of maximum degree two

Use the adjacency of real edges, restricted to a set T. Lists of size
at least two and a colouring of T minus e force the two lists on any
adjacent pair through e to agree if there is no complete colouring.
The proof only uses the parity of the sum of degrees. In particular
it needs no enumeration of paths or cycles.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {e f : E} {T : Finset E}
  {L : E → Finset ℕ}

theorem flip (h : Adj g e f) : Adj g f e := by
  obtain ⟨ne,v,ve,vf⟩ := h
  exact ⟨ne.symm,v,vf,ve⟩

def nbr (g : E → Sym2 V) (T : Finset E) (e : E) := T.filter (Adj g e)
@[simp] theorem nbrMem : f ∈ nbr g T e ↔ f ∈ T ∧ Adj g e f := mem_filter

theorem hand (g : E → Sym2 V) (T : Finset E) :
    ∃ m : ℕ, ∑ f ∈ T, (nbr g T f).card = m+m := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert e T no ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m + (nbr g T e).card,?_⟩
    have atE : nbr g (insert e T) e = nbr g T e := by
      simp [nbr,filter_insert,Adj]
    have other (f : E) :
        (nbr g (insert e T) f).card = (nbr g T f).card + if Adj g e f then 1 else 0 := by
      have h : e ∉ nbr g T f := fun a => no (nbrMem.mp a).1
      by_cases adj : Adj g e f
      · rw [show nbr g (insert e T) f = insert e (nbr g T f) by
              simp [nbr,filter_insert,flip adj],card_insert_of_notMem h,ite_eq_left adj]
      have n : ¬ Adj g f e := fun a => adj (flip a)
      simp [nbr,filter_insert,n,adj]
    rw [sum_insert no,atE,sum_congr (s₂ := T) rfl (fun f _ => other f),sum_add_distrib,hm]
    have eq : (∑ f ∈ T, if Adj g e f then 1 else 0) = (nbr g T e).card := by
      rw [← sum_filter]
      simp [nbr]
    rw [eq]
    omega

def Valid (g : E → Sym2 V) (T : Finset E) (L : E → Finset ℕ) (c : E → ℕ) : Prop :=
  (∀ e ∈ T, c e ∈ L e) ∧ ∀ e ∈ T, ∀ f ∈ T, Adj g e f → c e ≠ c f

def Feasible (g : E → Sym2 V) (T : Finset E) (L : E → Finset ℕ) : Prop :=
  ∃ c, Valid g T L c

theorem Valid.add {c : E → ℕ} (ok : Valid g (T.erase e) L c)
    {x : ℕ} (hx : x ∈ L e) (safe : ∀ f ∈ nbr g T e, x ≠ c f) :
    Valid g T L (Function.update c e x) := by
  constructor
  · intro f hf
    by_cases h : f = e
    · subst f
      simpa
    rw [Function.update_of_ne h]
    exact ok.1 f (mem_erase.mpr ⟨h,hf⟩)
  intro i hi j hj ij
  by_cases ie : i = e
  · subst i
    rw [Function.update_self,Function.update_of_ne ij.1.symm]
    exact safe j (nbrMem.mpr ⟨hj,ij⟩)
  rw [Function.update_of_ne ie]
  by_cases je : j = e
  · subst j
    rw [Function.update_self]
    exact Ne.symm (safe i (nbrMem.mpr ⟨hi,flip ij⟩))
  rw [Function.update_of_ne je]
  exact ok.2 i (mem_erase.mpr ⟨ie,hi⟩) j (mem_erase.mpr ⟨je,hj⟩) ij

theorem minBad (bad : ¬ Feasible g T L) :
    ∃ U ⊆ T, ¬ Feasible g U L ∧ ∀ e ∈ U, (L e).card ≤ (nbr g U e).card := by
  let B := T.powerset.filter (fun U => ¬ Feasible g U L)
  obtain ⟨U,hu,low⟩ := exists_min_image B card ⟨T,mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _),bad⟩⟩
  obtain ⟨sub,no⟩ := mem_filter.mp hu
  refine ⟨U,mem_powerset.mp sub,no,?_⟩
  intro e he
  have yes : Feasible g (U.erase e) L := by
    by_contra neg
    exact (not_le.mpr (card_erase_lt_of_mem he)) (low _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)),neg⟩))
  obtain ⟨c,hc⟩ := yes
  by_contra! lt
  obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ((nbr g U e).image c).card < (L e).card from card_image_le.trans_lt lt)
  exact no ⟨_,hc.add hx (fun f hf eq => out (mem_image.mpr ⟨f,hf,eq.symm⟩))⟩

#print axioms hand
#print axioms minBad

theorem pinTwo (bad : ¬ Feasible g T L) (near : Feasible g (T.erase e) L)
    (sz : ∀ i ∈ T, 2 ≤ (L i).card) (bound : ∀ i ∈ T, (nbr g T i).card ≤ 2)
    (he : e ∈ T) (hf : f ∈ nbr g T e) : L e ⊆ L f := by
  intro x hx
  by_contra nx
  let B (i : E) := if Adj g e i then (L i).erase x else L i
  have nope : ¬ Feasible g (T.erase e) B := by
    rintro ⟨c,ok⟩
    have hc (i) (hi : i ∈ T.erase e) : c i ∈ L i ∧ (Adj g e i → c i ≠ x) := by
      have m := ok.1 i hi
      by_cases h : Adj g e i
      · simp only [B,h,↓reduceIte,mem_erase] at m
        exact ⟨m.2,fun _ => m.1⟩
      exact ⟨by simpa [B,h] using m,fun a => (h a).elim⟩
    have orig : Valid g (T.erase e) L c := ⟨fun i hi => (hc i hi).1,ok.2⟩
    apply bad
    refine ⟨_,orig.add hx ?_⟩
    rintro i hi
    obtain ⟨hit,a⟩ := nbrMem.mp hi
    exact Ne.symm ((hc i (mem_erase.mpr ⟨a.1.symm,hit⟩)).2 a)
  obtain ⟨U,sub,fail,lo⟩ := minBad nope
  have no : e ∉ U := fun h => notMem_erase _ _ (sub h)
  have incl : insert e U ⊆ T := insert_subset he (sub.trans (erase_subset ..))
  have le (i) (hi : i ∈ U) : (nbr g (insert e U) i).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ incl)).trans (bound i (incl (mem_insert_of_mem hi)))
  have eq (i) (hi : i ∈ U) : (nbr g (insert e U) i).card = 2 := by
    have upper := le i hi
    have lower := lo i hi
    have size := sz i (mem_erase.mp (sub hi)).2
    by_cases a : Adj g e i
    · have add : (nbr g (insert e U) i).card = (nbr g U i).card + 1 := by
        rw [show nbr g (insert e U) i = insert e (nbr g U i)
              by simp [nbr,filter_insert,flip a],card_insert_of_notMem]
        exact fun mem => no (nbrMem.mp mem).1
      have rem := card_le_card_sdiff_add_card (s := L i) (t := {x})
      rw [sdiff_singleton_eq_erase,card_singleton] at rem
      simp only [B,a,↓reduceIte] at lower
      omega
    simp only [B,a,↓reduceIte] at lower
    have inc := card_le_card (filter_subset_filter (Adj g i) (subset_insert e U))
    change (nbr g U i).card ≤ (nbr g (insert e U) i).card at inc
    omega
  have nf : f ∉ U := by
    intro h
    have af := (nbrMem.mp hf).2
    have lower := lo f h
    simp only [B,af,↓reduceIte,erase_eq_of_notMem nx] at lower
    have size := sz f (nbrMem.mp hf).1
    have lt : (nbr g U f).card < (nbr g (insert e U) f).card :=
      card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _ (subset_insert _ _))).mpr
        ⟨e,nbrMem.mpr ⟨mem_insert_self ..,flip af⟩,fun k => no (nbrMem.mp k).1⟩)
    exact (not_le.mpr lt) ((le _ h).trans (size.trans lower))
  have positive : (nbr g (insert e U) e).Nonempty := by
    by_contra none
    obtain ⟨c,ok⟩ := near
    apply fail
    refine ⟨c,?_,fun i hi j hj => ok.2 _ (sub hi) _ (sub hj)⟩
    intro i hi
    have na : ¬ Adj g e i := fun a => none ⟨i,nbrMem.mpr ⟨mem_insert_of_mem hi,a⟩⟩
    simpa [B,na] using ok.1 i (sub hi)
  have small : (nbr g (insert e U) e).card < (nbr g T e).card := by
    apply card_lt_card
    apply (ssubset_iff_of_subset (filter_subset_filter _ incl)).mpr
    exact ⟨f,hf,fun h => nf ((mem_insert.mp (nbrMem.mp h).1).resolve_left
      (nbrMem.mp hf).2.1.symm)⟩
  obtain ⟨m,hs⟩ := hand g (insert e U)
  rw [sum_insert no,sum_congr (s₂ := U) rfl eq,sum_const,smul_eq_mul] at hs
  have := card_pos.mpr positive
  have := bound e he
  omega

#print axioms pinTwo

end
end LECC.Hole
