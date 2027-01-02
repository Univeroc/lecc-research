import LECC_START_SPAN
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Rat.Cast.Order
namespace LECC.StartWeight
open Finset Submodule
open scoped Classical
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℚ V]

theorem pivots (q : I → V) (G : Finset V)
    (hq : ∀ i, q i ∈ span ℚ (G : Set V)) :
    ∃ S : Finset I, S.card ≤ G.card ∧ ∀ i, q i ∈ span ℚ (q '' (S : Set I)) := by
  obtain ⟨s,hs,hmax⟩ := exists_maximal_linearIndepOn ℚ q
  obtain ⟨hf,hc⟩ := exists_finite_card_le_of_finite_of_linearIndependent_of_span
    G.finite_toSet hs.id_image (by rintro _ ⟨i,_,rfl⟩; exact hq i)
  refine ⟨s.toFinset, ?_, ?_⟩
  · have eq : hf.toFinset = s.toFinset.image q := by ext; simp
    rw [eq, card_image_of_injOn (by simpa using hs.injOn)] at hc
    simpa using hc
  intro i
  rw [Set.coe_toFinset]
  by_cases hi : i ∈ s
  · exact subset_span ⟨i,hi,rfl⟩
  obtain ⟨a,ha,h⟩ := hmax i hi
  simpa [smul_smul, ha] using (span ℚ (q '' s)).smul_mem a⁻¹ h


theorem freeCoords (q : I → V) (G : Finset V)
    (hq : ∀ i, q i ∈ span ℚ (G : Set V)) :
    ∃ S : Finset I, S.card ≤ G.card ∧ ∀ a : I → ℚ,
      ∃ u : I → ℚ, (∀ i ∉ S, u i = a i) ∧ ∑ i, u i • q i = 0 := by
  obtain ⟨S,hS,h⟩ := pivots q G hq
  refine ⟨S,hS,fun a => ?_⟩
  have hm : -(∑ i ∈ Sᶜ, a i • q i) ∈ span ℚ (q '' (S : Set I)) :=
    neg_mem (sum_mem fun i _ => (span ℚ (q '' (S : Set I))).smul_mem _ (h i))
  obtain ⟨c,hc⟩ := (mem_span_image_finset_iff_exists_fun ℚ).mp hm
  let u := fun i => if hi : i ∈ S then c ⟨i,hi⟩ else a i
  refine ⟨u, fun i hi => by simp [u,hi], ?_⟩
  rw [← sum_add_sum_compl S]
  have ha : ∑ i ∈ Sᶜ, u i • q i = ∑ i ∈ Sᶜ, a i • q i :=
    sum_congr rfl fun i hi => by simp [u,mem_compl.mp hi]
  rw [ha, ← Finset.sum_attach]
  have hb : ∑ i ∈ S.attach, u i.val • q i.val = ∑ i : S, c i • q i.val := by
    apply sum_congr (by rfl)
    intro i _
    simp [u,i.property]
  rw [hb,hc,neg_add_cancel]

#print axioms freeCoords
end LECC.StartWeight

namespace LECC.StartWeight
open Finset Submodule
variable {I N : Type} [Fintype I]

def aug (f : I → N → ℚ) (i : I) : Option N → ℚ
  | none => 1
  | some n => f i n

theorem localKernel (f : I → N → ℚ) (G : Finset (Option N → ℚ))
    (hq : ∀ i, aug f i ∈ span ℚ (G : Set (Option N → ℚ))) :
    ∃ S : Finset I, S.card ≤ G.card ∧ ∀ a : I → ℚ,
      ∃ u : I → ℚ, (∀ i ∉ S, u i = a i) ∧ ∑ i, u i = 0 ∧
        ∀ n, ∑ i, u i * f i n = 0 := by
  obtain ⟨S,hS,h⟩ := freeCoords (aug f) G hq
  refine ⟨S,hS,fun a => ?_⟩
  obtain ⟨u,hu,he⟩ := h a
  refine ⟨u,hu,?_,fun n => ?_⟩
  · simpa [Finset.sum_apply,Pi.smul_apply,aug] using congrFun he none
  · simpa [Finset.sum_apply,Pi.smul_apply,aug] using congrFun he (some n)

#print axioms localKernel
end LECC.StartWeight

namespace LECC.StartWeight
open Finset Submodule
open scoped Classical
variable {E D F N I : Type} [Fintype E] [Fintype D] [Fintype F] [Fintype I]

theorem certifiedKernel (w : E → ℚ) (m : D → ℕ) (y : F → ℚ)
    (f : D → N → ℚ) (B : E → Finset (Option N → ℚ)) (onEdge : E → D → Prop)
    (inc : F → D → ℚ) (threshold : ℚ) (pick : E → I → D)
    (active : ∀ e i, 0 < m (pick e i) ∧ onEdge e (pick e i))
    (hw : ∀ e, 0 ≤ w e)
    (cover : ∀ g, ∑ d, (m d : ℚ) * inc g d = Fintype.card I)
    (dual : ∀ d, (∑ e, w e * (if onEdge e d ∧ aug f d ∉ span ℚ (B e : Set (Option N → ℚ))
      then (1 : ℚ) else 0)) ≤ ∑ g, y g * inc g d)
    (gap : (∑ e, w e * (B e).card) + (Fintype.card I : ℚ) * ∑ g, y g <
      threshold * ∑ e, w e) :
    ∃ e, 0 < w e ∧ ∃ S : Finset I, (S.card : ℚ) < threshold ∧ ∀ a : I → ℚ,
      ∃ u : I → ℚ, (∀ i ∉ S, u i = a i) ∧ ∑ i, u i = 0 ∧
        ∀ n, ∑ i, u i * f (pick e i) n = 0 := by
  obtain ⟨e,he,G,hG,h⟩ := generators w m y (aug f) B onEdge inc _ threshold hw cover dual gap
  obtain ⟨S,hS,hu⟩ := localKernel (fun i => f (pick e i)) G
    (fun i => h _ (active e i).1 (active e i).2)
  exact ⟨e,he,S,lt_of_le_of_lt (by exact_mod_cast hS) hG,hu⟩

#print axioms certifiedKernel
end LECC.StartWeight
