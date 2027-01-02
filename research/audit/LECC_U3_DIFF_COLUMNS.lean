import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose

/-!
Selecting a row of an incidence array.  Each column has exactly d symbols and
each symbol occurs in at most d columns.  Hall's theorem is used twice to
saturate both the columns and all symbols of degree d.
-/
namespace U3DiffOverlap.Columns

open Finset

variable {I S H : Type*} {d : ℕ}

/-- Combine one injection from all columns and one from the required symbols. -/
inductive Reach (f : I → S) (g : H → I) (val : H → S) : I → Prop
  | start (i) (uncovered : ¬ ∃ h, g h = i) : Reach f g val i
  | step (i) (u : Reach f g val i) (h : H) (link : f i = val h) : Reach f g val (g h)

theorem combine (P : I → Finset S) (val : H → S) (hv : Function.Injective val)
    (f : I → S) (hf : Function.Injective f) (af : ∀ i, f i ∈ P i)
    (g : H → I) (hg : Function.Injective g) (ag : ∀ h, val h ∈ P (g h)) :
    ∃ w : I → S, Function.Injective w ∧ (∀ i, w i ∈ P i) ∧ ∀ h, ∃ i, w i = val h := by
  classical
  let A := Reach f g val
  have choices : ∀ i, ∃ c, c ∈ P i ∧
      ((A i ∧ c = f i) ∨ (¬A i ∧ ∃ h, g h = i ∧ c = val h)) := by
    intro i
    by_cases hi : A i
    · exact ⟨f i, af i, Or.inl ⟨hi, rfl⟩⟩
    have : ∃ h, g h = i := by
      by_contra no
      exact hi (.start i no)
    obtain ⟨h, eq⟩ := this
    exact ⟨val h, eq ▸ ag h, Or.inr ⟨hi, h, eq, rfl⟩⟩
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice choices
  refine ⟨w, ?_, fun i => (hw i).1, ?_⟩
  · intro i j eq
    rcases (hw i).2 with ⟨a, wi⟩|⟨na, h, gi, wi⟩ <;>
      rcases (hw j).2 with ⟨b, wj⟩|⟨nb, l, gj, wj⟩
    · exact hf (wi.symm.trans (eq.trans wj))
    · exact (nb (gj ▸ Reach.step i a l (wi.symm.trans (eq.trans wj)))).elim
    · exact (na (gi ▸ Reach.step j b h (wj.symm.trans (eq.symm.trans wi)))).elim
    · exact gi.symm.trans ((congrArg g (hv (wi.symm.trans (eq.trans wj)))).trans gj)
  · intro h
    have back : ∀ i, A i → g h = i → ∃ j, A j ∧ f j = val h := by
      intro i a eq
      cases a with
      | start i no => exact (no ⟨h, eq⟩).elim
      | step j u l link => exact ⟨j, u, (hg eq).symm ▸ link⟩
    rcases (hw (g h)).2 with ⟨a, _⟩|⟨_, l, eq, wv⟩
    · obtain ⟨j, aj, fj⟩ := back (g h) a rfl
      rcases (hw j).2 with ⟨_, wj⟩|⟨na, _⟩
      · exact ⟨j, wj.trans fj⟩
      · exact (na aj).elim
    · exact ⟨g h, wv.trans (congrArg val (hg eq))⟩

variable [Fintype I] [DecidableEq S]

def occ (P : I → Finset S) (v : S) : Finset I := univ.filter (fun i => v ∈ P i)

@[simp]
theorem mem_occ {P : I → Finset S} {v : S} {i : I} : i ∈ occ P v ↔ v ∈ P i := by
  simp [occ]

theorem representatives (P : I → Finset S) (hd : 0 < d)
    (left : ∀ i, d ≤ (P i).card) (right : ∀ v, (occ P v).card ≤ d) :
    ∃ f : I → S, Function.Injective f ∧ ∀ i, f i ∈ P i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' P).mp
  intro A
  let U := A.biUnion P
  have h₁ (i) (hi : i ∈ A) : d ≤ (U.filter (fun v => v ∈ P i)).card := by
    refine (left i).trans (card_le_card ?_)
    exact fun v hv => mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, hi, hv⟩, hv⟩
  have h₂ (v) : (A.filter (fun i => v ∈ P i)).card ≤ d := by
    refine le_trans (card_le_card ?_) (right v)
    exact fun i hi => mem_occ.mpr (mem_filter.mp hi).2
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    A.card * d = ∑ _i ∈ A, d := by simp
    _ ≤ ∑ i ∈ A, (U.filter (fun v => v ∈ P i)).card := sum_le_sum h₁
    _ = ∑ v ∈ U, (A.filter (fun i => v ∈ P i)).card := by
      simp_rw [card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ ≤ ∑ _v ∈ U, d := sum_le_sum (fun v _ => h₂ v)
    _ = U.card * d := by simp

/-- A transversal that covers every symbol whose degree is exactly d. -/
theorem saturated (P : I → Finset S) (hd : 0 < d)
    (left : ∀ i, (P i).card = d) (right : ∀ v, (occ P v).card ≤ d) :
    ∃ f : I → S, Function.Injective f ∧ (∀ i, f i ∈ P i) ∧
      ∀ v, (occ P v).card = d → ∃ i, f i = v := by
  classical
  obtain ⟨f, hf, af⟩ := representatives P hd (fun i => (left i).ge) right
  let heavy := (univ.biUnion P).filter (fun v => (occ P v).card = d)
  let Q : heavy → Finset I := fun h => occ P h.val
  have lQ (h : heavy) : d ≤ (Q h).card := (mem_filter.mp h.property).2.ge
  have rQ (i) : (occ Q i).card ≤ d := by
    rw [← left i]
    apply card_le_card_of_injOn (fun h : heavy => h.val)
    · intro h hh
      exact (mem_occ (P := P)).mp ((mem_occ (P := Q)).mp hh)
    · exact fun _ _ _ _ eq => Subtype.ext eq
  obtain ⟨g, hg, ag⟩ := representatives Q hd lQ rQ
  obtain ⟨w, hw, aw, cover⟩ := combine P (fun h : heavy => h.val) Subtype.val_injective
    f hf af g hg (fun h => mem_occ.mp (ag h))
  refine ⟨w, hw, aw, ?_⟩
  intro v hv
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (occ P v).card from hv.symm ▸ hd)
  exact cover ⟨v, mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, mem_occ.mp hi⟩, hv⟩⟩

theorem peel (P : I → Finset S)
    (left : ∀ i, (P i).card = d+1) (right : ∀ v, (occ P v).card ≤ d+1) :
    ∃ f : I → S, Function.Injective f ∧ (∀ i, f i ∈ P i) ∧
      ∀ v, (occ (fun i => (P i).erase (f i)) v).card ≤ d := by
  obtain ⟨f, hf, af, cover⟩ := saturated P (Nat.succ_pos d) left right
  refine ⟨f, hf, af, ?_⟩
  intro v
  let Q := fun i => (P i).erase (f i)
  have sub : occ Q v ⊆ occ P v := fun _ hi =>
    (mem_occ (P := P)).mpr (mem_erase.mp ((mem_occ (P := Q)).mp hi)).2
  rcases Nat.eq_or_lt_of_le (right v) with eq|lt
  · obtain ⟨i, hi⟩ := cover v eq
    have strict : occ Q v ⊂ occ P v := by
      refine ⟨sub, ?_⟩
      intro rev
      have mem : i ∈ occ P v := mem_occ.mpr (hi ▸ af i)
      exact (mem_erase.mp ((mem_occ (P := Q)).mp (rev mem))).1 hi.symm
    have := card_lt_card strict
    exact Nat.le_of_lt_succ (this.trans_eq eq)
  · exact Nat.le_of_lt_succ (lt_of_le_of_lt (card_le_card sub) lt)

structure Board (P : I → Finset S) (A : Fin d → I → S) : Prop where
  member : ∀ b i, A b i ∈ P i
  row : ∀ b, Function.Injective (A b)
  col : ∀ i, Function.Injective (fun b => A b i)

/-- Split a left-regular bipartite incidence graph into d matchings. -/
theorem decompose (d : ℕ) (P : I → Finset S)
    (left : ∀ i, (P i).card = d) (right : ∀ v, (occ P v).card ≤ d) :
    ∃ A : Fin d → I → S, Board P A := by
  induction d generalizing P with
  | zero =>
    refine ⟨fun b => Fin.elim0 b, ⟨?_, ?_, ?_⟩⟩
    · exact fun b => Fin.elim0 b
    · exact fun b => Fin.elim0 b
    · exact fun i b => Fin.elim0 b
  | succ d ih =>
    obtain ⟨f, hf, af, right'⟩ := peel P left right
    let Q := fun i => (P i).erase (f i)
    have left' (i) : (Q i).card = d := by
      unfold Q
      rw [card_erase_of_mem (af i), left]
      rfl
    obtain ⟨W, hW⟩ := ih Q left' right'
    let A : Fin (d+1) → I → S := Fin.cons f W
    have diff (b : Fin d) (i) : W b i ≠ f i := (mem_erase.mp (hW.member b i)).1
    refine ⟨A, ⟨?_, ?_, ?_⟩⟩
    · intro b i
      cases b using Fin.cases with
      | zero => exact af i
      | succ b => exact (mem_erase.mp (hW.member b i)).2
    · intro b
      cases b using Fin.cases with
      | zero => exact hf
      | succ b => exact hW.row b
    · intro i a b eq
      cases a using Fin.cases <;> cases b using Fin.cases
      · rfl
      · exact ((diff _ i) eq.symm).elim
      · exact ((diff _ i) eq).elim
      · exact congrArg Fin.succ (hW.col i eq)

#print axioms combine
#print axioms representatives
#print axioms saturated
#print axioms peel
#print axioms decompose

end U3DiffOverlap.Columns
