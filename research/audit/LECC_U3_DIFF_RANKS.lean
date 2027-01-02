import LECC_U3_DIFF_FINISH

/-! Complete rank assignments with one extra unnumbered cell on each compensating row. -/
noncomputable section
namespace U3DiffPrivate.RowCore
open Finset U3DiffOverlap
open scoped Classical

variable {n : ℕ} {P : Finset ℕ} {x : Word n} {z : Col n}
    {F : Row n → Tag P → Slot n} {R : Finset (Row n)}
    {good : Row n → Col n → Prop} {y : Row n → Word n}
    {q j : Row n → Col n} {u : Cell n → ℕ}

def rankTag : Tag P → ℕ
  | none => 1
  | some p => Rectangle.code P p.val + 1

theorem rankTag.positive (t : Tag P) : 1 ≤ rankTag t := by
  cases t <;> simp [rankTag]

theorem rankTag.cap (t : Tag P) : rankTag t ≤ P.card+1 := by
  cases t with
  | none => simp [rankTag]
  | some p =>
    have h := (P.equivFin p).isLt
    rw [rankTag,Rectangle.code,dite_eq_left p.property]
    omega

theorem rankTag.inj (P : Finset ℕ) :
    Function.Injective (rankTag : Tag P → ℕ) := by
  intro a b eq
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some p =>
      rw [rankTag,rankTag] at eq
      have := Rectangle.positive P p.val
      omega
  | some p =>
    cases b with
    | none =>
      rw [rankTag,rankTag] at eq
      have := Rectangle.positive P p.val
      omega
    | some r =>
      rw [rankTag,rankTag] at eq
      exact congrArg some (Subtype.ext (Rectangle.injective P (Nat.succ.inj eq)))

def vetoCode (P : Finset ℕ) (x : Word n) (i : Col n) :=
  if x i ∈ P then Rectangle.code P (x i) + 1 else 0

theorem vetoCode.cap (small : P.card ≤ n) (x : Word n) (i : Col n) :
    vetoCode P x i ≤ n+1 := by
  unfold vetoCode
  split
  next m => exact (rankTag.cap (P := P) (some ⟨x i,m⟩)).trans (Nat.succ_le_succ small)
  omega

def keepCols (R : Finset (Row n)) (j : Row n → Col n) (b : Row n) :=
  if b ∈ R then univ.erase (j b) else univ

@[simp] theorem kept {b : Row n} {i : Col n} :
    i ∈ keepCols R j b ↔ (b ∈ R → i ≠ j b) := by
  unfold keepCols
  split <;> simp_all

structure Scheduled (P : Finset ℕ) (x : Word n) (R : Finset (Row n))
    (good : Row n → Col n → Prop) (y : Row n → Word n)
    (q j : Row n → Col n) (u : Cell n → ℕ) : Prop where
  labels : Numbering (keepCols R j) (n+1) u
  low : ∀ b, u (b,q b) = 1
  safe : ∀ b, good b (q b)
  diff : ∀ b ∈ R, y b (q b) ≠ y b (j b)
  avoid : ∀ a, a.2 ∈ keepCols R j a.1 → u a ≠ vetoCode P x a.2

def reading (F : Row n → Tag P → Slot n) (u : Cell n → ℕ) (e : Cell n) :=
  if m : e.2 ∈ front F e.1 then rankTag (mem_front.mp m).choose
  else P.card + 1 + u e

theorem front_rank (f : SlotBoard P x z F) (u : Cell n → ℕ) (e : Cell n)
    (t : Tag P) (m : F e.1 t = some e.2) :
    reading F u e = rankTag t := by
  have h : e.2 ∈ front F e.1 := mem_front.mpr ⟨t,m⟩
  rw [reading,dite_eq_left h]
  exact congrArg rankTag (f.inj e.1 ((mem_front.mp h).choose_spec.trans m.symm))

theorem Ready.two_cases (w : Ready P x z R good y F q j)
    (h : Numbering (openCols F R j) (n-P.card) u)
    (e : Cell n) (m : e.2 ∈ keepCols R j e.1) :
    (∃ t, F e.1 t = some e.2 ∧ reading F u e = rankTag t) ∨
      (e.2 ∈ openCols F R j e.1 ∧ reading F u e = P.card + 1 + u e ∧
        P.card + 1 < reading F u e) := by
  by_cases p : e.2 ∈ front F e.1
  · obtain ⟨t,mt⟩ := mem_front.mp p
    exact Or.inl ⟨t,mt,front_rank w.board _ _ _ mt⟩
  have off := mem_openCols.mpr ⟨p,kept.mp m⟩
  have pos := h.lo e off
  exact Or.inr ⟨off,by rw [reading,dite_eq_right p],
    by rw [reading,dite_eq_right p]; omega⟩

theorem Ready.toScheduled (w : Ready P x z R good y F q j)
    (small : P.card ≤ n) (h : Numbering (openCols F R j) (n-P.card) u) :
    Scheduled P x R good y q j (reading F u) := by
  refine ⟨⟨?_,?_,?_⟩,?_,fun b => w.first _ _ (w.firstAt b),
    fun b mb => (w.extra b mb).2,?_⟩
  · intro e m
    rcases w.two_cases h e m with ⟨t,_,eq⟩|⟨_,_,lt⟩
    · rw [eq]; exact rankTag.positive _
    omega
  · intro e m
    rcases w.two_cases h e m with ⟨t,_,eq⟩|⟨off,eq,_⟩
    · rw [eq]; exact (rankTag.cap t).trans (Nat.succ_le_succ small)
    have := h.hi _ off
    omega
  · intro a ma b mb meet eq
    rcases w.two_cases h a ma with ⟨t,mt,et⟩|⟨oa,ea,la⟩ <;>
      rcases w.two_cases h b mb with ⟨r,mr,er⟩|⟨ob,eb,lb⟩
    · have same := rankTag.inj P (et.symm.trans (eq.trans er))
      subst r
      rcases meet with row|col
      · rw [row] at mt
        exact Prod.ext row (Option.some.inj (mt.symm.trans mr))
      rw [col] at mt
      exact Prod.ext (w.board.apart mt mr) col
    · have := rankTag.cap t
      omega
    · have := rankTag.cap r
      omega
    exact h.apart _ oa _ ob meet (by omega)
  · intro b
    exact front_rank w.board _ _ none (w.firstAt b)
  · intro a ma eq
    by_cases m : x a.2 ∈ P
    · let p : Tag P := some ⟨x a.2,m⟩
      have ve : vetoCode P x a.2 = rankTag p := ite_eq_left m
      rw [ve] at eq
      rcases w.two_cases h a ma with ⟨t,mt,et⟩|⟨_,_,lt⟩
      · have same := rankTag.inj P (et.symm.trans eq)
        rw [same] at mt
        exact w.board.usable mt (by simp [p,omitAt])
      have := rankTag.cap p
      omega
    rw [vetoCode,ite_eq_right m] at eq
    rcases w.two_cases h a ma with ⟨t,_,et⟩|⟨_,_,lt⟩
    · have := rankTag.positive t
      omega
    omega

theorem schedule (hn : 2 ≤ n) (occ : ∀ p ∈ P, ∃ i, x i = p)
    (small : P.card ≤ n) (non : P.Nonempty)
    (size : R.card = repeats P x)
    (one : ∀ b c, b ≠ c → ∀ i, good b i ∨ good c i)
    (known : ∀ b i, x i ∈ P → good b i)
    (ok : ∀ b ∈ R, ∀ i, good b i)
    (spread : Spread P R y) :
    ∃ q j u, Scheduled P x R good y q j u := by
  have var (b : Row n) (mb : b ∈ R) : ∃ i j, y b i ≠ y b j := by
    by_contra! flat
    let a := y b 0
    have eq : univ.filter (fun i => y b i = a) = univ := by ext i; simp [a,flat i 0]
    have le := spread b mb a
    rw [eq,card_univ,Fintype.card_fin] at le
    have := card_pos.mpr non
    omega
  obtain ⟨z,F,w⟩ := place hn occ small non size one known ok var
  obtain ⟨q,j,r⟩ := w.reserve spread
  obtain ⟨u,h⟩ := r.ordinary
  exact ⟨q,j,_,r.toScheduled small h⟩

#print axioms schedule
end U3DiffPrivate.RowCore
end
