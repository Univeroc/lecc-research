import GeneralListEdgeColoringSpec
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic

/-!
A two-way split by a rank budget. Elements of E are individual edges.
A side supplies the ordered predecessors within the star of each edge.
No colours appear in the response computation, only the group sizes.
-/
namespace LECC.Threshold
open Finset
open scoped Classical
noncomputable section
variable {E : Type}

inductive Chain (b : E → List E) : List E → Prop
  | nil : Chain b []
  | snoc {l : List E} (e : E) : Chain b l → b e = l → Chain b (l ++ [e])

def Good (b : E → List E) : Prop := ∀ e, Chain b (b e)

def step (a q : E → ℕ) (d : ℕ) (e : E) : ℕ :=
  if d + q e < a e then d + 1 else d

def reply (b : E → List E) (a q : E → ℕ) : E → ℕ :=
  fun e => (b e).foldl (step a q) 0

def count (X : E → Prop) (l : List E) : ℕ := (l.filter (fun e => decide (X e))).length

theorem reply_anti (b : E → List E) (a : E → ℕ) : Antitone (reply b a) := by
  intro p q pq e
  have aux (l : List E) (d d' : ℕ) (le : d ≤ d') :
      l.foldl (step a q) d ≤ l.foldl (step a p) d' := by
    induction l generalizing d d' with
    | nil => exact le
    | cons j l ih =>
      apply ih
      have ord : p j ≤ q j := pq j
      unfold step
      split_ifs <;> omega
  exact aux (b e) 0 0 le_rfl

theorem reply_le (b : E → List E) (a q : E → ℕ) (e : E) :
    reply b a q e ≤ (b e).length := by
  have aux (l : List E) (d : ℕ) : l.foldl (step a q) d ≤ d + l.length := by
    induction l generalizing d with
    | nil => simp
    | cons j l ih =>
      simp only [List.foldl_cons, List.length_cons]
      have h := ih (step a q d j)
      have : step a q d j ≤ d + 1 := by unfold step; split <;> omega
      omega
  simpa only [reply, Nat.zero_add] using aux (b e) 0

theorem as_count {b : E → List E} (good : Good b) (a q : E → ℕ)
    (X : E → Prop) (take : ∀ e, X e ↔ reply b a q e + q e < a e) (e : E) :
    reply b a q e = count X (b e) := by
  have aux (l : List E) (h : Chain b l) :
      l.foldl (step a q) 0 = count X l := by
    induction h with
    | nil => rfl
    | @snoc l j _ bj ih =>
      have tj := take j
      unfold reply at tj
      rw [bj] at tj
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hj : X j
      · rw [step, ite_eq_left (tj.mp hj), ih]
        simp [count, hj]
      · rw [step, ite_eq_right (mt tj.mpr hj), ih]
        simp [count, hj]
  exact aux (b e) (good e)

theorem complement (X : E → Prop) (l : List E) :
    count X l + count (fun f => ¬ X f) l = l.length := by
  unfold count
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases hj : X j <;> simp [hj] at ih ⊢ <;> omega

variable [Fintype E]

theorem bounded_fixed (F : (E → ℕ) → E → ℕ) (u : E → ℕ)
    (mono : Monotone F) (cap : ∀ p, F p ≤ u) : ∃ p, F p = p := by
  have aux (n : ℕ) (p : E → ℕ) (up : p ≤ F p)
      (bound : ∑ e, u e ≤ (∑ e, p e) + n) : ∃ z, F z = z := by
    induction n generalizing p with
    | _ =>
      by_cases same : F p = p
      · exact ⟨p, same⟩
      have inc : ∑ e, p e < ∑ e, F p e := by
        apply sum_lt_sum (fun e _ => up e)
        by_contra! no
        exact same (funext fun e => le_antisymm (no e (mem_univ e)) (up e))
      first
      | (have bound' : ∑ e, F p e ≤ ∑ e, u e := sum_le_sum fun e _ => cap p e
         omega)
      | (rename_i n ih
         exact ih (F p) (mono up) (by omega))
  exact aux (∑ e, u e) (fun _ => 0) (fun _ => Nat.zero_le _) (by omega)

theorem joint (l r : E → List E) (gl : Good l) (gr : Good r) (a : E → ℕ) :
    ∃ X : E → Prop, ∀ e, X e ↔ count X (l e) + count X (r e) < a e := by
  obtain ⟨p,hp⟩ := bounded_fixed (fun p => reply l a (reply r a p))
    (fun e => (l e).length) ((reply_anti l a).comp (reply_anti r a))
    (fun p e => reply_le _ _ _ _)
  let q := reply r a p
  let X := fun e => p e + q e < a e
  have hL (e : E) : p e = count X (l e) := by
    have src : reply l a q = p := hp
    have rule (i : E) : X i ↔ reply l a q i + q i < a i := by rw [src]
    exact (congrFun src e).symm.trans (as_count gl a q X rule e)
  have hR (e : E) : q e = count X (r e) := by
    apply as_count gr a p X _ e
    intro i
    change p i + q i < a i ↔ q i + p i < a i
    rw [Nat.add_comm]
  exact ⟨X, fun e => by rw [← hL, ← hR]⟩

theorem split_by_size (l r : E → List E) (gl : Good l) (gr : Good r)
    (a b : E → ℕ) (total : ∀ e, (l e).length + (r e).length < a e + b e) :
    ∃ X : E → Prop, ∀ e,
      (X e → count X (l e) + count X (r e) < a e) ∧
      (¬ X e → count (fun f => ¬ X f) (l e) + count (fun f => ¬ X f) (r e) < b e) := by
  obtain ⟨X, hx⟩ := joint l r gl gr a
  refine ⟨X, fun e => ⟨(hx e).mp, fun no => ?_⟩⟩
  have := mt (hx e).mpr no
  have h := total e
  have hl := complement X (l e)
  have hr := complement X (r e)
  omega

omit [Fintype E] in
theorem count_parts {X A : E → Prop} (sub : ∀ e, A e → X e) (l : List E) :
    count A l + count (fun f => X f ∧ ¬ A f) l = count X l := by
  unfold count
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases hj : A j
    · simp [hj, sub j hj] at ih ⊢
      omega
    · by_cases xj : X j <;> simp [hj, xj] at ih ⊢ <;> omega

def rank (l r : E → List E) (X : E → Prop) (e : E) : ℕ :=
  count X (l e) + count X (r e)

theorem many (l r : E → List E) (gl : Good l) (gr : Good r)
    (w : ℕ → E → ℕ) (s : Finset ℕ) (X : E → Prop)
    (bound : ∀ e, X e → rank l r X e < ∑ i ∈ s, w i e) :
    ∃ c : E → ℕ, ∀ e, X e → c e ∈ s ∧
      rank l r (fun f => X f ∧ c f = c e) e < w (c e) e := by
  induction s using Finset.induction_on generalizing X with
  | empty =>
    exact ⟨fun _ => 0, fun e he => by simpa using bound e he⟩
  | @insert i s hi ih =>
    let a : E → ℕ := fun e => if X e then w i e else 0
    obtain ⟨A,hA⟩ := joint l r gl gr a
    have sub (e : E) (he : A e) : X e := by
      by_contra hn
      have := (hA e).mp he
      simp [a, hn] at this
    let Y : E → Prop := fun e => X e ∧ ¬ A e
    have rest (e : E) (he : Y e) : rank l r Y e < ∑ j ∈ s, w j e := by
      have h := bound e he.1
      rw [sum_insert hi] at h
      have x := mt (hA e).mpr he.2
      simp only [a, he.1, ite_true] at x
      have hl := count_parts sub (l e)
      have hr := count_parts sub (r e)
      unfold rank at h ⊢
      unfold Y
      omega
    obtain ⟨d, hd⟩ := ih Y rest
    have ne (f : E) (hf : Y f) : d f ≠ i := by
      intro heq
      exact hi (heq ▸ (hd f hf).1)
    let c : E → ℕ := fun f => if A f then i else d f
    refine ⟨c, fun e he => ?_⟩
    by_cases ae : A e
    · have eq : (fun f => X f ∧ c f = c e) = A := by
        funext f
        apply propext
        constructor
        · rintro ⟨xf, ef⟩
          by_contra nf
          exact ne f ⟨xf,nf⟩ (by simpa [c, nf, ae] using ef)
        · exact fun af => ⟨sub f af, by simp [c, af, ae]⟩
      rw [eq, show c e = i by simp [c, ae]]
      exact ⟨mem_insert_self _ _, by simpa [rank, a, he] using (hA e).mp ae⟩
    · have ye : Y e := ⟨he,ae⟩
      have eq : (fun f => X f ∧ c f = c e) = (fun f => Y f ∧ d f = d e) := by
        funext f
        apply propext
        constructor
        · rintro ⟨xf, ef⟩
          have nf : ¬ A f := fun af => ne e ye (by simpa [c, af, ae] using ef.symm)
          exact ⟨⟨xf,nf⟩, by simpa [c, nf, ae] using ef⟩
        · rintro ⟨⟨xf,nf⟩,ef⟩
          exact ⟨xf, by simpa [c, nf, ae] using ef⟩
      rw [eq, show c e = d e by simp [c, ae]]
      exact ⟨mem_insert_of_mem (hd e ye).1, (hd e ye).2⟩

#print axioms many

variable {V : Type}

def Covers (g : E → Sym2 V) (l r : E → List E) : Prop :=
  ∀ e f, LECC.General.Adj g e f → f ∈ l e ∨ f ∈ r e ∨ e ∈ l f ∨ e ∈ r f

omit [Fintype E] in
theorem absent {X : E → Prop} {l : List E} {f : E} (hf : f ∈ l)
    (zero : count X l = 0) : ¬ X f := by
  intro yes
  have hm : f ∈ l.filter (fun e => decide (X e)) :=
    List.mem_filter.mpr ⟨hf, decide_eq_true yes⟩
  rw [List.length_eq_zero_iff.mp zero] at hm
  exact List.not_mem_nil hm

theorem realize (g : E → Sym2 V) (l r : E → List E) (gl : Good l) (gr : Good r)
    (cover : Covers g l r) (X : E → Prop) (L : E → Finset ℕ)
    (bound : ∀ e, X e → rank l r X e < (L e).card) :
    ∃ c : E → ℕ, (∀ e, X e → c e ∈ L e) ∧
      ∀ e f, X e → X f → LECC.General.Adj g e f → c e ≠ c f := by
  let s := univ.biUnion L
  let w : ℕ → E → ℕ := fun i e => if i ∈ L e then 1 else 0
  have old (e : E) (he : X e) : rank l r X e < ∑ i ∈ s, w i e := by
    have eq : s.filter (fun i => i ∈ L e) = L e := by
      ext i
      exact ⟨fun h => (mem_filter.mp h).2, fun h =>
        mem_filter.mpr ⟨mem_biUnion.mpr ⟨e, mem_univ e, h⟩,h⟩⟩
    unfold w
    rw [← sum_filter, eq]
    simpa using bound e he
  obtain ⟨c,hc⟩ := many l r gl gr w s X old
  have pick (e : E) (he : X e) : c e ∈ L e := by
    by_contra no
    have := (hc e he).2
    simp [w, no] at this
  have avoid (e f : E) (he : X e) (hf : X f) (atSide : f ∈ l e ∨ f ∈ r e) :
      c e ≠ c f := by
    intro eq
    have h := (hc e he).2
    simp only [rank, w, pick e he, ite_true] at h
    rcases atSide with hm | hm
    · exact absent (X := fun j => X j ∧ c j = c e) hm (by omega) ⟨hf,eq.symm⟩
    · exact absent (X := fun j => X j ∧ c j = c e) hm (by omega) ⟨hf,eq.symm⟩
  refine ⟨c, pick, fun e f he hf adj => ?_⟩
  rcases cover e f adj with h | h | h
  · exact avoid e f he hf (Or.inl h)
  · exact avoid e f he hf (Or.inr h)
  · exact (avoid f e hf he h).symm

theorem robust (g : E → Sym2 V) (l r : E → List E) (gl : Good l) (gr : Good r)
    (cover : Covers g l r) (w : ℕ → E → ℕ) (s : Finset ℕ)
    (total : ∀ e, (l e).length + (r e).length < ∑ i ∈ s, w i e) :
    ∃ h : E → ℕ, (∀ e, h e ∈ s) ∧
      ∀ L : E → Finset ℕ, (∀ e, w (h e) e ≤ (L e).card) →
      (∀ e f, LECC.General.Adj g e f → h e ≠ h f → Disjoint (L e) (L f)) →
      ∃ c : E → ℕ, LECC.General.Proper g c ∧ ∀ e, c e ∈ L e := by
  have h₀ (e : E) (_ : True) : rank l r (fun _ => True) e < ∑ i ∈ s, w i e := by
    simpa [rank, count] using total e
  obtain ⟨h,hh⟩ := many l r gl gr w s (fun _ => True) h₀
  refine ⟨h, fun e => (hh e trivial).1, fun L size sep => ?_⟩
  have each (i : ℕ) (e : E) (he : h e = i) :
      rank l r (fun f => h f = i) e < (L e).card := by
    subst i
    simpa using lt_of_lt_of_le (hh e trivial).2 (size e)
  choose d pick ok using fun i => realize g l r gl gr cover (fun f => h f = i) L (each i)
  refine ⟨fun e => d (h e) e, ?_, fun e => pick (h e) e rfl⟩
  intro e f adj
  change d (h e) e ≠ d (h f) f
  by_cases eq : h e = h f
  · rw [eq]
    exact ok (h f) e f eq rfl adj
  · exact fun same => disjoint_left.mp (sep e f adj eq) (pick (h e) e rfl)
      (same.symm ▸ pick (h f) f rfl)

#print axioms realize
#print axioms robust

#print axioms joint
#print axioms split_by_size
end
end LECC.Threshold
