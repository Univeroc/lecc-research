import LECC_SIGNED_STARS

/-!
# Selecting exponent terms at a cubic vertex with a private colour

The exponent 2 is retained on the selected arm exactly when it is the
outgoing arm of the reference orientation. All lower-degree corrections
are computed from the actual lists. A private colour need not be private
at the opposite end of the same edge.
-/

open LECC.General LECC.Signed LECC.SignedStars Finset MvPolynomial
open scoped Classical
namespace LECC.PrivateRows
noncomputable section
variable {V E : Type}

inductive Slot where
  | O | M | I
deriving DecidableEq

structure Cell (E : Type) where
  o : E
  m : E
  i : E

def Cell.get (s : Cell E) (p : Slot) : E :=
  match p with
  | .O => s.o
  | .M => s.m
  | .I => s.i

def Cell.rotate (s : Cell E) (p : Slot) : Cell E :=
  match p with
  | .O => s
  | .M => ⟨s.m,s.i,s.o⟩
  | .I => ⟨s.i,s.o,s.m⟩

def Cell.full (s : Cell E) : LECC.SignedStars.Star E := .full s.o s.m s.i

def Cell.good (s : Cell E) (f : E → ℕ) : Prop :=
  f s.o ≠ f s.m ∧ f s.m ≠ f s.i ∧ f s.o ≠ f s.i

def Special (L : E → Finset ℕ) (t : Cell E) : Prop :=
  ∃ c ∈ L t.o, c ∉ L t.m ∧ c ∉ L t.i

def Keep (p : Slot) (j : Fin 6) : Prop :=
  match p with
  | .O => j = 0 ∨ j = 3
  | .M => j ≠ 1 ∧ j ≠ 4
  | .I => j ≠ 2 ∧ j ≠ 5

instance decKeep (p : Slot) (j : Fin 6) : Decidable (Keep p j) := by
  cases p <;> unfold Keep <;> infer_instance

def weight (p : Slot) (j : Fin 6) : ℤ :=
  if Keep p j then six 1 1 1 (-1) (-1) (-1) j else 0

def high (t : Cell E) : MvPolynomial E ℤ :=
  (X t.m - X t.i) * X t.o ^ 2

def force (t : Cell E) (a b : ℕ) : MvPolynomial E ℤ :=
  (X t.m - X t.i) * (X t.o - C (a : ℤ)) * (X t.o - C (b : ℤ))

def masked (s : Cell E) (p : Slot) (a b : ℕ) : MvPolynomial E ℤ :=
  if p = .O then force (s.rotate p) a b else s.full.poly - force (s.rotate p) a b

private theorem leading (s : Cell E) (p : Slot) :
    part s.full.exp (weight p) =
      if p = .O then high (s.rotate p) else s.full.poly - high (s.rotate p) := by
  have mon (i j : E) (x : ℤ) : monomial (D i j) x = C x * X i ^ 2 * X j := by
    rw [X_pow_eq_monomial]
    change _ = C x * monomial (Finsupp.single i 2) 1 * monomial (Finsupp.single j 1) 1
    rw [C_mul_monomial,monomial_mul_monomial,mul_one,mul_one]
    rfl
  cases p <;> unfold part <;> rw [Fin.sum_univ_six] <;>
    simp [Cell.full,Star.exp,Star.poly,weight,Keep,six,mon,high,Cell.rotate] <;> ring

private theorem forceLow (t : Cell E) (a b : ℕ) :
    (force t a b - high t).totalDegree < 3 := by
  rw [show force t a b - high t =
    (X t.m - X t.i) * (C ((a : ℤ) * b) - C ((a : ℤ) + b) * X t.o) by
      simp only [force,high,map_mul,map_add]; ring]
  apply lt_of_le_of_lt (totalDegree_mul _ _)
  have h1 : (X t.m - X t.i : MvPolynomial E ℤ).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  have h2 : (C ((a : ℤ) * b) - C ((a : ℤ) + b) * X t.o).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_C]; decide
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])
  exact Nat.lt_succ_of_le (Nat.add_le_add h1 h2)

theorem low (s : Cell E) (p : Slot) (a b : ℕ) :
    (masked s p a b - part s.full.exp (weight p)).totalDegree < 3 := by
  rw [leading]
  unfold masked
  split
  · exact forceLow _ _ _
  rw [show s.full.poly - force (s.rotate p) a b - (s.full.poly - high (s.rotate p))
      = -(force (s.rotate p) a b - high (s.rotate p)) by ring, totalDegree_neg]
  exact forceLow _ _ _

def Except (L : E → Finset ℕ) (t : Cell E) (a b : ℕ) : Prop :=
  ∀ x ∈ L t.o, x ≠ a → x ≠ b → x ∉ L t.m ∧ x ∉ L t.i

theorem exceptions {L : E → Finset ℕ} {t : Cell E} (sz : (L t.o).card = 3)
    (sp : Special L t) : ∃ a b, Except L t a b := by
  obtain ⟨c,hc,hm,hi⟩ := sp
  have size : ((L t.o).erase c).card = 2 := by simp [card_erase_of_mem hc,sz]
  obtain ⟨a,b,_,hab⟩ := card_eq_two.mp size
  refine ⟨a,b,fun x hx xa xb => ?_⟩
  by_cases h : x = c
  · exact h.symm ▸ (show c ∉ L t.m ∧ c ∉ L t.i from ⟨hm,hi⟩)
  have bad := mem_erase.mpr ⟨h,hx⟩
  rw [hab,mem_insert,mem_singleton] at bad
  exact (bad.elim xa xb).elim

private theorem forceSafe {L : E → Finset ℕ} {f : E → ℕ} (hf : ∀ e, f e ∈ L e)
    (t : Cell E) (a b : ℕ) (safe : Except L t a b)
    (non : eval (fun e => (f e : ℤ)) (force t a b) ≠ 0) : t.good f := by
  have ha : f t.o ≠ a := by
    intro h
    exact non (by simp [force,h])
  have hb : f t.o ≠ b := by
    intro h
    exact non (by simp [force,h])
  have hh := safe _ (hf t.o) ha hb
  exact ⟨fun h => hh.1 (h.symm ▸ hf t.m),fun h => non (by simp [force,h]),
    fun h => hh.2 (h.symm ▸ hf t.i)⟩

private theorem fullSafe {f : E → ℕ} {s : Cell E}
    (non : eval (fun e => (f e : ℤ)) s.full.poly ≠ 0) : s.good f := by
  refine ⟨?_,?_,?_⟩ <;> intro h <;> exact non (by simp [Cell.full,Star.poly,h])

theorem safeEval {L : E → Finset ℕ} {f : E → ℕ} (hf : ∀ e, f e ∈ L e)
    (s : Cell E) (p : Slot) (a b : ℕ) (safe : Except L (s.rotate p) a b)
    (non : eval (fun e => (f e : ℤ)) (masked s p a b) ≠ 0) : s.good f := by
  by_cases h : eval (fun e => (f e : ℤ)) s.full.poly = 0
  · have ok : eval (fun e => (f e : ℤ)) (force (s.rotate p) a b) ≠ 0 := by
      intro hz
      apply non
      unfold masked
      split
      · exact hz
      rw [map_sub,h,hz,sub_zero]
    have g := forceSafe hf _ a b safe ok
    cases p
    · exact g
    · exact ⟨g.2.2.symm,g.1,g.2.1.symm⟩
    · exact ⟨g.2.1,g.2.2.symm,g.1.symm⟩
  exact fullSafe h

def scoreOf [Fintype V] [Finite E] (s : V → Cell E) (p : V → Slot) : ℤ :=
  score (fun v => (s v).full.exp) (fun v => weight (p v)) target

theorem colourCells [Fintype V] [Fintype E] (s : V → Cell E) (p : V → Slot)
    (L : E → Finset ℕ) (sz : ∀ e, (L e).card = 3)
    (fresh : ∀ v, Special L ((s v).rotate (p v)))
    (count : Fintype.card V * 3 = Fintype.card E * 2)
    (nz : scoreOf s p ≠ 0) :
    ∃ f, (∀ e, f e ∈ L e) ∧ ∀ v, (s v).good f := by
  choose a b hab using fun v => exceptions (sz _) (fresh v)
  let A (e : E) := (L e).image (fun x : ℕ => (x : ℤ))
  have big (e : E) : (target : E →₀ ℕ) e < (A e).card := by
    change 2 < ((L e).image (fun x : ℕ => (x : ℤ))).card
    rw [card_image_of_injective _ Nat.cast_injective,sz]
    decide
  have tot : (∑ _v : V, 3) = (target : E →₀ ℕ).degree := by
    rw [Finsupp.degree_eq_sum]
    change (∑ _v : V, 3) = ∑ _e : E, 2
    simpa using count
  obtain ⟨x,hx,hv⟩ := nonzeroProduct (fun v => (s v).full.exp) (fun v => weight (p v))
    target (fun _ => 3) (fun v => masked (s v) (p v) (a v) (b v)) tot
    (fun v j => localDeg (s v).full j) (fun v => low _ _ _ _) nz A big
  have hn (e : E) : ∃ z ∈ L e, (z : ℤ) = x e := mem_image.mp (hx e)
  choose f hf heq using hn
  have he : (fun e => (f e : ℤ)) = x := funext heq
  refine ⟨f,hf,fun v => safeEval hf (s v) (p v) (a v) (b v) (hab v) ?_⟩
  rw [he]
  exact hv v

#print axioms colourCells

end
end LECC.PrivateRows
