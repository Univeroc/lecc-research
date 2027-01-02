import Std

/-!
# Seven local edge variables in a diamond insertion

The ordered triples are (0,2,3), (1,4,5), (2,4,6), (3,5,6).
A signed determinant expansion defines the coefficient. Exponent targets
are integers, so lowering a zero exponent does not truncate to zero.
-/

namespace LECC.Diamond

abbrev Edge := Fin 7
abbrev Mark := Option Edge
abbrev Exponents := Edge → Int

/-- Signed expansion of a Vandermonde determinant with powers 0,1,2. -/
def vandermonde (f : Int → Int → Int → Int) : Int :=
  f 0 1 2 - f 0 2 1 + f 1 2 0 - f 1 0 2 + f 2 0 1 - f 2 1 0

/-- Extract a prescribed power at the first variable in a star. -/
def select (x : Int) (f : Int → Int → Int) : Int :=
  vandermonde fun a b c => if x = a then f b c else 0

/-- The second and third powers in the six-term expansion are forced
up to swapping them. Invalid first powers contribute nothing. -/
def short (x : Int) (f : Int → Int → Int) : Int :=
  if x = 0 then f 1 2 - f 2 1
  else if x = 1 then f 2 0 - f 0 2
  else if x = 2 then f 0 1 - f 1 0
  else 0

theorem contraction : select = short := by
  funext x f
  by_cases a : x = 0
  · subst x; simp [select,vandermonde,short]
  by_cases b : x = 1
  · subst x; simp [select,vandermonde,short]
  by_cases c : x = 2
  · subst x; simp [select,vandermonde,short]
  simp [select,vandermonde,short,a,b,c]

/-- The two outer stars supply the full local powers at edges 0 and 1.
The third star supplies the remainders at 2,4 and the fourth at 3,5.
The last two powers must add to the target at 6. -/
def four (star : Int → (Int → Int → Int) → Int) (t : Exponents) : Int :=
  star (t 0) fun a b =>
  star (t 1) fun c d =>
  star (t 2 - a) fun e r =>
    if c + e = t 4 then
      star (t 3 - b) fun f s =>
        if d + f = t 5 ∧ r + s = t 6 then 1 else 0
    else 0

def coeff (t : Exponents) : Int := four select t

theorem coeff_eq (t : Exponents) : coeff t = four short t := by
  rw [coeff,contraction]

/-- An uncontracted definition. Each of the four nested sums has six
signed terms, and the final test checks all seven powers at once. -/
def expanded (t : Exponents) : Int :=
  vandermonde fun x a b =>
  vandermonde fun y c d =>
  vandermonde fun h e r =>
  vandermonde fun i f s =>
    if t 0 = x ∧ t 1 = y ∧ t 2 = a + h ∧ t 3 = b + i ∧
        t 4 = c + e ∧ t 5 = d + f ∧ t 6 = r + s then 1 else 0

private theorem vCongr {F G : Int → Int → Int → Int}
    (hf : ∀ a b c, F a b c = G a b c) : vandermonde F = vandermonde G :=
  congrArg vandermonde (funext fun a => funext fun b => funext fun c => hf a b c)

private theorem pull (P : Prop) [Decidable P] (F : Int → Int → Int → Int) :
    (if P then vandermonde F else 0) =
    vandermonde (fun a b c => if P then F a b c else 0) := by
  by_cases h : P <;> simp [h,vandermonde]

theorem expand_coeff (t : Exponents) : coeff t = expanded t := by
  unfold coeff four select expanded
  simp only [pull]
  apply vCongr
  intro x a b
  apply vCongr
  intro y c d
  apply vCongr
  intro h e r
  apply vCongr
  intro i f s
  repeat' split
  all_goals omega

def unit (i : Mark) (k : Edge) : Int := if i = some k then 1 else 0

def target (b p q : Nat) (i j : Mark) (k : Edge) : Int :=
  (if k = 0 then (b : Int) - p else if k = 1 then 2 - (q : Int) else 2)
    - unit i k + unit j k

def K (b p q : Nat) (i j : Mark) : Int := coeff (target b p q i j) % 3

def seven (f : Edge → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

def lam (j : Edge) : Int := if j = 0 ∨ j = 1 ∨ j = 6 then 2 else 0

/-- All five tests on the same assignment and marked column. -/
def Checks (H : Mark → Mark → Int) (b p q : Nat) (j : Edge) : Prop :=
  H none none = (if p + q = b then 2 else 0) ∧
  H none (some j) = (if p + q = b + 1 then 2 else 0) ∧
  H (some j) none = (if p + q = b - 1 then 2 else 0) ∧
  seven (fun i => H (some i) (some j)) % 3 = (if p + q = b then lam j else 0) ∧
  (b = 2 → H (some 0) (some j) =
    (if p + q = 2 ∧ (j = 0 ∨ p ≠ 2) then 2 else 0))

instance (H : Mark → Mark → Int) (b p q : Nat) (j : Edge) :
    Decidable (Checks H b p q j) := by unfold Checks; infer_instance

def fast (b p q : Nat) (i j : Mark) : Int := four short (target b p q i j) % 3

theorem fast_eq (b p q : Nat) : K b p q = fast b p q := by
  funext i j
  rw [K,fast,coeff_eq]

set_option maxHeartbeats 4000000 in
private theorem finiteCheck :
    ∀ b p q : Fin 3, 1 ≤ b.val → p.val ≤ b.val →
      ∀ j : Edge, Checks (fast b.val p.val q.val) b.val p.val q.val j := by
  decide +kernel

/-- Exact coverage of b in {1,2}, p in 0..b, q in 0..2, j in 0..6. -/
theorem diamond_table (b p q : Nat) (hb : b = 1 ∨ b = 2) (hp : p ≤ b) (hq : q ≤ 2)
    (j : Edge) : Checks (K b p q) b p q j := by
  rw [fast_eq]
  exact finiteCheck ⟨b,by omega⟩ ⟨p,by omega⟩ ⟨q,by omega⟩ (by simp; omega) hp j

/-! ## Arbitrary exterior coefficients

A term records how much degree the two old stars contribute, together
with their integer coefficient after all unchanged powers have been fixed.
The list need not arise from a graph. Repeated terms are permitted.
-/

structure Term (b : Nat) where
  p : Nat
  q : Nat
  hp : p ≤ b
  hq : q ≤ 2
  weight : Int

variable {b : Nat}

def total (f : Term b → Int) : List (Term b) → Int
  | [] => 0
  | t :: ts => t.weight * f t + total f ts

private theorem mulCongr (a x y : Int) (h : x % 3 = y % 3) :
    (a * x) % 3 = (a * y) % 3 := by
  rw [Int.mul_emod, h, ← Int.mul_emod]

private theorem totalCongr (ts : List (Term b)) (f g : Term b → Int)
    (h : ∀ t, f t % 3 = g t % 3) : total f ts % 3 = total g ts % 3 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [total]
    have ht := mulCongr t.weight _ _ (h t)
    omega

private theorem totalScale (ts : List (Term b)) (c : Int) (f : Term b → Int) :
    total (fun t => c * f t) ts = c * total f ts := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    simp only [total, ih]
    rw [Int.mul_add c, ← Int.mul_assoc, Int.mul_comm t.weight c, Int.mul_assoc]

private theorem totalSeven (ts : List (Term b)) (f : Edge → Term b → Int) :
    seven (fun i => total (f i) ts) = total (fun t => seven fun i => f i t) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [seven,total,Int.mul_add] at *
    omega

/-- Old coefficient requiring exactly k powers on the replaced edge. -/
def oldCoeff (ts : List (Term b)) (k : Nat) : Int :=
  total (fun t => if t.p + t.q = k then 1 else 0) ts

/-- New coefficient after the four local stars are expanded, over ℤ. -/
def newCoeff (ts : List (Term b)) (i j : Mark) : Int :=
  total (fun t => coeff (target b t.p t.q i j)) ts

theorem newCoeff_expanded (ts : List (Term b)) (i j : Mark) :
    newCoeff ts i j = total (fun t => expanded (target b t.p t.q i j)) ts := by
  simp only [newCoeff,expand_coeff]

private theorem totalIndicator (ts : List (Term b)) (f : Term b → Int)
    (k : Nat) (c : Int) (h : ∀ t, f t % 3 = if t.p + t.q = k then c else 0) :
    total f ts % 3 = (c * oldCoeff ts k) % 3 := by
  unfold oldCoeff
  rw [← totalScale]
  apply totalCongr
  intro t
  have hf := congrArg (fun x : Int => x % 3) (h t)
  simp only [Int.emod_emod] at hf
  rw [hf]
  split <;> simp

/-- Every untouched coefficient doubles, including one computed after
filtering the exterior terms by a pinned power on a different edge. -/
theorem central_scale (hb : b = 1 ∨ b = 2) (ts : List (Term b)) :
    newCoeff ts none none % 3 = (2 * oldCoeff ts b) % 3 := by
  apply totalIndicator
  intro t
  exact (diamond_table b t.p t.q hb t.hp t.hq 0).1

theorem right_scale (hb : b = 1 ∨ b = 2) (ts : List (Term b)) (j : Edge) :
    newCoeff ts none (some j) % 3 = (2 * oldCoeff ts (b+1)) % 3 := by
  apply totalIndicator
  intro t
  exact (diamond_table b t.p t.q hb t.hp t.hq j).2.1

theorem left_scale (hb : b = 1 ∨ b = 2) (ts : List (Term b)) (i : Edge) :
    newCoeff ts (some i) none % 3 = (2 * oldCoeff ts (b-1)) % 3 := by
  apply totalIndicator
  intro t
  exact (diamond_table b t.p t.q hb t.hp t.hq i).2.2.1

private theorem sevenReduce (f : Edge → Int) :
    seven f % 3 = seven (fun i => f i % 3) % 3 := by
  simp only [seven]
  omega

theorem seven_scale (hb : b = 1 ∨ b = 2) (ts : List (Term b)) (j : Edge) :
    seven (fun i => newCoeff ts (some i) (some j)) % 3 = (lam j * oldCoeff ts b) % 3 := by
  unfold newCoeff
  rw [totalSeven]
  apply totalIndicator
  intro t
  have h := (diamond_table b t.p t.q hb t.hp t.hq j).2.2.2.1
  rw [sevenReduce]
  exact h

theorem preserve_nonzero (hb : b = 1 ∨ b = 2) (ts : List (Term b))
    (h : oldCoeff ts b % 3 ≠ 0) : newCoeff ts none none % 3 ≠ 0 := by
  rw [central_scale hb]
  omega

/-- Extraction with a pin on the first endpoint of the slot of degree two. -/
def pin (ts : List (Term 2)) (p : Nat) : Int :=
  total (fun t => if t.p + t.q = 2 ∧ t.p = p then 1 else 0) ts

theorem split_central (ts : List (Term 2)) :
    oldCoeff ts 2 = pin ts 0 + pin ts 1 + pin ts 2 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht := t.hp
    simp only [oldCoeff,pin,total] at *
    repeat' split
    all_goals simp only [Int.mul_zero,Int.mul_one] <;> omega

theorem row_zero (ts : List (Term 2)) (j : Edge) :
    newCoeff ts (some 0) (some j) % 3 =
      (2 * (if j = 0 then oldCoeff ts 2 else pin ts 0 + pin ts 1)) % 3 := by
  let a (t : Term 2) : Int := if t.p + t.q = 2 ∧ (j = 0 ∨ t.p ≠ 2) then 1 else 0
  have eq : total a ts = (if j = 0 then oldCoeff ts 2 else pin ts 0 + pin ts 1) := by
    induction ts with
    | nil => split <;> rfl
    | cons t ts ih =>
      have ht := t.hp
      by_cases hj : j = 0
      · simp only [hj,ite_true,oldCoeff,total,a,true_or,and_true] at *
      · simp only [hj,ite_false,pin,total,a,false_or] at *
        repeat' split
        all_goals simp only [Int.mul_zero,Int.mul_one] <;> omega
  rw [← eq,← totalScale]
  apply totalCongr
  intro t
  have h := (diamond_table 2 t.p t.q (Or.inr rfl) t.hp t.hq j).2.2.2.2 rfl
  change K 2 t.p t.q (some 0) (some j) = _
  rw [h]
  unfold a
  split <;> decide

/-- For a new diagonal entry the two marked shifts cancel exactly. -/
theorem new_diagonal (ts : List (Term b)) (i : Edge) :
    newCoeff ts (some i) (some i) = newCoeff ts none none := by
  have h (p q : Nat) : target b p q (some i) (some i) = target b p q none none := by
    funext k
    unfold target
    omega
  simp only [newCoeff,h]

theorem central_zero (hb : b = 1 ∨ b = 2) (ts : List (Term b))
    (hc : oldCoeff ts b % 3 = 0) : newCoeff ts none none % 3 = 0 := by
  rw [central_scale hb]
  omega

/-! ## Transport of row certificates over ℤ modulo 3 -/

variable {I : Type}

/-- The row space over ℤ/3, with vectors represented by integer lifts. -/
inductive Span (A : I → I → Int) : (I → Int) → Prop where
  | row (i : I) : Span A (A i)
  | zero : Span A (fun _ => 0)
  | add {u v} : Span A u → Span A v → Span A (fun j => u j + v j)
  | scale (c : Int) {u} : Span A u → Span A (fun j => c * u j)
  | congr {u v} : Span A u → (∀ j, u j % 3 = v j % 3) → Span A v

theorem Span.sub {A : I → I → Int} {u v} (hu : Span A u) (hv : Span A v) :
    Span A (fun j => u j - v j) := by
  apply Span.congr (hu.add (hv.scale (-1)))
  intro j
  omega

/-- The two indices record the row and column shifts on the unchanged
coordinates. The old slot f is represented by none. -/
abbrev Exterior (I : Type) (b : Nat) := Option I → Option I → List (Term b)

def old (W : Exterior I b) : Option I → Option I → Int
  | none, none => oldCoeff (W none none) b
  | some i, some j => oldCoeff (W (some i) (some j)) b
  | some i, none => oldCoeff (W (some i) none) (b + 1)
  | none, some j => oldCoeff (W none (some j)) (b - 1)

def after (W : Exterior I b) : I ⊕ Edge → I ⊕ Edge → Int
  | .inl i, .inl j => newCoeff (W (some i) (some j)) none none
  | .inl i, .inr j => newCoeff (W (some i) none) none (some j)
  | .inr i, .inl j => newCoeff (W none (some j)) (some i) none
  | .inr i, .inr j => newCoeff (W none none) (some i) (some j)

/-- Copy the coordinate of f onto all seven new coordinates. -/
def extend (v : Option I → Int) : I ⊕ Edge → Int
  | .inl i => v (some i)
  | .inr _ => v none

/-- The sum of the seven new rows. -/
def blockSum (A : I ⊕ Edge → I ⊕ Edge → Int) (j : I ⊕ Edge) : Int :=
  seven (fun i => A (.inr i) j)

theorem span_blockSum (A : I ⊕ Edge → I ⊕ Edge → Int) : Span A (blockSum A) := by
  have hr (i : Edge) : Span A (A (.inr i)) := .row _
  exact ((((((hr 0).add (hr 1)).add (hr 2)).add (hr 3)).add (hr 4)).add (hr 5)).add (hr 6)

theorem outside_blockSum (hb : b = 1 ∨ b = 2) (W : Exterior I b) (j : I) :
    blockSum (after W) (.inl j) % 3 = (2 * old W none (some j)) % 3 := by
  let ts := W none (some j)
  have h := left_scale hb ts
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  change seven (fun i => newCoeff ts (some i) none) % 3 = (2 * oldCoeff ts (b-1)) % 3
  simp only [seven]
  omega

theorem inside_blockSum (hb : b = 1 ∨ b = 2) (W : Exterior I b)
    (hc : old W none none % 3 = 0) (j : Edge) :
    blockSum (after W) (.inr j) % 3 = 0 := by
  have hs := seven_scale hb (W none none) j
  change blockSum (after W) (.inr j) % 3 = (lam j * old W none none) % 3 at hs
  rw [hs,Int.mul_emod,hc]
  simp

theorem simulate (hb : b = 1 ∨ b = 2) (W : Exterior I b)
    (hc : old W none none % 3 = 0) (i : Option I) :
    Span (after W) (extend (old W i)) := by
  cases i with
  | some i =>
    apply Span.congr (Span.scale 2 (Span.row (.inl i)))
    intro j
    cases j with
    | inl j =>
      simp only [after,extend,old]
      have h := central_scale hb (W (some i) (some j))
      omega
    | inr j =>
      simp only [after,extend,old]
      have h := right_scale hb (W (some i) none) j
      omega
  | none =>
    apply Span.congr ((span_blockSum (after W)).scale 2)
    intro j
    cases j with
    | inl j =>
      simp only [extend]
      have h := outside_blockSum hb W j
      omega
    | inr j =>
      simp only [extend]
      have h := inside_blockSum hb W hc j
      omega

/-- Simulate every old certificate, even if it uses the replaced row. -/
theorem transfer (hb : b = 1 ∨ b = 2) (W : Exterior I b)
    (hc : old W none none % 3 = 0) {v} (hv : Span (old W) v) :
    Span (after W) (extend v) := by
  induction hv with
  | row i => exact simulate hb W hc i
  | zero =>
    apply Span.congr Span.zero
    intro j
    cases j <;> rfl
  | add _ _ hu hv =>
    apply Span.congr (hu.add hv)
    intro j
    cases j <;> rfl
  | scale c _ hu =>
    apply Span.congr (hu.scale c)
    intro j
    cases j <;> rfl
  | congr _ h hu =>
    apply Span.congr hu
    intro j
    cases j with
    | inl j => exact h (some j)
    | inr _ => exact h none

/-- The difference of the first new row and the seven-row sum is
constant on the six other new coordinates and zero elsewhere. -/
def six : I ⊕ Edge → Int
  | .inl _ => 0
  | .inr j => if j = 0 then 0 else 1

theorem row_difference (W : Exterior I 2) (hc : old W none none % 3 = 0) :
    Span (after W) (fun j => pin (W none none) 2 * six j) := by
  apply Span.congr ((Span.row (.inr 0)).sub (span_blockSum (after W)))
  intro j
  cases j with
  | inl j =>
    have hs := outside_blockSum (Or.inr rfl) W j
    have hl := left_scale (Or.inr rfl) (W none (some j)) 0
    change after W (.inr 0) (.inl j) % 3 = (2 * old W none (some j)) % 3 at hl
    simp only [six,Int.mul_zero]
    omega
  | inr j =>
    have hs := inside_blockSum (Or.inr rfl) W hc j
    have hr := row_zero (W none none) j
    have hp := split_central (W none none)
    change oldCoeff (W none none) 2 % 3 = 0 at hc
    change (newCoeff (W none none) (some 0) (some j) -
      blockSum (after W) (.inr j)) % 3 = _
    by_cases hj : j = 0
    · simp only [six,hj,ite_true,Int.mul_zero] at *
      omega
    · simp only [six,hj,ite_false,Int.mul_one] at *
      omega

theorem Span.unscale {A : I → I → Int} {v : I → Int} {c : Int}
    (hc : c % 3 ≠ 0) (h : Span A (fun j => c * v j)) : Span A v := by
  have sq : (c * c) % 3 = 1 := by
    rw [Int.mul_emod]
    have hh : c % 3 = 1 ∨ c % 3 = 2 := by omega
    rcases hh with hh | hh <;> rw [hh] <;> decide
  apply Span.congr (h.scale c)
  intro j
  rw [← Int.mul_assoc, Int.mul_emod (c*c), sq, Int.one_mul, Int.emod_emod]

def basis [DecidableEq I] (i j : I) : Int := if j = i then 1 else 0

/-- The connector at position zero inherits a unit certificate. -/
theorem unit_connector [DecidableEq I] (W : Exterior I 2)
    (hc : old W none none % 3 = 0) (hg : pin (W none none) 2 % 3 ≠ 0)
    (hu : Span (old W) (basis none)) :
    Span (after W) (basis (.inr 0)) := by
  have ht := transfer (Or.inr rfl) W hc hu
  have hd := Span.unscale hg (row_difference W hc)
  apply Span.congr (ht.sub hd)
  intro j
  cases j with
  | inl _ => simp [extend,basis,six]
  | inr j =>
    by_cases h : j = 0 <;> simp [extend,basis,six,h]

/-- A unit on an untouched edge survives the next insertion. -/
theorem unit_away [DecidableEq I] (hb : b = 1 ∨ b = 2) (W : Exterior I b)
    (hc : old W none none % 3 = 0) (i : I) (hu : Span (old W) (basis (some i))) :
    Span (after W) (basis (.inl i)) := by
  apply Span.congr (transfer hb W hc hu)
  intro j
  cases j <;> simp [extend,basis]

/-- The two-unit certificates used by G16 also survive when both columns
are outside the replaced slot. No condition is imposed on the generating rows. -/
theorem pair_away [DecidableEq I] (hb : b = 1 ∨ b = 2) (W : Exterior I b)
    (hc : old W none none % 3 = 0) (i k : I)
    (hu : Span (old W) (fun j => basis (some i) j + basis (some k) j)) :
    Span (after W) (fun j => basis (.inl i) j + basis (.inl k) j) := by
  apply Span.congr (transfer hb W hc hu)
  intro j
  cases j <;> simp [extend,basis]

/-! ## Testing against the support of one colour

The list S contains exactly the columns carrying that colour, with no
repetitions. Here we use the row equations as hypotheses.
-/

def dot (S : List I) (v : I → Int) : Int := (S.map v).sum

private theorem dotAdd (S : List I) (u v : I → Int) :
    dot S (fun i => u i + v i) = dot S u + dot S v := by
  induction S with
  | nil => rfl
  | cons i S ih =>
    simp only [dot,List.map_cons,List.sum_cons] at *
    omega

private theorem dotScale (S : List I) (c : Int) (v : I → Int) :
    dot S (fun i => c * v i) = c * dot S v := by
  induction S with
  | nil => simp [dot]
  | cons i S ih =>
    simp only [dot,List.map_cons,List.sum_cons] at *
    rw [ih,Int.mul_add]

private theorem dotCongr (S : List I) {u v : I → Int}
    (h : ∀ i, u i % 3 = v i % 3) : dot S u % 3 = dot S v % 3 := by
  induction S with
  | nil => rfl
  | cons i S ih =>
    have hi := h i
    simp only [dot,List.map_cons,List.sum_cons] at *
    omega

theorem annihilate (A : I → I → Int) (S : List I) (h : ∀ i, dot S (A i) % 3 = 0)
    {v} (hv : Span A v) : dot S v % 3 = 0 := by
  induction hv with
  | row i => exact h i
  | zero =>
    have hh := dotScale S 0 (fun _ => 0)
    simp only [Int.zero_mul] at hh
    rw [hh]
    rfl
  | add _ _ hu hv => rw [dotAdd,Int.add_emod,hu,hv]; rfl
  | scale c _ hu => rw [dotScale,Int.mul_emod,hu,Int.mul_zero]; rfl
  | congr _ he hu => rw [← dotCongr S he,hu]

theorem dot_basis [DecidableEq I] (S : List I) (hn : S.Nodup) (i : I) :
    dot S (basis i) = if i ∈ S then 1 else 0 := by
  induction S with
  | nil => simp [dot]
  | cons j S ih =>
    obtain ⟨hj,hs⟩ := List.nodup_cons.mp hn
    change basis i j + dot S (basis i) = _
    rw [ih hs]
    by_cases h : j = i
    · subst j
      simp [basis,hj]
    · simp [basis,h,Ne.symm h]

theorem unit_obstruction [DecidableEq I] (A : I → I → Int) (S : List I) (hn : S.Nodup)
    (h : ∀ i, dot S (A i) % 3 = 0) (i : I) (hi : i ∈ S) :
    ¬ Span A (basis i) := by
  intro hu
  have hh := annihilate A S h hu
  rw [dot_basis S hn i,ite_eq_left hi] at hh
  omega

theorem pair_obstruction [DecidableEq I] (A : I → I → Int) (S : List I) (hn : S.Nodup)
    (h : ∀ i, dot S (A i) % 3 = 0) (i k : I) (hi : i ∈ S) :
    ¬ Span A (fun j => basis i j + basis k j) := by
  intro hu
  have hh := annihilate A S h hu
  rw [dotAdd,dot_basis S hn i,dot_basis S hn k,ite_eq_left hi] at hh
  split at hh <;> omega


#print axioms contraction
#print axioms coeff_eq
#print axioms vCongr
#print axioms pull
#print axioms expand_coeff
#print axioms fast_eq
#print axioms finiteCheck
#print axioms diamond_table
#print axioms mulCongr
#print axioms totalCongr
#print axioms totalScale
#print axioms totalSeven
#print axioms newCoeff_expanded
#print axioms totalIndicator
#print axioms central_scale
#print axioms right_scale
#print axioms left_scale
#print axioms sevenReduce
#print axioms seven_scale
#print axioms preserve_nonzero
#print axioms split_central
#print axioms row_zero
#print axioms new_diagonal
#print axioms central_zero
#print axioms Span.sub
#print axioms span_blockSum
#print axioms outside_blockSum
#print axioms inside_blockSum
#print axioms simulate
#print axioms transfer
#print axioms row_difference
#print axioms Span.unscale
#print axioms unit_connector
#print axioms unit_away
#print axioms pair_away
#print axioms dotAdd
#print axioms dotScale
#print axioms dotCongr
#print axioms annihilate
#print axioms dot_basis
#print axioms unit_obstruction
#print axioms pair_obstruction

end LECC.Diamond
