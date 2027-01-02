import LECC_K33_MOMENTS
/-!
# Local identities for three two-port replacements
Each pair of equal-endpoint edges is distinct. The signs are read
independently from both endpoint determinants. No coefficient table is imported.
-/
namespace LECC.SeedPoles
open LECC.K33Moments (alt pick pair pick_pair)

abbrev Star := Int → (Int → Int → Int) → Int
abbrev Exp (n : Nat) := Fin n → Int
abbrev Mark (n : Nat) := Option (Fin n)

/-- The two unshared powers x,y, then the totals a,b on the parallel edges. -/
def double (star : Star) (x y a b : Int) : Int :=
  star x fun r s =>
  star y fun t u =>
    if r + t = a ∧ s + u = b then 1 else 0

def one (star : Star) (t : Exp 4) := double star (t 0) (t 1) (t 2) (t 3)

def serial (star : Star) (t : Exp 7) :=
  let part := fun a => double star (t 0) a (t 2) (t 3) *
    double star (t 4-a) (t 1) (t 5) (t 6)
  part 0 + part 1 + part 2

def fork (star : Star) (t : Exp 10) :=
  star (t 0) fun a b =>
  star (t 1) fun c d =>
    double star (t 2-a) (t 4-c) (t 6) (t 7) *
    double star (t 3-b) (t 5-d) (t 8) (t 9)

private theorem pull (P : Prop) [Decidable P] (f : Int → Int → Int → Int) :
    (if P then alt f else 0) = alt (fun a b c => if P then f a b c else 0) := by
  by_cases h : P <;> simp [alt,h]

private theorem acongr {f g : Int → Int → Int → Int} (p : ∀ x y z, f x y z = g x y z) :
    alt f = alt g :=
  congrArg alt (funext fun x => funext fun y => funext fun z => p x y z)

theorem double_full (x y i j : Int) : double pair x y i j =
    alt (fun a b c => alt fun d e f =>
       if a = x ∧ d = y ∧ b+e = i ∧ c+f = j then 1 else 0) := by
  rw [← pick_pair]
  unfold double pick
  simp only [pull]
  apply acongr
  intro a b c
  apply acongr
  intro d e f
  repeat' split
  all_goals omega

variable {n : Nat}

def unit (i : Mark n) (k : Fin n) : Int := if i = some k then 1 else 0
def target (b p q : Nat) (i j : Mark n) (k : Fin n) : Int :=
  (if k.val = 0 then (b : Int) - p else if k.val = 1 then 2 - (q : Int) else 2)
    - unit i k + unit j k

def K (block : Star → Exp n → Int) (star : Star)
    (b p q : Nat) (i j : Mark n) : Int :=
  block star (target b p q i j) % 3

def sum4 (f : Exp 4) : Int := f 0 + f 1 + f 2 + f 3
def sum7 (f : Exp 7) : Int := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6
def sum10 (f : Exp 10) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9

def l4 (j : Fin 4) : Int := if j.val < 2 then 1 else 0
def l7 (j : Fin 7) : Int := if j.val < 2 ∨ j.val = 4 then 1 else 0
def l10 (j : Fin 10) : Int := if j.val < 2 then 1 else if j.val < 6 then 0 else 2

def Checks (H : Mark n → Mark n → Int) (sum : Exp n → Int) (lam : Fin n → Int)
    (zero : Fin n) (b p q : Nat) (j : Fin n) : Prop :=
  H none none = (if p+q = b then 1 else 0) ∧
  H none (some j) = (if p+q = b+1 then 1 else 0) ∧
  H (some j) none = (if p+q+1 = b then 1 else 0) ∧
  sum (fun i => H (some i) (some j)) % 3 = (if p+q = b then lam j else 0) ∧
  H (some zero) (some j) = (if p+q = b ∧ (j = zero ∨ p < b) then 1 else 0)

instance (H : Mark n → Mark n → Int) (S : Exp n → Int) (l : Fin n → Int) (z : Fin n)
    (b p q : Nat) (j : Fin n) : Decidable (Checks H S l z b p q j) := by
  unfold Checks
  infer_instance

def Law (block : Star → Exp n → Int) (S : Exp n → Int) (l : Fin n → Int) (z : Fin n)
    (s : Star) : Prop :=
  ∀ b p q : Nat, (b=1 ∨ b=2) → p ≤ b → q ≤ 2 →
    ∀ j, Checks (K block s b p q) S l z b p q j

private theorem byCheck (block : Star → Exp n → Int) (S : Exp n → Int)
    (l : Fin n → Int) (z : Fin n)
    (fast : ∀ b p q : Fin 3, 1 ≤ b.val → p.val ≤ b.val → ∀ j,
       Checks (K block pair b.val p.val q.val) S l z b.val p.val q.val j) :
    Law block S l z pick := by
  rw [pick_pair]
  intro b p q hb hp hq j
  exact fast ⟨b,by omega⟩ ⟨p,by omega⟩ ⟨q,by omega⟩ (by simp; omega) hp j

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem law_one : Law one sum4 l4 0 pick := by
  apply byCheck
  decide +kernel

theorem law_serial : Law serial sum7 l7 0 pick := by
  apply byCheck
  decide +kernel

theorem law_fork : Law fork sum10 l10 0 pick := by
  apply byCheck
  decide +kernel
#print axioms double_full
#print axioms law_one
#print axioms law_serial
#print axioms law_fork
end LECC.SeedPoles
