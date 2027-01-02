import Std
/-!
# Vandermonde coefficient table for the six vertices of K₃,₃ minus one edge

The two open coordinates are 8,9. The other eight target exponents are
two plus the number of times that coordinate occurs among two marks.
Entries not in the two displayed lists are zero.
-/
namespace LECC.K33Moments
abbrev I := Fin 10
abbrev Exp := I → Int

def alt (f : Int → Int → Int → Int) : Int :=
  f 0 1 2 - f 0 2 1 + f 1 2 0 - f 1 0 2 + f 2 0 1 - f 2 1 0

def pick (x : Int) (g : Int → Int → Int) : Int :=
  alt fun a b c => if x = a then g b c else 0

def pair (x : Int) (g : Int → Int → Int) : Int :=
  if x = 0 then g 1 2 - g 2 1
  else if x = 1 then g 2 0 - g 0 2
  else if x = 2 then g 0 1 - g 1 0
  else 0

theorem pick_pair : pick = pair := by
  funext x g
  by_cases a : x = 0
  · subst x; simp [pick,pair,alt]
  by_cases b : x = 1
  · subst x; simp [pick,pair,alt]
  by_cases c : x = 2
  · subst x; simp [pick,pair,alt]
  simp [pick,pair,alt,a,b,c]

/-- Targets at a last vertex are forced. -/
def epsilon (x y z : Int) : Int :=
  pick x fun b c => if y = b ∧ z = c then 1 else 0

def six (star : Int → (Int → Int → Int) → Int) (t : Exp) : Int :=
  star (t 8) fun a b =>
  star (t 9) fun c d =>
  star (t 0-a) fun e f =>
  star (t 1-b) fun g h =>
    epsilon (t 2-c) (t 4-e) (t 6-g) * epsilon (t 3-d) (t 5-f) (t 7-h)

/-- At the last two vertices the monomial targets separate.
The other four sums test the port and arm exponents. -/
def expand (t : Exp) : Int :=
  alt fun x a b =>
  alt fun y c d =>
  alt fun u e f =>
  alt fun v g h =>
    if t 8 = x ∧ t 9 = y ∧ t 0 = a+u ∧ t 1 = b+v then
      (alt fun w p q => if t 2 = c+w ∧ t 4 = e+p ∧ t 6 = g+q then 1 else 0) *
      (alt fun z r s => if t 3 = d+z ∧ t 5 = f+r ∧ t 7 = h+s then 1 else 0)
    else 0

private theorem pull (P : Prop) [Decidable P] (F : Int → Int → Int → Int) :
    (if P then alt F else 0) =
      alt (fun a b c => if P then F a b c else 0) := by
  by_cases h : P <;> simp [h,alt]

private theorem congrAlt {f g : Int → Int → Int → Int} (h : ∀ a b c, f a b c = g a b c) :
    alt f = alt g := congrArg alt (funext fun a => funext fun b => funext fun c => h a b c)

theorem eps_expansion (x y z a b c : Int) :
    epsilon (x-a) (y-b) (z-c) =
    alt (fun i j k => if x = a+i ∧ y = b+j ∧ z = c+k then 1 else 0) := by
  unfold epsilon pick
  apply congrAlt
  intro i j k
  dsimp only
  repeat' split
  all_goals omega

theorem exact_six (t : Exp) : expand t = six pair t := by
  rw [← pick_pair]
  unfold six expand
  simp only [eps_expansion]
  unfold pick
  simp only [pull]
  apply congrAlt
  intro x a b
  apply congrAlt
  intro y c d
  apply congrAlt
  intro u e f
  apply congrAlt
  intro v g h
  split
  · next ht =>
      obtain ⟨h8,h9,h0,h1⟩ := ht
      rw [ite_eq_left h8,ite_eq_left h9,ite_eq_left (show t 0 - a = u by omega),
        ite_eq_left (show t 1 - b = v by omega)]
  next ht =>
    repeat' split
    all_goals first | rfl | omega

def target (i j : I) : Exp := fun k =>
  (if k.val < 8 then 2 else 0) + (if k = i then 1 else 0) + (if k = j then 1 else 0)

def table (i j : I) : Int :=
  let n := 10*i.val + j.val
  if [2,5,13,16,26,35,44,48,49,77,78,79].contains n then 3
  else if [3,4,12,17,24,37,55,58,59,66,68,69].contains n then -3
  else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
theorem reduced_table : ∀ i j : I, i ≤ j → six pair (target i j) = table i j := by
  decide +kernel

theorem full_table (i j : I) (le : i ≤ j) : expand (target i j) = table i j :=
  (exact_six _).trans (reduced_table i j le)

#print axioms pick_pair
#print axioms eps_expansion
#print axioms exact_six
#print axioms reduced_table
#print axioms full_table
end LECC.K33Moments
