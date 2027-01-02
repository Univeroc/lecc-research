import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

/-! Local consequences of the signed interpolation formula, and a kernel
check for the six-internal-vertex witness. No unproved graph result is used
by the finite calculation. -/
namespace LECC.SWRealPorts
section
variable {K : Type} [CommRing K] [IsDomain K]

def q (A B C x y : K) := A * (x^2 + x*y + y^2) + B*(x+y) + C

theorem equal_sum_test {A B C x y u v : K} (nz : A ≠ 0)
    (s : x+y = u+v) (p : x*y ≠ u*v)
    (f : q A B C x y = 0) (g : q A B C u v = 0) : False := by
  have h : A*(x*y-u*v) = 0 := by
    calc
      _ = q A B C u v - q A B C x y +
          (A*(x+y+u+v)+B)*((x+y)-(u+v)) := by unfold q; ring
      _ = 0 := by rw [f,g,s]; ring
  exact mul_ne_zero nz (sub_ne_zero.mpr p) h

theorem shared_name {A B C a b c : K} (bc : b ≠ c)
    (ab : q A B C a b = 0) (ac : q A B C a c = 0) :
    A*(a+b+c) + B = 0 := by
  have h : (b-c) * (A*(a+b+c)+B) = 0 := by
    calc
      _ = q A B C a b - q A B C a c := by unfold q; ring
      _ = 0 := by rw [ab,ac,sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr bc)

theorem sum_constraint {A B C a b : K} (ne : a ≠ b)
    (ha : q A B C a a = 0) (hb : q A B C b b = 0) :
    3*A*(a+b) + 2*B = 0 := by
  have h : (a-b) * (3*A*(a+b) + 2*B) = 0 := by
    calc
      _ = q A B C a a - q A B C b b := by unfold q; ring
      _ = 0 := by rw [ha,hb,sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)

theorem two_loops {A B C a b : K} (ne : a ≠ b)
    (ha : q A B C a a = 0) (hb : q A B C b b = 0) (x y : K) :
    2*q A B C x y =
    A*(2*(x^2+x*y+y^2) - 3*(a+b)*(x+y) + 6*a*b) := by
  have h := sum_constraint ne ha hb
  calc
    _ = A*(2*(x^2+x*y+y^2) - 3*(a+b)*(x+y) + 6*a*b) +
        2*q A B C a a + (x+y-2*a)*(3*A*(a+b)+2*B) := by unfold q; ring
    _ = _ := by rw [ha,h]; ring

theorem crossed {A B C a b : K} (ne : a ≠ b) (nz : A ≠ 0)
    (ha : q A B C a a = 0) (hb : q A B C b b = 0) :
    q A B C a b ≠ 0 := by
  have eq : 2*q A B C a b = -A*(a-b)^2 := by
    rw [two_loops ne ha hb]; ring
  intro h
  rw [h,mul_zero] at eq
  exact mul_ne_zero (neg_ne_zero.mpr nz) (pow_ne_zero 2 (sub_ne_zero.mpr ne)) eq.symm

theorem escape {A B C a b c : K} (ne : a ≠ b) (nz : A ≠ 0)
    (ha : q A B C a a = 0) (hb : q A B C b b = 0)
    (ca : c ≠ a) (mid : 2*c ≠ 3*b-a) : q A B C a c ≠ 0 := by
  have eq : 2*q A B C a c = A*(c-a)*(2*c-(3*b-a)) := by
    rw [two_loops ne ha hb]; ring
  intro h
  rw [h,mul_zero] at eq
  exact mul_ne_zero (mul_ne_zero nz (sub_ne_zero.mpr ca)) (sub_ne_zero.mpr mid) eq.symm
end

-- Each inner pair is a labelled pair of parallel edges with the same list.
def pairs (p : List Nat) (u v : Nat) : Nat :=
  ((p.filter fun z => z != u && z != v).flatMap fun z =>
    p.filter fun w => w != u && w != v && w != z).length

def count (x y : Nat) : Nat := Id.run do
  let mut total := 0
  for a in [1,2,3] do
    for b in [1,2,3] do
      for c in [1,2,4] do
        for d in [1,2,4] do
          if a != x && b != x && a != b && c != y && d != y && c != d then
            total := total + pairs [2,3,4] a c * pairs [1,3,4] b d
  return total

set_option maxHeartbeats 2000000 in
theorem six_counts :
    [1,2,3].map (fun x => [1,2,3].map (count x)) =
      [[0,4,20],[4,0,20],[16,16,80]] := by decide +kernel

#print axioms equal_sum_test
#print axioms shared_name
#print axioms sum_constraint
#print axioms two_loops
#print axioms crossed
#print axioms escape
#print axioms six_counts
end LECC.SWRealPorts
