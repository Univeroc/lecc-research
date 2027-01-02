import Std

/- The bounded-witness part of (4)-(7) of LECC_ALPOGE.md.
   Bit vectors may be indexed by any type. A charge is a Boolean sign
   (false = +1, true = -1). Existence of the expanding incidence system,
   the real square-norm identity and the graph gadgets are separate proofs. -/

namespace LECC.Alpoge

abbrev Bits (A : Type) := A → Bool

def addB {A : Type} (u v : Bits A) : Bits A := fun i => xor (u i) (v i)

theorem cancel {A : Type} (u v z : Bits A) :
    addB (addB u v) (addB v z) = addB u z := by
  funext i
  simp only [addB]
  cases u i <;> cases v i <;> cases z i <;> rfl

theorem zeroOfEq {A : Type} {u v : Bits A} (h : u = v) :
    addB u v = fun _ => false := by
  subst v
  funext i
  simp only [addB]
  cases u i <;> rfl

theorem eqOfZero {A : Type} {u v : Bits A} (h : addB u v = fun _ => false) :
    u = v := by
  funext i
  have e := congrFun h i
  simp only [addB] at e
  cases hu : u i <;> cases hv : v i <;> simp_all

structure Weight (A : Type) where
  wt : Bits A → Nat
  zero : wt (fun _ => false) = 0
  sep : ∀ u, wt u = 0 → u = fun _ => false
  subadd : ∀ u v, wt (addB u v) ≤ wt u + wt v

structure System (I V : Type) (H : Nat) where
  rows : Weight I
  vars : Weight V
  bd : Bits I → Bits V
  charge : Bits I → Bool
  bdadd : ∀ u v, bd (addB u v) = addB (bd u) (bd v)
  cadd : ∀ u v, charge (addB u v) = xor (charge u) (charge v)
  expand : ∀ u, rows.wt u ≤ 4 * H → rows.wt u ≤ 2 * vars.wt (bd u)

variable {I V : Type} {H : Nat} (A : System I V H)

theorem uniqueWitness {u v : Bits I}
    (hu : A.rows.wt u ≤ 2*H) (hv : A.rows.wt v ≤ 2*H)
    (h : A.bd u = A.bd v) : u = v := by
  have hsz := A.rows.subadd u v
  have e := A.expand (addB u v) (by omega)
  rw [A.bdadd, zeroOfEq h, A.vars.zero] at e
  exact eqOfZero (A.rows.sep _ (by omega))

def Entry (x y : Bits V) (sign : Bool) :=
  ∃ u, A.rows.wt u ≤ 2*H ∧ A.bd u = addB x y ∧ A.charge u = sign

theorem signUnique {x y : Bits V} {s t : Bool}
    (f : Entry A x y s) (g : Entry A x y t) : s = t := by
  obtain ⟨u,hu,bu,cu⟩ := f
  obtain ⟨v,hv,bv,cv⟩ := g
  have h := uniqueWitness A hu hv (bu.trans bv.symm)
  exact cu.symm.trans ((congrArg A.charge h).trans cv)

theorem signedTrans {x y z : Bits V} {s t : Bool}
    (hx : 2*A.vars.wt x ≤ H) (hz : 2*A.vars.wt z ≤ H)
    (f : Entry A x y s) (g : Entry A y z t) :
    Entry A x z (xor s t) := by
  obtain ⟨u,hu,bu,cu⟩ := f
  obtain ⟨v,hv,bv,cv⟩ := g
  have eb : A.bd (addB u v) = addB x z := by rw [A.bdadd, bu, bv, cancel]
  have hsz := A.rows.subadd u v
  have e := A.expand (addB u v) (by omega)
  rw [eb] at e
  have p := A.vars.subadd x z
  exact ⟨addB u v, by omega, eb, by rw [A.cadd, cu, cv]⟩

theorem reverseEntry {x y : Bits V} {s : Bool}
    (f : Entry A x y s) : Entry A y x s := by
  have eq : addB x y = addB y x := by
    funext i
    simp only [addB]
    cases x i <;> cases y i <;> rfl
  obtain ⟨u, hu, bu, cu⟩ := f
  exact ⟨u, hu, bu.trans eq, cu⟩

theorem diag (x : Bits V) : Entry A x x false := by
  let o : Bits I := fun _ => false
  have h := A.bdadd o o
  rw [zeroOfEq (rfl : o = o), zeroOfEq (rfl : A.bd o = A.bd o)] at h
  have e := A.cadd o o
  rw [zeroOfEq (rfl : o = o)] at e
  have c : A.charge o = false := by
    change A.charge o = xor (A.charge o) (A.charge o) at e
    cases ho : A.charge o <;> simp_all
  exact ⟨o, by unfold o; rw [A.rows.zero]; omega, h.trans (zeroOfEq rfl).symm, c⟩

-- The complete sign of the matrix entry is determined by a common representative.
theorem blockSign {x y r : Bits V} {s t w : Bool}
    (hx : 2*A.vars.wt x ≤ H) (hy : 2*A.vars.wt y ≤ H)
    (f : Entry A x r s) (g : Entry A y r t) :
    Entry A x y w ↔ w = xor s t := by
  have h := signedTrans A hx hy f (reverseEntry A g)
  exact ⟨fun k => signUnique A k h, fun eq => eq.symm ▸ h⟩

-- Cleanup of the constants in (10), with strict row soundness.
theorem defectBound (m r bad holes : Nat) (gap : m < r * bad)
    (cover : bad ≤ r * holes) : m < r*r*holes := by
  have h := Nat.mul_le_mul_left r cover
  rw [← Nat.mul_assoc] at h
  exact Nat.lt_of_lt_of_le gap h

#print axioms uniqueWitness
#print axioms signedTrans
#print axioms diag
#print axioms blockSign
#print axioms defectBound
end LECC.Alpoge
