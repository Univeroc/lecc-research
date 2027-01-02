import LECC_HOLE_JOINROW

/-! # The nine-edge replacement and its ordinary colouring -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

open LECC.General
variable {V E U W D I : Type} {l : E → U} {r : E → V} {g : D → Sym2 W} {o : I → W}
  {c s : E → ℕ} {x y : I → ℕ} {w : I → U} {P : U → Finset ℕ} {u : U}
  {a p q : ℕ} {G : Finset E}


namespace Tree

abbrev Edge (I : Type) := I × Fin 3

def left (e : Edge I) : Option I := if e.2 = 0 then none else some e.1

def right (e : Edge I) := e.1

def net (I : Type) := bip (left (I := I)) right

def spoke (I : Type) : I → Option I ⊕ I := boundary some

def list (L : I → Finset ℕ) (Q : Finset ℕ) (e : Edge I) := if e.2 = 0 then Q else L e.1

def ordinal (x : I → ℕ) (e : Edge I) := (x e.1 + e.2.val) % 3

theorem same (i : I) {k h : Fin 3} (eq : ordinal x (i,k) = ordinal x (i,h)) : k = h := by
  have c : (x i + k.val) % 3 = (x i + h.val) % 3 := eq
  apply Fin.ext
  omega

theorem atZero (i : I) (bd : x i < 3) : ordinal x (i,0) = x i :=
  Nat.mod_eq_of_lt bd

theorem ordinary [Fintype I] (inj : Function.Injective x) (bd : ∀ i, x i < 3) :
    LECC.Ports.Fits (net I) (spoke I) x (ordinal x) := by
  apply fit (w := some) (Option.some_injective _)
  · rintro ⟨i,k⟩ ⟨j,h⟩ _ _ eq cc
    change (if k = 0 then none else some i) = (if h = 0 then none else some j) at eq
    split at eq <;> split at eq
    · rename_i ki hj
      subst k h
      rw [atZero _ (bd i),atZero _ (bd j)] at cc
      rw [inj cc]
    · contradiction
    · contradiction
    have ij := Option.some.inj eq
    subst j
    rw [same _ cc]
  · rintro ⟨i,k⟩ ⟨j,h⟩ _ _ eq cc
    change i = j at eq
    subst j
    rw [same _ cc]
  rintro i ⟨j,k⟩ eq cc
  change (if k = 0 then none else some j) = some i at eq
  split at eq
  · contradiction
  rename_i ne
  have ji := Option.some.inj eq
  subst j
  exact ne (same i (cc.symm.trans (atZero i (bd i)).symm))

theorem bound (x : I → ℕ) (e : Edge I) : ordinal x e < 3 := Nat.mod_lt _ (by decide)

theorem size [Fintype I] (n : Fintype.card I = 3) : Fintype.card (Edge I) = 9 := by
  rw [Fintype.card_prod,n,Fintype.card_fin]

end Tree

#print axioms Tree.ordinary

end
end LECC.Splice

