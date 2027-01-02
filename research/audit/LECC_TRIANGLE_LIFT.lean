import LECC_TRIANGLE
import LECC_PIN_PORT

/-!
# Strict descent across a triangle, including the exterior graph

The two edge lists incident to the first port are A and B. If any two
edge lists agree, choose the first port at their common vertex.
-/

open LECC.General LECC.Ports Finset
open scoped Classical
namespace LECC.Triangle
noncomputable section

abbrev Pt := Option Bool
def shape : Fin 3 → Sym2 Pt :=
  triple s(none,some false) s(none,some true) s(some false,some true)

variable {A B C : Finset ℕ} {P : Pt → Finset ℕ}

theorem back {t : Pt → ℕ}
    (fill : Fill A B C (t none) (t (some false)) (t (some true))) :
    ∃ y, Fits shape id t y ∧ ∀ d, y d ∈ triple A B C d := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := fill
  obtain ⟨aa,a0,a1⟩ := restMem.mp ha
  obtain ⟨bb,b0,b2⟩ := restMem.mp hb
  obtain ⟨cc,c1,c2⟩ := restMem.mp hc
  refine ⟨triple a b c,⟨?_,fun _ _ ne eq => (ne eq).elim,?_⟩,?_⟩
  · rintro i j ⟨ne,_⟩
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | exact ab
      | exact ac
      | exact bc
      | exact ab.symm
      | exact ac.symm
      | exact bc.symm
  · rintro (_|(_|_)) d h <;> fin_cases d <;>
      simp [shape,triple,Sym2.mem_iff] at h ⊢
    all_goals first | exact a0.symm | exact a1.symm | exact b0.symm | exact b2.symm | exact c1.symm | exact c2.symm
  intro d
  fin_cases d
  · exact aa
  · exact bb
  exact cc

theorem homogeneous (aa : A.card = 3) (P : Pt → Finset ℕ) :
    Lifts shape id P (triple A A A) P := by
  rintro x _ ⟨t,inj,mem⟩
  have eq (i) : t i = x i := (mem i).2 (mem i).1
  have xi : Function.Injective x := (funext eq : t = x) ▸ inj
  exact back (allSame aa (xi.ne (by decide)) (xi.ne (by decide)) (xi.ne (by decide)))

def replacePort (P : Pt → Finset ℕ) (C : Finset ℕ) : Pt → Finset ℕ
  | none => C
  | some i => P (some i)

theorem equalPair (aa : A.card = 3) (sub : A ∩ C ⊆ P none) :
    Lifts shape id P (triple A A C) (replacePort P C) := by
  rintro x _ ⟨t,inj,mem⟩
  have eq (i) : t (some i) = x (some i) := (mem (some i)).2 (mem (some i)).1
  have first : t none ∈ C := (mem none).1
  have restC : t none ∈ rest C (x (some false)) (x (some true)) := by
    rw [← eq,← eq]
    exact restMem.mpr ⟨first,inj.ne (by decide),inj.ne (by decide)⟩
  have yz : x (some false) ≠ x (some true) := by
    rw [← eq,← eq]
    exact inj.ne (by decide)
  apply back
  apply useDistinct aa restC yz
  by_cases inside : t none ∈ A
  · exact .inr (.inr ((mem none).2 (sub (mem_inter.mpr ⟨inside,first⟩))))
  exact .inr (.inl inside)

variable {V E : Type} {g : E → Sym2 V} {o : Pt → V} {L : E → Finset ℕ}

abbrev Graph (g : E → Sym2 V) (o : Pt → V) := join g o shape id
abbrev edge (i : Fin 3) : (E ⊕ Pt) ⊕ Fin 3 := Sum.inr i
abbrev arm (i : Pt) : (E ⊕ Pt) ⊕ Fin 3 := Sum.inl (Sum.inr i)

theorem armsDistinct {s : (E ⊕ Pt) ⊕ Fin 3 → ℕ} (hr : Proper (Graph g o) s)
    (bd : ∀ e, s e < 3) : Function.Injective fun i => s (arm i) := by
  have ab := hr (edge 0) (edge 1) ⟨by simp only [edge,ne_eq,Sum.inr.injEq]; decide,.inr none,by simp [Graph,join,shape,triple],
    by simp [Graph,join,shape,triple]⟩
  have ac := hr (edge 0) (edge 2) ⟨by simp only [edge,ne_eq,Sum.inr.injEq]; decide,.inr (some false),
    by simp [Graph,join,shape,triple],by simp [Graph,join,shape,triple]⟩
  have bc := hr (edge 1) (edge 2) ⟨by simp only [edge,ne_eq,Sum.inr.injEq]; decide,.inr (some true),
    by simp [Graph,join,shape,triple],by simp [Graph,join,shape,triple]⟩
  have see (i : Pt) (j : Fin 3) (m : i ∈ shape j) : s (arm i) ≠ s (edge j) :=
    hr _ _ ⟨by simp [arm,edge],.inr i,by simp [Graph,join],
      Sym2.mem_map.mpr ⟨i,m,rfl⟩⟩
  have a0 := see none 0 (by simp [shape,triple])
  have b0 := see none 1 (by simp [shape,triple])
  have a1 := see (some false) 0 (by simp [shape,triple])
  have c1 := see (some false) 2 (by simp [shape,triple])
  have b2 := see (some true) 1 (by simp [shape,triple])
  have c2 := see (some true) 2 (by simp [shape,triple])
  have := bd (edge 0)
  have := bd (edge 1)
  have := bd (edge 2)
  have := bd (arm none)
  have := bd (arm (some false))
  have := bd (arm (some true))
  rintro (_|(_|_)) (_|(_|_)) eq <;> first | rfl | (dsimp only at eq; exfalso; omega)

#print axioms back
#print axioms homogeneous
#print axioms equalPair
#print axioms armsDistinct

abbrev Order (E : Type) [Fintype E] := Fintype.card ((E ⊕ Pt) ⊕ Fin 3)
def Solved (g : E → Sym2 V) (o : Pt → V) (L : E → Finset ℕ) (P : Pt → Finset ℕ)
    (A B C : Finset ℕ) :=
  ∃ c, Proper (Graph g o) c ∧ ∀ e, c e ∈ Sum.elim (Sum.elim L P) (triple A B C) e

variable [Fintype E] {s : (E ⊕ Pt) ⊕ Fin 3 → ℕ}

theorem byPin (sm : Shorter 3 (Order E)) (nl : ∀ e, ¬(g e).IsDiag)
    (hr : Proper (Graph g o) s) (bd : ∀ e, s e < 3)
    (large : ∀ e, 3 ≤ (L e).card) (ports : ∀ i, 3 ≤ (P i).card)
    {x : ℕ} (pick : x ∈ P none)
    (e f : ℕ) (few : ∀ y z, ¬ Fill A B C x y z → y = e ∧ z = f) :
    Solved g o L P A B C := by
  let box : Bool → Finset ℕ := fun i => if i then {f} else {e}
  have small (i) : (box i).card < Fintype.card Bool := by cases i <;> simp [box]
  apply strictBox sm nl hr bd (armsDistinct hr bd) large ports pick (by decide) box small
  intro b _ bh ex
  apply back
  rw [bh]
  by_contra fail
  obtain ⟨hy,hz⟩ := few _ _ fail
  obtain ⟨i,hi⟩ := ex
  cases i
  · exact hi (mem_singleton.mpr hy)
  exact hi (mem_singleton.mpr hz)

/-- The first port is the common vertex when two of the inner lists agree. -/
theorem canonical (small : Smaller 3 (Order E)) (short : Shorter 3 (Order E))
    (nl : ∀ e, ¬(g e).IsDiag) (hr : Proper (Graph g o) s) (bd : ∀ e, s e < 3)
    (large : ∀ e, 3 ≤ (L e).card) (ports : ∀ i, 3 ≤ (P i).card)
    (aa : A.card = 3) (bb : B.card = 3) (cc : C.card = 3)
    (order : A ≠ B → A ≠ C ∧ B ≠ C) :
    Solved g o L P A B C := by
  have inj := armsDistinct hr bd
  by_cases ab : A = B
  · subst B
    by_cases ac : A = C
    · subst C
      exact strictVary small nl hr bd inj large ports (homogeneous aa P) ports
    by_cases sub : A ∩ C ⊆ P none
    · have sz (i) : 3 ≤ (replacePort P C i).card := by
        cases i with
        | none => exact cc.ge
        | some i => exact ports (some i)
      exact strictVary small nl hr bd inj large ports (equalPair aa sub) sz
    have np : ¬ P none ⊆ A := by
      intro incl
      have eq := eq_of_subset_of_card_le incl (aa.trans_le (ports none))
      exact sub (eq.symm ▸ inter_subset_left)
    obtain ⟨x,hx,nx⟩ := not_subset.mp np
    exact byPin short nl hr bd large ports hx 0 0
      (fun y z no => (no (offList aa cc ac nx y z)).elim)
  obtain ⟨ac,bc⟩ := order ab
  obtain ⟨x,hx,e,f,few⟩ := rare aa bb cc ab ac bc (ports none)
  exact byPin short nl hr bd large ports hx e f few

#print axioms byPin
#print axioms canonical
