import LECC_BOUNDARY_STAR

/-!
# Simultaneous extension across a cut

Parallel internal edges and parallel cut edges retain separate identities.
A side only requires different port colours when the ports share an endpoint.
The input to glue-cut is a single top coefficient of the product, computed
without using the lists subsequently assigned to the cut edges.
-/
open MvPolynomial Finset LECC.General
noncomputable section
namespace LECC.Boundary
open scoped Classical

variable {I V W E F : Type}
variable (g : E → Sym2 V) (b : I → V) (L : E → Finset ℕ)
variable (h : F → Sym2 W) (d : I → W) (M : F → Finset ℕ)

structure Side (y : I → ℕ) (f : E → ℕ) : Prop where
  proper : Proper g f
  listed : ∀ e, f e ∈ L e
  avoid : ∀ i e, b i ∈ g e → y i ≠ f e
  pair : ∀ i j, i ≠ j → b i = b j → y i ≠ y j

def sewn : (E ⊕ F) ⊕ I → Sym2 (V ⊕ W) :=
  Sum.elim (Sum.elim (fun e => (g e).map Sum.inl) (fun e => (h e).map Sum.inr))
    (fun i => s(Sum.inl (b i), Sum.inr (d i)))

theorem properSewn {y : I → ℕ} {f : E → ℕ} {u : F → ℕ}
    (a : Side g b L y f) (c : Side h d M y u) :
    Proper (sewn g b h d) (Sum.elim (Sum.elim f u) y) := by
  intro e e' adj
  obtain ⟨ne,v,hv,hv'⟩ := adj
  rcases e with ((e|e)|i) <;> rcases e' with ((e'|e')|j) <;>
    simp only [sewn,Sum.elim_inl,Sum.elim_inr,Sym2.mem_map,Sym2.mem_iff] at hv hv' ⊢
  · obtain ⟨x,hx,rfl⟩ := hv
    obtain ⟨x',hx',eq⟩ := hv'
    obtain rfl := Sum.inl.inj eq
    exact a.proper e e' ⟨fun q => ne (by rw [q]),x',hx,hx'⟩
  · obtain ⟨x,hx,rfl⟩ := hv
    obtain ⟨_,_,eq⟩ := hv'
    cases eq
  · obtain ⟨x,hx,rfl⟩ := hv
    have eq := Sum.inl.inj (hv'.resolve_right (by simp))
    exact (a.avoid j e (by rw [← eq]; exact hx)).symm
  · obtain ⟨x,hx,rfl⟩ := hv
    obtain ⟨_,_,eq⟩ := hv'
    cases eq
  · obtain ⟨x,hx,rfl⟩ := hv
    obtain ⟨x',hx',eq⟩ := hv'
    obtain rfl := Sum.inr.inj eq
    exact c.proper e e' ⟨fun q => ne (by rw [q]),x',hx,hx'⟩
  · obtain ⟨x,hx,rfl⟩ := hv
    have eq := Sum.inr.inj (hv'.resolve_left (by simp))
    exact (c.avoid j e (by rw [← eq]; exact hx)).symm
  · obtain ⟨x,hx,rfl⟩ := hv'
    have eq := Sum.inl.inj (hv.resolve_right (by simp))
    exact a.avoid i e' (by rw [← eq]; exact hx)
  · obtain ⟨x,hx,rfl⟩ := hv'
    have eq := Sum.inr.inj (hv.resolve_left (by simp))
    exact c.avoid i e' (by rw [← eq]; exact hx)
  · have hij : i ≠ j := fun q => ne (by rw [q])
    rcases hv with rfl|rfl
    · exact a.pair i j hij (Sum.inl.inj (hv'.resolve_right (by simp)))
    exact c.pair i j hij (Sum.inr.inj (hv'.resolve_left (by simp)))

def Reads (z : ℕ → ℚ) (P : Poly I) : Prop :=
  ∀ y : I → ℕ, eval (z ∘ y) P ≠ 0 → ∃ f, Side g b L y f

variable [Fintype I]
def Fits (P : Poly I) (k : ℕ) : Prop :=
  ∃ t : Exps I, P.coeff t ≠ 0 ∧ P.totalDegree = t.degree ∧ ∀ i, t i < k

theorem glueCut {z : ℕ → ℚ} (hz : Function.Injective z) {P Q : Poly I}
    (a : Reads g b L z P) (c : Reads h d M z Q)
    {k : ℕ} (fit : Fits (P * Q) k) (T : I → Finset ℕ) (sz : ∀ i, k ≤ (T i).card) :
    ∃ f, Proper (sewn g b h d) f ∧ ∀ e, f e ∈ Sum.elim (Sum.elim L M) T e := by
  let S := fun i => (T i).image z
  have count (i : I) : k ≤ (S i).card := by
    simpa only [S, Finset.card_image_of_injective _ hz] using sz i
  obtain ⟨t,nzt,deg,cap⟩ := fit
  obtain ⟨x,hx,nz⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    (P * Q) t nzt deg S (fun i => lt_of_lt_of_le (cap i) (count i))
  have old (i : I) : ∃ n ∈ T i, z n = x i := Finset.mem_image.mp (hx i)
  choose y hmem heq using old
  have eq : z ∘ y = x := funext heq
  rw [← eq,map_mul] at nz
  obtain ⟨f,hf⟩ := a y (left_ne_zero_of_mul nz)
  obtain ⟨u,hu⟩ := c y (right_ne_zero_of_mul nz)
  refine ⟨Sum.elim (Sum.elim f u) y,properSewn g b L h d M hf hu,?_⟩
  rintro ((e|e)|i)
  · exact hf.listed e
  · exact hu.listed e
  exact hmem i

variable [LinearOrder I]
def clashes : Poly I :=
  wedge ((pairs I).filter (fun p => b p.1 = b p.2))

theorem clashesEval {x : I → ℚ} (nz : eval x (clashes b) ≠ 0) {i j : I}
    (ne : i ≠ j) (eq : b i = b j) : x i ≠ x j := by
  rw [clashes,wedge,map_prod,Finset.prod_ne_zero_iff] at nz
  have ok {s t : I} (st : s < t) (beq : b s = b t) : x t ≠ x s := by
    have z := nz (s,t) (by simp [pairs,st,beq])
    simpa only [map_sub,eval_X,sub_ne_zero] using z
  rcases lt_or_gt_of_ne ne with ij|ji
  · exact (ok ij eq).symm
  exact ok ji eq.symm

variable [Fintype E] [Fintype F]
theorem readsScore (z : ℕ → ℚ) (w : (E → ℕ) → Poly I) :
    Reads g b L z (clashes b * score g b L z w) := by
  intro y nz
  rw [map_mul] at nz
  have cut := left_ne_zero_of_mul nz
  have good := right_ne_zero_of_mul nz
  rw [score,map_sum] at good
  obtain ⟨f,hf,ok⟩ := Finset.exists_ne_zero_of_sum_ne_zero good
  obtain ⟨fl,fp⟩ := Finset.mem_filter.mp hf
  refine ⟨f,fp,Fintype.mem_piFinset.mp fl,?_,?_⟩
  · rw [map_mul] at ok
    have ha := right_ne_zero_of_mul ok
    rw [avoid,map_prod,Finset.prod_ne_zero_iff] at ha
    intro i e inc eq
    have hi := ha i (mem_univ _)
    rw [map_prod,Finset.prod_ne_zero_iff] at hi
    have he := hi e (mem_filter.mpr ⟨mem_univ _,inc⟩)
    simp [eval_X,eval_C,eq] at he
  intro i j ne eq yy
  exact clashesEval b cut ne eq (congrArg z yy)

theorem glueScores {z : ℕ → ℚ} (hz : Function.Injective z)
    (w : (E → ℕ) → Poly I) (v : (F → ℕ) → Poly I) {k : ℕ}
    (fit : Fits ((clashes b * score g b L z w) * (clashes d * score h d M z v)) k)
    (T : I → Finset ℕ) (sz : ∀ i, k ≤ (T i).card) :
    ∃ f, Proper (sewn g b h d) f ∧ ∀ e, f e ∈ Sum.elim (Sum.elim L M) T e :=
  glueCut g b L h d M hz (readsScore g b L z w) (readsScore h d M z v) fit T sz

#print axioms properSewn
#print axioms glueCut
#print axioms clashesEval
#print axioms readsScore
#print axioms glueScores
end LECC.Boundary
end
