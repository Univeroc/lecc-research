import LECC_BOUNDARY_DELTA
import GeneralListEdgeColoringSpec

/-!
# From a nonzero boundary polynomial to one actual extension

An interior with edges E has ports I ending at vertices b i. Their other
ends meet a new root. A polynomial weight may include factors between
ports sharing an interior vertex. The only algebraic hypotheses are a
coefficient identity (LowerSpan) for the given interior data and nonzero
value as a polynomial. Neither hypothesis mentions any list at the root.
-/
open MvPolynomial Finset LECC.General
noncomputable section
namespace LECC.Boundary
open scoped Classical
variable {I V E : Type} (g : E → Sym2 V) (b : I → V)

/-- A full star attached to the old vertices, retaining parallel edge identities. -/
def rooted : E ⊕ I → Sym2 (Option V) :=
  Sum.elim (fun e => (g e).map some) (fun i => s(none, some (b i)))

theorem joinProper {f : E → ℕ} {y : I → ℕ} (hf : Proper g f) (hy : Function.Injective y)
    (safe : ∀ i e, b i ∈ g e → y i ≠ f e) :
    Proper (rooted g b) (Sum.elim f y) := by
  intro a a' h
  obtain ⟨ne,v,hv,hv'⟩ := h
  rcases a with (e|i) <;> rcases a' with (e'|j)
  · simp only [rooted,Sum.elim_inl,Sym2.mem_map] at hv hv'
    obtain ⟨u,hu,rfl⟩ := hv
    obtain ⟨u',hu',eq⟩ := hv'
    obtain rfl := Option.some.inj eq
    exact hf e e' ⟨fun eq => ne (congrArg Sum.inl eq),u',hu,hu'⟩
  · simp only [rooted,Sum.elim_inl,Sym2.mem_map] at hv
    simp only [rooted,Sum.elim_inr,Sym2.mem_iff] at hv'
    obtain ⟨u,hu,rfl⟩ := hv
    have eq := Option.some.inj (hv'.resolve_left (by simp))
    exact (safe j e (by rw [← eq]; exact hu)).symm
  · simp only [rooted,Sum.elim_inr,Sym2.mem_iff] at hv
    simp only [rooted,Sum.elim_inl,Sym2.mem_map] at hv'
    obtain ⟨u,hu,rfl⟩ := hv'
    have eq := Option.some.inj (hv.resolve_left (by simp))
    exact safe i e' (by rw [← eq]; exact hu)
  · exact fun eq => ne (congrArg Sum.inr (hy eq))

variable [Fintype E] [Fintype I] (L : E → Finset ℕ)

def live (g : E → Sym2 V) (L : E → Finset ℕ) : Finset (E → ℕ) :=
  (Fintype.piFinset L).filter (Proper g)

/-- All port-to-old-edge inequalities for a fixed interior assignment. -/
def avoid (z : ℕ → ℚ) (f : E → ℕ) : Poly I :=
  ∏ i : I, ∏ e ∈ univ.filter (fun e => b i ∈ g e), (X i - C (z (f e)))

def score (z : ℕ → ℚ) (w : (E → ℕ) → Poly I) : Poly I :=
  ∑ f ∈ live g L, w f * avoid g b z f

theorem decode {z : ℕ → ℚ} {w : (E → ℕ) → Poly I} {y : I → ℕ}
    (hy : Function.Injective y) (nz : eval (z ∘ y) (score g b L z w) ≠ 0) :
    ∃ f, Proper (rooted g b) (Sum.elim f y) ∧ ∀ e, f e ∈ L e := by
  rw [score,map_sum] at nz
  obtain ⟨f,hf,ok⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨fl,fp⟩ := Finset.mem_filter.mp hf
  rw [map_mul] at ok
  have ha := right_ne_zero_of_mul ok
  rw [avoid,map_prod,Finset.prod_ne_zero_iff] at ha
  refine ⟨f,joinProper g b fp hy ?_,Fintype.mem_piFinset.mp fl⟩
  intro i e inc eq
  have hi := ha i (mem_univ _)
  rw [map_prod,Finset.prod_ne_zero_iff] at hi
  have he := hi e (mem_filter.mpr ⟨mem_univ _,inc⟩)
  simp [eval_X,eval_C,eq] at he

variable [LinearOrder I]

/-- The same certified interior works for every family of root lists. -/
theorem attachStar {z : ℕ → ℚ} (hz : Function.Injective z) {w : (E → ℕ) → Poly I}
    (sp : LowerSpan (delta I) (score g b L z w)) (nz : score g b L z w ≠ 0)
    (T : I → Finset ℕ) (sz : ∀ i, Fintype.card I ≤ (T i).card) :
    ∃ f, Proper (rooted g b) f ∧ ∀ e, f e ∈ Sum.elim L T e := by
  let S := fun i => (T i).image z
  have count (i : I) : Fintype.card I ≤ (S i).card := by
    simpa only [S,Finset.card_image_of_injective _ hz] using sz i
  obtain ⟨x,hx,inj,ok⟩ := distinctGrid sp nz S count
  have old (i : I) : ∃ n ∈ T i, z n = x i := Finset.mem_image.mp (hx i)
  choose y hmem heq using old
  have eq : z ∘ y = x := funext heq
  rw [← eq] at inj ok
  obtain ⟨f,hf,hin⟩ := decode g b L (Function.Injective.of_comp inj) ok
  refine ⟨Sum.elim f y,hf,?_⟩
  rintro (e|i)
  · exact hin e
  exact hmem i

#print axioms joinProper
#print axioms decode
#print axioms attachStar
end LECC.Boundary
end