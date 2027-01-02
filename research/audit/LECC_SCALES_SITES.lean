import LECC_SCALES
import LECC_RANKS
import Mathlib.Data.Finset.Prod

/-!
# Incidence heights and local additive decompositions

When the two heights on the same edge disagree, the numerical label of
each listed colour is decomposed as a sum of two labels. Each of those
is constant on the common colours at its end. The two sets of constants
can be obtained independently on each edge. Edges with equal heights
need no such hypothesis.
-/

open LECC.General LECC.Ranks Finset
open scoped Classical
namespace LECC.Scales
noncomputable section
variable {V E : Type} {g : E → Sym2 V} {L : E → Finset ℕ}
  {h r : V → E → ℕ} {k : ℕ}

def Flat (g : E → Sym2 V) (L : E → Finset ℕ) (v : V) (e : E) (p : ℕ → ℤ) :=
  ∀ f, v ∈ g f → e ≠ f → ∀ c ∈ L e, c ∈ L f → ∀ x ∈ L e, x ∈ L f → p c = p x

def SplitAt (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) :=
  ∀ u v, g e = s(u,v) → ∃ p q : ℕ → ℤ,
    (∀ c ∈ L e, p c + q c = (c : ℤ)) ∧ Flat g L u e p ∧ Flat g L v e q

def Permit (g : E → Sym2 V) (L : E → Finset ℕ) (h : V → E → ℕ) :=
  ∀ e u v, g e = s(u,v) → h u e = h v e ∨ SplitAt g L e

def Ordered (g : E → Sym2 V) (r h : V → E → ℕ) :=
  ∀ v e f, v ∈ g e → v ∈ g f → r v f < r v e → h v f < h v e

def LocalDiff (g : E → Sym2 V) (L : E → Finset ℕ) (h : V → E → ℕ) (e : E)
    (Y : ℕ → K) :=
  ∀ v, v ∈ g e → ∀ f, v ∈ g f → e ≠ f →
    ∀ c ∈ L e, c ∈ L f → ∀ x ∈ L e, x ∈ L f →
      Y c - Y x = power (h v e) * ((c : K) - (x : K))

private theorem byLabels (a b : ℕ) (p q : ℕ → ℤ) (c x : ℕ)
    (hc : p c + q c = (c : ℤ)) (hx : p x + q x = (x : ℤ)) (hp : p c = p x) :
    power a * Polynomial.C (q c) + power b * Polynomial.C (p c) -
      (power a * Polynomial.C (q x) + power b * Polynomial.C (p x)) =
      power a * ((c : K) - (x : K)) := by
  have eq : q c - q x = (c : ℤ) - (x : ℤ) := by omega
  have eq' := congrArg (Polynomial.C : ℤ → K) eq
  rw [map_sub, map_sub, map_natCast, map_natCast] at eq'
  rw [hp, ← eq']
  ring

theorem labels (ok : Permit g L h) (e : E) :
    ∃ Y : ℕ → K, (∀ c ∈ L e, Polynomial.eval 1 (Y c) = (c : ℤ)) ∧ LocalDiff g L h e Y := by
  obtain ⟨u,v,he⟩ : ∃ u v, g e = s(u,v) := ⟨(g e).out.1, (g e).out.2, (g e).out_eq.symm⟩
  rcases ok e u v he with eq|split
  · refine ⟨fun c => power (h u e) * (c : K), fun _ _ => by simp, ?_⟩
    intro w hw f _ _ c _ _ x _ _
    rw [he,Sym2.mem_iff] at hw
    rcases hw with rfl|rfl <;> rw [eq] <;> ring
  obtain ⟨p,q,hadd,hp,hq⟩ := split u v he
  refine ⟨fun c => power (h u e) * Polynomial.C (q c) + power (h v e) * Polynomial.C (p c),
    ?_,?_⟩
  · intro c hc
    simp [add_comm (q c), hadd c hc]
  intro w hw f hf ne c hc hc' x hx hx'
  rw [he,Sym2.mem_iff] at hw
  rcases hw with rfl | rfl
  · exact byLabels _ _ p q c x (hadd c hc) (hadd x hx) (hp f hf ne c hc hc' x hx hx')
  · dsimp only
    rw [add_comm (power _ * Polynomial.C (q c)), add_comm (power _ * Polynomial.C (q x))]
    exact byLabels _ _ q p c x ((add_comm _ _).trans (hadd c hc))
      ((add_comm _ _).trans (hadd x hx)) (hq f hf ne c hc hc' x hx hx')

abbrev Comparison (g : E → Sym2 V) (r : V → E → ℕ) :=
  {t : V × E × E // t.1 ∈ g t.2.1 ∧ t.1 ∈ g t.2.2 ∧ r t.1 t.2.2 < r t.1 t.2.1}

def site (i : Comparison g r) : V := i.val.1
def first (i : Comparison g r) : E := i.val.2.1
def second (i : Comparison g r) : E := i.val.2.2

theorem positions (i : Comparison g r) :
    site i ∈ g (first i) ∧ site i ∈ g (second i) ∧
    r (site i) (second i) < r (site i) (first i) := i.property

theorem comparisons (dis : Distinct g r) (L : E → Finset ℕ) :
    Covers g L (first (g := g) (r := r)) second := by
  rintro e f ⟨ne,v,he,hf⟩ _ _ _
  rcases lt_or_gt_of_ne (dis v e f he hf ne) with lt|gt
  · exact ⟨⟨(v,f,e),hf,he,lt⟩,Or.inr ⟨rfl,rfl⟩⟩
  · exact ⟨⟨(v,e,f),he,hf,gt⟩,Or.inl ⟨rfl,rfl⟩⟩

theorem alignedAt (order : Ordered g r h) (Y : E → ℕ → K)
    (loc : ∀ e, LocalDiff g L h e (Y e)) :
    Aligned L (first (g := g) (r := r)) second
      (fun i => h (site i) (first i) - h (site i) (second i)) Y := by
  intro i c hc hc' x hx hx'
  obtain ⟨he,hf,lt⟩ := positions i
  have ne : first i ≠ second i := fun eq => lt.ne (congrArg (r (site i)) eq.symm)
  have o := order (site i) _ _ he hf lt
  rw [loc _ _ he _ hf ne c hc hc' x hx hx',loc _ _ hf _ he ne.symm c hc' hc x hx' hx,
    ← mul_assoc, power, power, power, ← pow_add, Nat.sub_add_cancel o.le]

instance finiteComp [Finite E] : Finite (Comparison g r) := by
  let index (i : Comparison g r) : E × E × Bool :=
    (first i,second i,decide (site i = (g (first i)).out.1))
  apply Finite.of_injective index
  rintro ⟨⟨v,e,f⟩,hv,hv',_⟩ ⟨⟨w,e',f'⟩,hw,hw',_⟩ eq
  change (e,f,decide (v = (g e).out.1)) = (e',f',decide (w = (g e').out.1)) at eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,eq⟩ := eq
  have test := Bool.eq_iff_iff.mp eq
  simp only [decide_eq_true_eq] at test
  have ep := Sym2.other_spec (Sym2.out_fst_mem (g e))
  have vu := Sym2.mem_iff.mp (show v ∈ s((g e).out.1,Sym2.Mem.other (Sym2.out_fst_mem (g e))) from ep.symm ▸ hv)
  have wu := Sym2.mem_iff.mp (show w ∈ s((g e).out.1,Sym2.Mem.other (Sym2.out_fst_mem (g e))) from ep.symm ▸ hw)
  have ev : v = w := by
    by_cases h : v = (g e).out.1
    · exact h.trans (test.mp h).symm
    exact (vu.resolve_left h).trans (wu.resolve_left (mt test.mpr h)).symm
  apply Subtype.ext
  simp [ev]

variable [Fintype (Comparison g r)]

theorem atEnds (dis : Distinct g r) (e : E) (u v : V) (he : g e = s(u,v)) :
    load (first (g := g) (r := r)) e ≤ r u e + r v e := by
  let A := fun w => ({w} : Finset V) ×ˢ range (r w e)
  let code (i : Comparison g r) := (site i,r (site i) (second i))
  rw [load_apply]
  apply le_trans (b := (A u ∪ A v).card)
  · apply card_le_card_of_injOn code
    · intro i hi
      obtain ⟨he',_,lt⟩ := positions i
      have ef := (mem_filter.mp hi).2
      rw [ef,he,Sym2.mem_iff] at he'
      rw [ef] at lt
      change code i ∈ A u ∪ A v
      simp only [code,A,mem_union,mem_product,mem_singleton,mem_range]
      rcases he' with h'|h' <;> simp_all
    intro i hi j hj h'
    have eq := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have atV : site i = site j := congrArg (fun p : V × ℕ => p.1) h'
    have val : r (site i) (second i) = r (site j) (second j) := congrArg (fun p : V × ℕ => p.2) h'
    have es : second i = second j := by
      by_contra ne
      rw [← atV] at val
      exact dis (site i) _ _ (positions i).2.1 (atV.symm ▸ (positions j).2.1) ne val
    exact Subtype.ext (Prod.ext atV (Prod.ext eq es))
  apply le_trans (card_union_le _ _)
  simp only [A,card_product,card_singleton,one_mul,card_range]
  exact le_rfl

theorem loadBound (dis : Distinct g r) (comp : Complement g k r) (e : E) :
    load (first (g := g) (r := r)) e < k := by
  obtain ⟨u,v,he⟩ : ∃ u v, g e = s(u,v) := ⟨(g e).out.1, (g e).out.2, (g e).out_eq.symm⟩
  exact (atEnds dis e u v he).trans_lt ((comp e u v he).symm ▸ Nat.lt_succ_self _)

theorem fromBudget [Finite E] (dis : Distinct g r)
    (order : Ordered g r h) (ok : Permit g L h)
    (budget : ∀ e u v, g e = s(u,v) → r u e + r v e < (L e).card) :
    ∃ f, Proper g f ∧ ∀ e, f e ∈ L e := by
  choose Y hY loc using labels ok
  apply colour (first (g := g) (r := r)) second
    (fun i => h (site i) (first i) - h (site i) (second i))
    Y (comparisons dis L) _ _ hY (alignedAt order Y loc)
  · intro i
    exact Nat.sub_pos_of_lt (order _ _ _ (positions i).1 (positions i).2.1 (positions i).2.2)
  · intro e
    obtain ⟨u,v,he⟩ : ∃ u v, g e = s(u,v) := ⟨(g e).out.1, (g e).out.2, (g e).out_eq.symm⟩
    exact (atEnds dis e u v he).trans_lt (budget e u v he)

theorem fromHeights [Finite E] (dis : Distinct g r) (comp : Complement g k r)
    (order : Ordered g r h) (ok : Permit g L h) (size : ∀ e, k ≤ (L e).card) :
    ∃ f, Proper g f ∧ ∀ e, f e ∈ L e := by
  apply fromBudget dis order ok
  intro e u v he
  have := comp e u v he
  have := size e
  omega

omit [Fintype (Comparison g r)] in
theorem splitEdges [Finite E] {s : E → ℕ} (nl : ∀ e, ¬ (g e).IsDiag)
    (hr : Proper g s) (bd : ∀ e, s e < k) (size : ∀ e, k ≤ (L e).card)
    (split : ∀ e, SplitAt g L e) :
    ∃ f, Proper g f ∧ ∀ e, f e ∈ L e := by
  obtain ⟨r,dis,comp⟩ := fromRows nl hr bd
  let _ := Fintype.ofFinite (Comparison g r)
  exact fromHeights dis comp (h := r) (fun _ _ _ _ _ t => t)
    (fun e _ _ _ => Or.inr (split e)) size

#print axioms labels
#print axioms atEnds
#print axioms fromBudget
#print axioms loadBound
#print axioms fromHeights
#print axioms splitEdges

end
end LECC.Scales
