import LECC_SCALES_ROOT
import LECC_THREE_POINTS

/-!
# A specified pair of ports and a forbidden transfer rule

The root is a leaf on the input edge. We reserve two powers at that edge
and use just three input colours. The output edge can be arbitrary.
-/

open LECC.General LECC.Signed LECC.ThreePoints MvPolynomial Finset
open scoped Classical
namespace LECC.Scales
noncomputable section

variable {V E I : Type} {g : E → Sym2 V} {L : E → Finset ℕ}

theorem linTop [Fintype I] (a b : I → E) (d : I → ℕ) (q : I → K) (hd : ∀ i, 0 < d i) :
    (∏ i, lin a b d q i).coeff (load a) ≠ 0 ∧
    (∏ i, lin a b d q i).totalDegree ≤ (load a).degree := by
  have tot : (∑ _ : I, (1 : ℕ)) = (load a).degree := by rw [load, map_sum]; simp
  have deg : ∀ i j, (exponent a b i j).degree ≤ 1 := by simp [exponent]
  constructor
  · rw [coeffProduct (exponent a b) (weight d) (load a)
      (fun _ => 1) (lin a b d q) tot deg (lowLin a b d q)]
    exact unitScore a b d hd
  rw [← tot]
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum ?_)
  intro i _
  unfold lin
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_X _).le
    apply (totalDegree_mul _ _).trans
    simp only [totalDegree_C,totalDegree_X,zero_add,le_refl]
  simp only [totalDegree_C,Nat.zero_le]

def OutOf (f : E → ℕ) (a b : E) (x y u v w z : ℕ) : Prop :=
  ¬ ((f a = x ∧ f b = y) ∨ (f a = u ∧ f b = v) ∨ (f a = w ∧ f b = z))

theorem avoidThree [Finite E] [Fintype I] (a b : E) (x y u v w z : ℕ)
    (inp : L a = {x,u,w}) (outp : {y,v,z} ⊆ L b)
    (nd : det (x : ℤ) y u v w z ≠ 0)
    (i j : I → E) (d : I → ℕ) (Y : E → ℕ → K)
    (cov : Covers g L i j) (hd : ∀ t, 0 < d t)
    (cap : ∀ e, (load i + Finsupp.single a 2 : E →₀ ℕ) e < (L e).card)
    (name : ∀ e, ∀ c ∈ L e, Polynomial.eval 1 (Y e c) = (c : ℤ))
    (H : Aligned L i j d Y) :
    ∃ f, Proper g f ∧ (∀ e, f e ∈ L e) ∧ OutOf f a b x y u v w z := by
  obtain ⟨q,hq⟩ := offsets H
  let S := fun e => (L e).image (Y e)
  have big (e : E) : (load i + Finsupp.single a 2 : E →₀ ℕ) e < (S e).card := by
    have inj : Set.InjOn (Y e) (L e) := by
      intro c hc r hr he
      have h := congrArg (Polynomial.eval (1 : ℤ)) he
      rw [name e c hc, name e r hr] at h
      exact Nat.cast_injective (R := ℤ) h
    unfold S
    rw [card_image_of_injOn inj]
    exact cap e
  have lifted : det (Y a x) (Y b y) (Y a u) (Y b v) (Y a w) (Y b z) ≠ 0 := by
    intro eq
    have h := congrArg (Polynomial.eval (1 : ℤ)) eq
    apply nd
    simp only [det,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_zero] at h
    rw [name a x (by simp [inp]),name a u (by simp [inp]),name a w (by simp [inp]),
      name b y (outp (by simp)),name b v (outp (by simp)),name b z (outp (by simp))] at h
    exact h
  obtain ⟨nz,deg⟩ := linTop i j d q hd
  obtain ⟨h,hin,hval,miss⟩ := avoid _ _ nz deg a b _ _ _ _ _ _ lifted S big
  have pre (e : E) : ∃ c ∈ L e, Y e c = h e := mem_image.mp (hin e)
  choose f hf he using pre
  rw [eval_prod] at hval
  have good (t : I) : f (i t) ≠ f (j t) := by
    intro ht
    apply hval
    apply prod_eq_zero (mem_univ t)
    rw [lin, eval_add, eval_sub, eval_mul, eval_C, eval_C, eval_X, eval_X,
      ← he, ← he, ← ht]
    exact hq t _ (hf _) (ht.symm ▸ hf (j t))
  refine ⟨f,?_,hf,?_⟩
  · intro e e' hedge heq
    obtain ⟨t,ht⟩ := cov e e' hedge _ (hf e) (heq.symm ▸ hf e')
    rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact good t heq
    · exact good t heq.symm
  intro hit
  apply miss
  rw [← he, ← he]
  rcases hit with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [ha,hb]

#print axioms avoidThree

variable {s : E → ℕ} {R : Finset E} {k : ℕ}

theorem splitMono {M : E → Finset ℕ} (sub : ∀ e, M e ⊆ L e) {e : E}
    (split : SplitAt g L e) : SplitAt g M e := by
  intro u v he
  obtain ⟨p,q,add,hp,hq⟩ := split u v he
  refine ⟨p,q,fun c hc => add c (sub _ hc),?_,?_⟩
  · exact fun f hv ne c hc hc' x hx hx' =>
      hp f hv ne c (sub _ hc) (sub _ hc') x (sub _ hx) (sub _ hx')
  exact fun f hv ne c hc hc' x hx hx' =>
    hq f hv ne c (sub _ hc) (sub _ hc') x (sub _ hx) (sub _ hx')

/-- Directly test the smaller input list. No condition on how the two
ports are coloured in the ordinary witness is needed. -/
theorem escapeAt [Fintype E] (a b : E) (p : V) (x y u v w z : ℕ)
    (hp : p ∈ g a) (only : ∀ e, p ∈ g e → e = a)
    (inp : L a = {x,u,w}) (three : (L a).card = 3) (outp : {y,v,z} ⊆ L b)
    (nd : det (x : ℤ) y u v w z ≠ 0)
    (nl : ∀ e, ¬ (g e).IsDiag) (hr : Proper g s) (bd : ∀ e, s e < k)
    (long : ∀ e, e ≠ a → k ≤ (L e).card)
    (leaf : LeafProperty g R) (split : ∀ e, e ∉ R → SplitAt g L e) :
    ∃ f, Proper g f ∧ (∀ e, f e ∈ L e) ∧ OutOf f a b x y u v w z := by
  let T : E → Finset ℕ := fun e => if e = a then {0} else L e
  have rd : rootDegree g p ≤ 1 := by
    apply card_le_one.mpr
    intro e he j hj
    exact (only _ (mem_filter.mp he).2).trans (only _ (mem_filter.mp hj).2).symm
  have small (e : E) (h : p ∈ g e) : rootDegree g p ≤ (T e).card := by
    simpa [T,only _ h] using rd
  have large (e : E) (h : p ∉ g e) : k ≤ (T e).card := by
    have ne : e ≠ a := fun eq => h (eq.symm ▸ hp)
    simpa [T,ne] using long e ne
  obtain ⟨r,dis,bu⟩ := rootBudget p nl hr bd small large
  obtain ⟨h,ord,lv⟩ := glue r leaf
  have ok : Permit g L h := by
    intro e m n he
    by_cases er : e ∈ R
    · exact Or.inl (lv e er m n he)
    exact Or.inr (split e er)
  let _ := Fintype.ofFinite (Comparison g r)
  choose Y hY loc using labels ok
  apply avoidThree a b x y u v w z inp outp nd (first (g := g) (r := r)) second
    (fun i => h (site i) (first i) - h (site i) (second i)) Y
    (comparisons dis L) _ _ hY (alignedAt ord Y loc)
  · intro i
    exact Nat.sub_pos_of_lt (ord _ _ _ (positions i).1 (positions i).2.1 (positions i).2.2)
  intro e
  obtain ⟨m,n,he⟩ : ∃ m n, g e = s(m,n) := ⟨(g e).out.1, (g e).out.2, (g e).out_eq.symm⟩
  have bound := (atEnds dis e m n he).trans_lt (bu e m n he)
  by_cases ha : e = a
  · subst e
    simp only [T,↓reduceIte,card_singleton] at bound
    rw [Finsupp.add_apply,Finsupp.single_eq_same,three]
    omega
  simpa [Finsupp.single_apply,ha,Ne.symm ha,T] using bound

theorem escapeForest [Fintype E] (a b : E) (p : V) (x y u v w z : ℕ)
    (hp : p ∈ g a) (only : ∀ e, p ∈ g e → e = a) (ne : a ≠ b)
    (inp : {x,u,w} ⊆ L a) (xu : x ≠ u) (xw : x ≠ w) (uw : u ≠ w)
    (outp : {y,v,z} ⊆ L b) (nd : det (x : ℤ) y u v w z ≠ 0)
    (nl : ∀ e, ¬ (g e).IsDiag) (hr : Proper g s) (bd : ∀ e, s e < k)
    (long : ∀ e, e ≠ a → k ≤ (L e).card)
    (leaf : LeafProperty g R) (split : ∀ e, e ∉ R → SplitAt g L e) :
    ∃ f, Proper g f ∧ (∀ e, f e ∈ L e) ∧ f a ∈ ({x,u,w} : Finset ℕ) ∧
      OutOf f a b x y u v w z := by
  let M (e : E) := if e = a then ({x,u,w} : Finset ℕ) else L e
  have sub (e) : M e ⊆ L e := by
    by_cases eq : e = a
    · simpa [M,eq] using inp
    simp [M,eq]
  have atA : M a = {x,u,w} := by simp [M]
  have atB : M b = L b := by simp [M,Ne.symm ne]
  have ca : (M a).card = 3 := by
    rw [atA,card_insert_of_notMem (by simp [xu,xw]),card_insert_of_notMem (by simp [uw])]
    rfl
  have outside (e : E) (he : e ≠ a) : k ≤ (M e).card := by simpa [M,he] using long e he
  obtain ⟨f,hf,ok,miss⟩ := escapeAt a b p x y u v w z hp only atA ca
    (by rw [atB]; exact outp) nd nl hr bd outside leaf (fun e he => splitMono sub (split e he))
  exact ⟨f,hf,fun e => sub e (ok e),atA ▸ ok a,miss⟩

#print axioms escapeAt
#print axioms escapeForest

end
end LECC.Scales
