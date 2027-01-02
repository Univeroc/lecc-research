import LECC_SIGNED_CYCLES

/-!
# A reachability and parity criterion, without a nonzero-sum hypothesis

A vertex is allowed if its entire reachable set is eligible and conflict
free. Uniform positivity is equivalent to positivity on each allowed
strongly connected component. The latter needs only reachability queries
in the directed graph of implications, not a search for list colourings.
-/

open LECC.General LECC.Signed Finset Relation
open scoped Classical
namespace LECC.PrivateRows.Transfer
noncomputable section
variable {V E : Type} {g : E → Sym2 V}
variable {n : Equiv.Perm V} {m : V → V} {p : V → Slot} {x : V → Bool}

def Reach (n : Equiv.Perm V) (m : V → V) (p : V → Slot) :=
  ReflTransGen (arc n m p)

def Allowed (n : Equiv.Perm V) (m : V → V) (p : V → Slot) (v : V) : Prop :=
  (∀ a, Reach n m p v a → Eligible n m p a) ∧
  (∀ a b, Reach n m p v a → Reach n m p v b → ¬ Conflict m p a b)

theorem holdsOn (hx : Closed n m p x) {v w : V} (hv : x v = true)
    (hvw : Reach n m p v w) : x w = true :=
  reach_closed (q := fun a => x a = true) (fun a ha => (hx a ha).2.1) hvw hv

theorem allowedOfOn (hx : Closed n m p x) {v : V} (hv : x v = true) : Allowed n m p v := by
  refine ⟨fun a ha => (hx a (holdsOn hx hv ha)).1, ?_⟩
  intro a b ha hb h
  have hf := (hx a (holdsOn hx hv ha)).2.2 b h
  simp [holdsOn hx hv hb] at hf

def allFrom (n : Equiv.Perm V) (m : V → V) (p : V → Slot) (v w : V) : Bool :=
  decide (Reach n m p v w)

def restFrom (n : Equiv.Perm V) (m : V → V) (p : V → Slot) (v w : V) : Bool :=
  decide (Reach n m p v w ∧ ¬ Reach n m p w v)

theorem allClosed {v : V} (h : Allowed n m p v) :
    Closed n m p (allFrom n m p v) := by
  intro a ha
  have hr : Reach n m p v a := of_decide_eq_true ha
  refine ⟨h.1 a hr, fun b hb => decide_eq_true (hr.tail hb),?_⟩
  intro b hb
  exact Bool.eq_false_of_not_eq_true fun h' => h.2 a b hr (of_decide_eq_true h') hb

theorem restClosed {v : V} (h : Allowed n m p v) :
    Closed n m p (restFrom n m p v) := by
  intro a ha
  have hr : Reach n m p v a ∧ ¬ Reach n m p a v := of_decide_eq_true ha
  refine ⟨h.1 a hr.1,?_,?_⟩
  · intro b hb
    unfold restFrom
    exact decide_eq_true ⟨hr.1.tail hb,fun h' => hr.2 (.head hb h')⟩
  · intro b hb
    apply Bool.eq_false_of_not_eq_true
    intro h'
    have ht : Reach n m p v b ∧ ¬ Reach n m p b v := of_decide_eq_true h'
    exact h.2 a b hr.1 ht.1 hb

variable [Fintype V]

def cone (n : Equiv.Perm V) (m : V → V) (p : V → Slot) (v : V) :=
  univ.filter (fun w => Reach n m p v w)

def block (n : Equiv.Perm V) (m : V → V) (p : V → Slot) (v : V) :=
  univ.filter (fun w => Reach n m p v w ∧ Reach n m p w v)

theorem cone_eq {v w : V} : cone n m p w = cone n m p v ↔
    Reach n m p v w ∧ Reach n m p w v := by
  have mem (a b : V) : b ∈ cone n m p a ↔ Reach n m p a b := by simp [cone]
  constructor
  · intro h
    constructor
    · rw [← mem,← h,mem]
      exact .refl
    · rw [← mem,h,mem]
      exact .refl
  · rintro ⟨h,k⟩
    ext a
    rw [mem,mem]
    exact ⟨fun ha => h.trans ha, fun ha => k.trans ha⟩

def eps (n : Equiv.Perm V) (p : V → Slot) (v : V) : ℤ :=
  correction (p (n.symm v)) (p v) true

def active (x : V → Bool) := univ.filter (fun v => x v = true)

theorem sign_eq_prod (n : Equiv.Perm V) (p : V → Slot) (x : V → Bool) :
    sign n p x = ∏ v ∈ active x, eps n p v := by
  let f (v : V) := if x v = true then eps n p v else 1
  unfold active
  rw [prod_filter]
  change _ = ∏ v, f v
  rw [← Equiv.prod_comp n f]
  refine prod_congr rfl ?_
  intro v _
  cases hx : x (n v) <;> simp [f,eps,hx,correction]

def PositiveBlocks (n : Equiv.Perm V) (m : V → V) (p : V → Slot) :=
  ∀ v, Allowed n m p v → ∏ w ∈ block n m p v, eps n p w = 1

theorem positiveIfBlocks (hp : PositiveBlocks n m p) (hx : Closed n m p x) :
    sign n p x = 1 := by
  rw [sign_eq_prod]
  let c := cone n m p
  have hc : ∀ i ∈ active x, c i ∈ (active x).image c := fun i h => mem_image_of_mem c h
  rw [← prod_fiberwise_of_maps_to hc]
  apply prod_eq_one
  intro s hs
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
  have hon : x v = true := (mem_filter.mp hv).2
  have eq : (active x).filter (fun i => c i = c v) = block n m p v := by
    ext i
    simp only [active,block,c,mem_filter,mem_univ,true_and,cone_eq]
    exact ⟨fun h => h.2,fun h => ⟨holdsOn hx hon h.1,h⟩⟩
  rw [eq]
  exact hp _ (allowedOfOn hx hon)

theorem blocksIfPositive (hp : ∀ x, Closed n m p x → sign n p x = 1) :
    PositiveBlocks n m p := by
  intro v hv
  have h := hp _ (allClosed hv)
  have ht := hp _ (restClosed hv)
  rw [sign_eq_prod] at h ht
  have split : active (allFrom n m p v) =
      block n m p v ∪ active (restFrom n m p v) := by
    ext i
    simp only [active,block,mem_union,mem_filter,mem_univ,allFrom,restFrom,
      decide_eq_true_eq,true_and]
    exact ⟨fun hi => if h' : Reach n m p i v then .inl ⟨hi,h'⟩ else .inr ⟨hi,h'⟩,
      fun hi => hi.elim And.left And.left⟩
  have dis : Disjoint (block n m p v) (active (restFrom n m p v)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [block,active,mem_filter,mem_univ,restFrom,decide_eq_true_eq,true_and] at hi hi'
    exact hi'.2 hi.2
  rw [split,prod_union dis,ht,mul_one] at h
  exact h

theorem allPositive_iff_blocks (inv : Function.Involutive m) :
    (∀ x, Binary n m p x → sign n p x = 1) ↔ PositiveBlocks n m p := by
  constructor
  · intro h
    exact blocksIfPositive fun y hy => h _ (binaryOfClosed inv hy)
  · intro h y hy
    exact positiveIfBlocks h (closedOfBinary inv hy)

theorem positiveBinary (inv : Function.Involutive m) (h : PositiveBlocks n m p) :
    0 < binaryScore n m p := by
  have hh := (allPositive_iff_blocks inv).mpr h
  apply sum_pos'
  · intro y hy
    rw [hh _ (mem_filter.mp hy).2]
    decide
  · let y : V → Bool := fun _ => false
    have hy : Binary n m p y := binaryOfClosed inv (by intro a ha; contradiction)
    refine ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,?_⟩
    rw [hh _ hy]
    decide

variable [Fintype E]

theorem colourBlocks (F : Frame g) (nl : ∀ e, ¬ (g e).IsDiag)
    (L : E → Finset ℕ) (size : ∀ e, (L e).card = 3)
    (p : V → Slot) (fresh : ∀ v, Special L ((F.s v).rotate (p v)))
    (ok : PositiveBlocks F.next F.mate p) :
    ∃ f, Proper g f ∧ ∀ e, f e ∈ L e :=
  colourBinary F nl L size p fresh (positiveBinary (mateInvolutive F) ok).ne'

#print axioms allPositive_iff_blocks
#print axioms positiveBinary
#print axioms colourBlocks
end
end LECC.PrivateRows.Transfer
