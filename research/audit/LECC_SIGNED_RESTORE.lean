import LECC_SIGNED_STARS

/-!
# Restoring a deleted matching after simultaneous polynomial constraints

All compatibility checks use one star or the four edge positions around one
deleted edge. The score involves only the ordinary local choices of exponents.
-/

open LECC.General LECC.Signed Finset
open scoped Classical
namespace LECC.SignedStars
noncomputable section
variable {V F R E : Type} {a : F → Sym2 V} {A : F → Finset ℕ}
  {b : R → Sym2 V} {B : R → Finset ℕ} {s : V → Star F}

def Fits (a : F → Sym2 V) (A : F → Finset ℕ) (v : V) (u : Star F) : Prop :=
  match u with
  | .full i j k => ∀ f, v ∈ a f → f = i ∨ f = j ∨ f = k
  | .port i j p q => (∀ f, v ∈ a f → f = i ∨ f = j) ∧
      ∀ x ∈ A i, x ∈ A j → p.val x = q.val x

def Room (S : Finset ℕ) (x y z t : ℕ) : Prop :=
  ∃ c ∈ S, c ≠ x ∧ c ≠ y ∧ c ≠ z ∧ c ≠ t

def Compatible (A : F → Finset ℕ) (u v : Star F) (S : Finset ℕ) : Prop :=
  match u,v with
  | .port i j p q, .port k l r t =>
    ∀ x ∈ A i, ∀ y ∈ A j, ∀ z ∈ A k, ∀ w ∈ A l,
      p.val x ≠ q.val y → r.val z ≠ t.val w → Room S x y z w
  | _,_ => False

def Boundary (s : V → Star F) (A : F → Finset ℕ) (b : R → Sym2 V)
    (B : R → Finset ℕ) : Prop :=
  ∀ e, ∃ v w, b e = s(v,w) ∧ Compatible A (s v) (s w) (B e)

def DisjointEdges (b : R → Sym2 V) : Prop := ∀ e d, ¬ Adj b e d

private theorem separate (v : V) (u : Star F) (hu : Fits a A v u)
    (x : F → ℕ) (hx : ∀ f, x f ∈ A f) (hn : u.val x ≠ 0)
    {f d : F} (hf : v ∈ a f) (hd : v ∈ a d) (hne : f ≠ d) : x f ≠ x d := by
  cases u with
  | full i j k =>
    dsimp only [Fits] at hu
    have hij : x i ≠ x j := fun h => hn (by simp [Star.val,h])
    have hjk : x j ≠ x k := fun h => hn (by simp [Star.val,h])
    have hik : x i ≠ x k := fun h => hn (by simp [Star.val,h])
    rcases hu f hf with rfl|rfl|rfl <;> rcases hu d hd with rfl|rfl|rfl <;>
      first | assumption | exact Ne.symm (by assumption) | exact (hne rfl).elim
  | port i j p q =>
    dsimp only [Fits] at hu
    have hij : x i ≠ x j := by
      intro eq
      apply hn
      exact sub_eq_zero.mpr ((hu.2 (x i) (hx i) (eq.symm ▸ hx j)).trans (congrArg q.val eq))
    rcases hu.1 f hf with rfl|rfl <;> rcases hu.1 d hd with rfl|rfl <;>
      first | assumption | exact Ne.symm (by assumption) | exact (hne rfl).elim

private theorem restoreOne (v w : V) (U W : Star F) {S : Finset ℕ}
    (fitU : Fits a A v U) (fitW : Fits a A w W)
    (safe : Compatible A U W S) (x : F → ℕ) (hx : ∀ f, x f ∈ A f)
    (nv : U.val x ≠ 0) (nw : W.val x ≠ 0) :
    ∃ c ∈ S, ∀ f, (v ∈ a f ∨ w ∈ a f) → c ≠ x f := by
  cases U with
  | full => exact False.elim safe
  | port i j p q =>
    cases W with
    | full => exact False.elim safe
    | port k l r t =>
      dsimp only [Compatible] at safe
      dsimp only [Fits] at fitU fitW
      obtain ⟨c,hc,h1,h2,h3,h4⟩ :=
        safe _ (hx i) _ (hx j) _ (hx k) _ (hx l) (sub_ne_zero.mp nv) (sub_ne_zero.mp nw)
      refine ⟨c,hc,?_⟩
      rintro f (h|h)
      · rcases fitU.1 f h with rfl|rfl <;> assumption
      · rcases fitW.1 f h with rfl|rfl <;> assumption

theorem colourAndRestore [Fintype V] [Fintype F] (ha : ∀ e, 3 ≤ (A e).card)
    (fit : ∀ v, Fits a A v (s v))
    (count : ∑ v, (s v).arity = Fintype.card F * 2)
    (nz : signedSum s ≠ 0) (boundary : Boundary s A b B) (matching : DisjointEdges b) :
    ∃ x y, Proper a x ∧ Proper b y ∧ (∀ f, x f ∈ A f) ∧ (∀ e, y e ∈ B e) ∧
      ∀ f e v, v ∈ a f → v ∈ b e → x f ≠ y e := by
  obtain ⟨x,hx,hn⟩ := chooseStars s A ha count nz
  have pick (e : R) : ∃ c ∈ B e, ∀ f v, v ∈ a f → v ∈ b e → x f ≠ c := by
    obtain ⟨v,w,he,hw⟩ := boundary e
    obtain ⟨c,hc,good⟩ :=
      restoreOne v w (s v) (s w) (fit v) (fit w) hw x hx (hn v) (hn w)
    refine ⟨c,hc,?_⟩
    intro f z h hz
    rw [he, Sym2.mem_iff] at hz
    rcases hz with rfl|rfl
    · exact (good f (.inl h)).symm
    · exact (good f (.inr h)).symm
  choose y hy hsep using pick
  refine ⟨x,y,?_,fun e d h => (matching e d h).elim,hx,hy,fun f e => hsep e f⟩
  rintro f d ⟨ne,v,hf,hd⟩
  exact separate v (s v) (fit v) x hx (hn v) hf hd ne

theorem signedCriterion [Fintype V] [Fintype E] (g : E → Sym2 V) (L : E → Finset ℕ)
    (keep : E → Prop) (s : V → Star {e // keep e})
    (large : ∀ e, keep e → 3 ≤ (L e).card)
    (fit : ∀ v, Fits (fun f => g f.val) (fun f => L f.val) v (s v))
    (count : ∑ v, (s v).arity = Fintype.card {e // keep e} * 2)
    (nz : signedSum s ≠ 0)
    (boundary : Boundary s (fun f => L f.val) (fun e : {i // ¬ keep i} => g e.val)
      (fun e => L e.val))
    (matching : DisjointEdges (fun e : {i // ¬ keep i} => g e.val)) :
    ∃ t, Proper g t ∧ ∀ e, t e ∈ L e := by
  obtain ⟨x,y,hx,hy,hA,hB,sep⟩ := colourAndRestore
    (a := fun f : {i // keep i} => g f.val) (A := fun f => L f.val)
    (b := fun e : {i // ¬keep i} => g e.val) (B := fun e => L e.val)
    (fun f => large f.val f.property) fit count nz boundary matching
  let t (e : E) := if h : keep e then x ⟨e,h⟩ else y ⟨e,h⟩
  refine ⟨t,?_,?_⟩
  · rintro e f ⟨ne,v,he,hf⟩
    dsimp only [t]
    split <;> split
    · exact hx _ _ ⟨fun eq => ne (congrArg Subtype.val eq), v, he, hf⟩
    · exact sep _ _ v he hf
    · exact (sep _ _ v hf he).symm
    · exact hy _ _ ⟨fun eq => ne (congrArg Subtype.val eq), v, he, hf⟩
  · intro e
    dsimp only [t]
    split
    · rename_i h
      exact hA ⟨e,h⟩
    · rename_i h
      exact hB ⟨e,h⟩

#print axioms colourAndRestore
#print axioms signedCriterion

end
end LECC.SignedStars
