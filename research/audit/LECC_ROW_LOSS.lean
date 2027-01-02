import LECC_ROW_RESERVE
import Mathlib.Data.Finset.Union

/-!
# Protect only entries involved in a loss of three distinct colours

F is the edge type for the two rows. R consists of the other edges. The
lists and the incidence maps use the same vertices and the same true names.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.RowReserve
noncomputable section

variable {V F R : Type} {a : F → Sym2 V} {b : R → Sym2 V}
    {A : F → Finset ℕ} {B : R → Finset ℕ} {r : F → Bool}

def Touch (a : F → Sym2 V) (A : F → Finset ℕ) (v : V) (x : ℕ) : Prop :=
  ∃ f, v ∈ a f ∧ x ∈ A f

def Triple (a : F → Sym2 V) (A : F → Finset ℕ)
    (v w : V) (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ f g h : F, f ≠ g ∧ f ≠ h ∧ g ≠ h ∧
    v ∈ a f ∧ v ∈ a g ∧ w ∈ a h ∧
    ∃ y z : ℕ, x ∈ A f ∧ y ∈ A g ∧ z ∈ A h ∧
      x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

def Demanded (a : F → Sym2 V) (A : F → Finset ℕ)
    (b : R → Sym2 V) (B : R → Finset ℕ) (v : V) (x : ℕ) : Prop :=
  ∃ e : R, ∃ w, b e = s(v,w) ∧ Triple a A v w (B e) x

def Available (a : F → Sym2 V) (A : F → Finset ℕ)
    (b : R → Sym2 V) (B : R → Finset ℕ) : Prop :=
  ∀ v f, v ∈ a f → ∃ x ∈ A f, ¬ Demanded a A b B v x

private theorem reserveDemand [Fintype F] (hl : ∀ f, ¬ (a f).IsDiag)
    (hr : TwoRows a r) (size : ∀ f, 3 ≤ (A f).card)
    (free : Available a A b B) :
    ∃ c : F → ℕ, Proper a c ∧ (∀ f, c f ∈ A f) ∧
      ∀ v f g, v ∈ a f → v ∈ a g →
        Demanded a A b B v (c f) → Demanded a A b B v (c g) → f = g := by
  let P (v : V) := (univ.biUnion A).filter (Demanded a A b B v)
  have hfree (v : V) (f : F) (hv : v ∈ a f) : ∃ x ∈ A f, x ∉ P v := by
    obtain ⟨x,hx,hy⟩ := free v f hv
    exact ⟨x,hx, fun h => hy (mem_filter.mp h).2⟩
  obtain ⟨c,hc,hA,hP⟩ := reserve hl hr size hfree
  have hit (v : V) (f : F) (h : Demanded a A b B v (c f)) : c f ∈ P v :=
    mem_filter.mpr ⟨mem_biUnion.mpr ⟨f, mem_univ _, hA f⟩,h⟩
  exact ⟨c,hc,hA,fun v f g hf hg x y => hP v f g hf hg (hit v f x) (hit v g y)⟩

def Contact (a : F → Sym2 V) (b : R → Sym2 V) (f : F) (e : R) : Prop :=
  ∃ v, v ∈ a f ∧ v ∈ b e

def Lost (a : F → Sym2 V) (b : R → Sym2 V) (B : R → Finset ℕ)
    (c : F → ℕ) (e : R) : Finset ℕ :=
  (B e).filter fun x => ∃ f, Contact a b f e ∧ c f = x

theorem memLost {c : F → ℕ} {e : R} {x : ℕ} :
    x ∈ Lost a b B c e ↔ x ∈ B e ∧ ∃ f, Contact a b f e ∧ c f = x := mem_filter

private theorem noThree {c : F → ℕ} (hr : TwoRows a r) (hA : ∀ f, c f ∈ A f)
    (hP : ∀ v f g, v ∈ a f → v ∈ a g →
      Demanded a A b B v (c f) → Demanded a A b B v (c g) → f = g)
    (e : R) (u v : V) (he : b e = s(u,v)) (f g h : F)
    (hf : u ∈ a f) (hg : u ∈ a g)
    (xf : c f ∈ B e) (xg : c g ∈ B e) (xh : c h ∈ B e)
    (fg : c f ≠ c g) (fh : c f ≠ c h) (gh : c g ≠ c h)
    (hh : Contact a b h e) : False := by
  have nfg := ne_of_apply_ne c fg
  have nfh := ne_of_apply_ne c fh
  have ngh := ne_of_apply_ne c gh
  have hv : v ∈ a h := by
    obtain ⟨w,hw,hw'⟩ := hh
    rw [he,Sym2.mem_iff] at hw'
    rcases hw' with rfl | rfl
    · have p := hr f g ⟨nfg,w,hf,hg⟩
      have q := hr f h ⟨nfh,w,hf,hw⟩
      have t := hr g h ⟨ngh,w,hg,hw⟩
      revert p q t
      cases r f <;> cases r g <;> cases r h <;> simp
    · exact hw
  apply nfg
  apply hP u f g hf hg
  · exact ⟨e,v,he,f,g,h,nfg,nfh,ngh,hf,hg,hv,c g,c h,hA f,hA g,hA h,xf,xg,xh,fg,fh,gh⟩
  · exact ⟨e,v,he,g,f,h,nfg.symm,ngh,nfh,hg,hf,hv,c f,c h,hA g,hA f,hA h,
      xg,xf,xh,fg.symm,gh,fh⟩

/-- A two-row colouring that removes at most two actual options from each
remaining list. There is no assumption about colourability of the remainder. -/
theorem lossAtMostTwo [Fintype F] (hl : ∀ f, ¬ (a f).IsDiag)
    (hr : TwoRows a r) (size : ∀ f, 3 ≤ (A f).card)
    (free : Available a A b B) :
    ∃ c : F → ℕ, Proper a c ∧ (∀ f, c f ∈ A f) ∧
      ∀ e, (Lost a b B c e).card ≤ 2 := by
  obtain ⟨c,hc,hA,hP⟩ := reserveDemand hl hr size free
  refine ⟨c,hc,hA,?_⟩
  intro e
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp h
  obtain ⟨xf,f,hf,rfl⟩ := memLost.mp hx
  obtain ⟨xg,g,hg,rfl⟩ := memLost.mp hy
  obtain ⟨xh,d,hd,rfl⟩ := memLost.mp hz
  obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective (b e)
  change s(u,v) = b e at he
  have hvu : b e = s(v,u) := he.symm.trans (Sym2.eq_swap)
  have two (i : F) (hi : Contact a b i e) : u ∈ a i ∨ v ∈ a i := by
    obtain ⟨w,hw,hw'⟩ := hi
    rw [← he,Sym2.mem_iff] at hw'
    rcases hw' with rfl|rfl
    · exact .inl hw
    · exact .inr hw
  have bad := noThree hr hA hP e
  rcases two f hf with p|p <;> rcases two g hg with q|q
  · exact bad u v he.symm f g d p q xf xg xh xy xz yz hd
  · rcases two d hd with t|t
    · exact bad u v he.symm f d g p t xf xh xg xz xy yz.symm hg
    · exact bad v u hvu g d f q t xg xh xf yz xy.symm xz.symm hf
  · rcases two d hd with t|t
    · exact bad u v he.symm g d f q t xg xh xf yz xy.symm xz.symm hf
    · exact bad v u hvu f d g p t xf xh xg xz xy yz.symm hg
  · exact bad v u hvu f g d p q xf xg xh xy xz yz hd

/-- Apply a choosability theorem to the actual remaining graph once. -/
theorem attach [Fintype F] {k : ℕ} (hl : ∀ f, ¬ (a f).IsDiag)
    (hr : TwoRows a r) (size : ∀ f, 3 ≤ (A f).card) (big : ∀ e, k ≤ (B e).card)
    (free : Available a A b B)
    (rest : ∀ D : R → Finset ℕ, (∀ e, k - 2 ≤ (D e).card) →
      ∃ d, Proper b d ∧ ∀ e, d e ∈ D e) :
    ∃ c d, Proper a c ∧ Proper b d ∧ (∀ f, c f ∈ A f) ∧
      (∀ e, d e ∈ B e) ∧ ∀ f e, Contact a b f e → c f ≠ d e := by
  obtain ⟨c,hc,hA,h2⟩ := lossAtMostTwo hl hr size free
  let D (e : R) := B e \ Lost a b B c e
  have sub (e : R) : Lost a b B c e ⊆ B e := fun _ hx => (memLost.mp hx).1
  have enough (e : R) : k - 2 ≤ (D e).card := by
    dsimp only [D]
    rw [card_sdiff_of_subset (sub e)]
    have := big e
    have := h2 e
    omega
  obtain ⟨d,hd,hD⟩ := rest D enough
  refine ⟨c,d,hc,hd,hA,fun e => (mem_sdiff.mp (hD e)).1,?_⟩
  intro f e h eq
  obtain ⟨hb,hout⟩ := mem_sdiff.mp (hD e)
  exact hout (memLost.mpr ⟨hb,f,h,eq⟩)

/-- Specialization to an edge partition of the original graph. -/
theorem attachToGraph {E : Type} [Fintype E] {g : E → Sym2 V} {L : E → Finset ℕ}
    (keep : E → Prop) {k : ℕ} (hk : 3 ≤ k)
    (nl : ∀ e, ¬ (g e).IsDiag) (large : ∀ e, k ≤ (L e).card)
    (row : {i // keep i} → Bool)
    (hr : TwoRows (fun f => g f.val) row)
    (free : Available (fun f : {i // keep i} => g f.val) (fun f => L f.val)
      (fun e : {i // ¬keep i} => g e.val) (fun e => L e.val))
    (rest : ∀ D : {i // ¬keep i} → Finset ℕ, (∀ e, k - 2 ≤ (D e).card) →
      ∃ d, Proper (fun e => g e.val) d ∧ ∀ e, d e ∈ D e) :
    ∃ t, Proper g t ∧ ∀ e, t e ∈ L e := by
  obtain ⟨c,d,hc,hd,hA,hB,hcd⟩ := attach
    (a := fun f : {i // keep i} => g f.val) (A := fun f => L f.val)
    (b := fun e : {i // ¬keep i} => g e.val) (B := fun e => L e.val)
    (fun f => nl f.val) hr (fun f => hk.trans (large f.val))
    (fun e => large e.val) free rest
  let t (e : E) := if h : keep e then c ⟨e,h⟩ else d ⟨e,h⟩
  refine ⟨t,?_,?_⟩
  · rintro e f ⟨ne,v,he,hf⟩
    dsimp only [t]
    split <;> split
    · exact hc _ _ ⟨fun eq => ne (congrArg Subtype.val eq), v, he, hf⟩
    · exact hcd _ _ ⟨v,he,hf⟩
    · exact (hcd _ _ ⟨v,hf,he⟩).symm
    · exact hd _ _ ⟨fun eq => ne (congrArg Subtype.val eq), v, he, hf⟩
  · intro e
    dsimp only [t]
    split
    · rename_i h
      exact hA ⟨e,h⟩
    · rename_i h
      exact hB ⟨e,h⟩

#print axioms lossAtMostTwo
#print axioms attachToGraph

end
end LECC.RowReserve
