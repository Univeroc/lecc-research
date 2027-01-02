import LECC_ROW_RESERVE

/-!
# Complementary ranks from an ordinary edge colouring

A partial ordinary colouring may miss one or more rows at a vertex.
For each pair of opposite rows we first select distinct ends, then reverse
one of the two paths leaving any vertex with two departures. The operation
is encoded by an inductive closure, without a path decomposition.
-/

open LECC.General LECC.RowReserve Finset
open scoped Classical
namespace LECC.Ranks
noncomputable section
variable {V E : Type} {g : E → Sym2 V}

private inductive Flip (o m : E → V) (r : E → Bool) : E → Prop
  | start (e) : (∀ j, o j ≠ m e) → r e = false → Flip o m r e
  | step (j e) : o j = m e → Flip o m r j → Flip o m r e

private theorem rule {o : E → V} (ho : Function.Injective o) (m : E → V) (r : E → Bool)
    {e f : E} (eq : o f = m e) : Flip o m r e ↔ Flip o m r f := by
  constructor
  · intro he
    cases he with
    | start _ h _ => exact (h f eq).elim
    | step j _ hj h => exact ho (hj.trans eq.symm) ▸ h
  exact Flip.step f e eq

private theorem startRule {o m : E → V} (r : E → Bool)
    {e : E} (h : ∀ j, o j ≠ m e) : Flip o m r e ↔ r e = false := by
  constructor
  · intro he
    cases he with
    | start _ _ heq => exact heq
    | step j _ hj _ => exact (h j hj).elim
  exact Flip.start e h

theorem twoEnds [Finite E] {r : E → Bool} (nl : ∀ e, ¬ (g e).IsDiag) (hr : TwoRows g r) :
    ∃ p : V → E → Bool,
      (∀ e u v, g e = s(u,v) → p u e ≠ p v e) ∧
      (∀ v e f, v ∈ g e → v ∈ g f → e ≠ f → p v e ≠ p v f) := by
  obtain ⟨o,ho,hm⟩ := ownerExists nl hr
  let m (e : E) := Sym2.Mem.other (hm e)
  have ends (e : E) : g e = s(o e, m e) := (Sym2.other_spec (hm e)).symm
  have other (e : E) (v : V) (hv : v ∈ g e) (hne : o e ≠ v) : m e = v := by
    rw [ends e,Sym2.mem_iff] at hv
    exact (hv.resolve_left (Ne.symm hne)).symm
  let p (v : V) (e : E) :=
    if o e = v then decide (Flip o m r e) else !(decide (Flip o m r e))
  refine ⟨p,?_,?_⟩
  · intro e u v he
    have huv : u ≠ v := by
      rintro rfl
      exact nl e (by simp [he])
    have h := hm e
    rw [he, Sym2.mem_iff] at h
    rcases h with h|h
    · simp [p,h,huv]
    · simp [p,h,huv.symm]
  intro v e f he hf hne
  by_cases oe : o e = v
  · have of' : o f ≠ v := fun h => hne (ho (oe.trans h.symm))
    have eq := rule ho m r (oe.trans (other _ _ hf of').symm)
    simp [p,oe,of',eq]
  have me := other _ _ he oe
  by_cases of' : o f = v
  · have eq := rule ho m r (of'.trans me.symm)
    simp [p,oe,of',eq]
  have mf := other _ _ hf of'
  have none (j : E) : o j ≠ v := by
    intro hj
    have hv : v ∈ g j := hj ▸ hm j
    have je : j ≠ e := by rintro rfl; exact oe hj
    have jf : j ≠ f := by rintro rfl; exact of' hj
    have a := hr j e ⟨je,v,hv,he⟩
    have b := hr j f ⟨jf,v,hv,hf⟩
    have c := hr e f ⟨hne,v,he,hf⟩
    cases h : r j <;> cases i : r e <;> cases k : r f <;> simp_all
  have ae := startRule (o := o) (m := m) (e := e) r (by rw [me]; exact none)
  have af := startRule (o := o) (m := m) (e := f) r (by rw [mf]; exact none)
  have ab := hr e f ⟨hne,v,he,hf⟩
  cases h : r e <;> cases i : r f <;> simp [p,oe,of',ae,af,h,i] <;> simp_all

def Distinct (g : E → Sym2 V) (h : V → E → ℕ) : Prop :=
  ∀ v e f, v ∈ g e → v ∈ g f → e ≠ f → h v e ≠ h v f

def Complement (g : E → Sym2 V) (k : ℕ) (h : V → E → ℕ) : Prop :=
  ∀ e u v, g e = s(u,v) → h u e + h v e + 1 = k

def rowPair (k i : ℕ) : ℕ := min i (k - 1 - i)

private theorem sameSide {k i j : ℕ} (hi : i < k) (hj : j < k)
    (h : rowPair k i = rowPair k j) (p : i ≤ k - 1 - i ↔ j ≤ k - 1 - j) : i = j := by
  unfold rowPair at h
  omega

private theorem lowHigh {k i : ℕ} (hi : i < k) (p : Bool) :
    rowPair k (if p then rowPair k i else k - 1 - rowPair k i) = rowPair k i := by
  unfold rowPair
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem pairRanks [Finite E] {r : E → ℕ} {k : ℕ} (nl : ∀ e, ¬ (g e).IsDiag)
    (hr : Proper g r) (bd : ∀ e, r e < k) :
    ∃ h, Distinct g h ∧ Complement g k h ∧
      ∀ v e, rowPair k (h v e) = rowPair k (r e) := by
  let z (e : E) := rowPair k (r e)
  let F (j : ℕ) := { e : E // z e = j }
  let b (j : ℕ) (e : F j) := decide (r e.val ≤ k - 1 - r e.val)
  let a (j : ℕ) (e : F j) := g e.val
  have two (j : ℕ) : TwoRows (a j) (b j) := by
    rintro e f ⟨ne,v,he,hf⟩ h
    have neq : e.val ≠ f.val := fun hh => ne (Subtype.ext hh)
    have h' := Bool.eq_iff_iff.mp h
    simp only [b,decide_eq_true_eq] at h'
    exact hr _ _ ⟨neq,v,he,hf⟩
      (sameSide (bd _) (bd _) (e.property.trans f.property.symm) h')
  choose p hp hd using fun j => twoEnds (fun e : F j => nl e.val) (two j)
  let bit (v : V) (e : E) := p (z e) v ⟨e,rfl⟩
  have opposite (e : E) (u v) (h : g e = s(u,v)) : bit u e ≠ bit v e :=
    hp (z e) ⟨e,rfl⟩ u v h
  have localNe (v : V) (e f : E) (he : v ∈ g e) (hf : v ∈ g f)
      (ne : e ≠ f) (ze : z e = z f) : bit v e ≠ bit v f := by
    have nd : (⟨e,rfl⟩ : F (z e)) ≠ ⟨f,ze.symm⟩ := fun h => ne (congrArg Subtype.val h)
    have h := hd (z e) v ⟨e,rfl⟩ ⟨f,ze.symm⟩ he hf nd
    have eq (j) (hj : z f = j) : p j v ⟨f,hj⟩ = bit v f := by subst j; rfl
    rw [eq _ ze.symm] at h
    exact h
  let H (v : V) (e : E) := if bit v e then z e else k - 1 - z e
  have recover (v : V) (e : E) : rowPair k (H v e) = z e := lowHigh (bd e) (bit v e)
  refine ⟨H,?_,?_,recover⟩
  · intro v e f he hf ne eq
    have zz : z e = z f := (recover v e).symm.trans ((congrArg (rowPair k) eq).trans (recover v f))
    have hdiff := localNe v e f he hf ne zz
    have rr := hr e f ⟨ne,v,he,hf⟩
    have be := bd e
    have bf := bd f
    unfold H at eq
    have ze : z e = min (r e) (k - 1 - r e) := rfl
    have zf : z f = min (r f) (k - 1 - r f) := rfl
    cases i : bit v e <;> cases j : bit v f <;>
      simp [i,j] at eq hdiff <;> omega
  intro e u v he
  have neq := opposite e u v he
  have be := bd e
  have ze : z e = min (r e) (k - 1 - r e) := rfl
  unfold H
  cases i : bit u e <;> cases j : bit v e <;>
    simp [i,j] at neq ⊢ <;> omega

theorem fromRows [Finite E] {r : E → ℕ} {k : ℕ} (nl : ∀ e, ¬ (g e).IsDiag)
    (hr : Proper g r) (bd : ∀ e, r e < k) :
    ∃ h, Distinct g h ∧ Complement g k h := by
  obtain ⟨h,hd,hc,_⟩ := pairRanks nl hr bd
  exact ⟨h,hd,hc⟩

#print axioms pairRanks
#print axioms twoEnds
#print axioms fromRows
end
end LECC.Ranks
