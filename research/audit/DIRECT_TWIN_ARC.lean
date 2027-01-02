import DIRECT_TWIN_JOIN
import LECC_DIRECT_ARC

/-!
Offline tables, no kernel orientation, equality conflicts only.
Search 2027-01-01: arXiv both spellings, paths and cycles, Palomar 4901,
GitHub, Goldbach OneHoleTransfer and Galvin local lists. No verified general
proof located. A layout and sequence certificates are explicit hypotheses.
-/
namespace LECC.TwinArc
open General Arc TwinJoin
open scoped Classical

def atN {α : Type} (a : α) : List α → ℕ → α
  | _, 0 => a
  | [], _+1 => a
  | b::w, i+1 => atN b w i

theorem trace (T : Tables) (a : ℕ) (w : List ℕ) (h : valid a T w)
    (A : List ℕ) (ha : a ∈ A) :
    (∀ i ≤ T.length, atN a w i ∈ atN A T i) ∧
    (∀ i < T.length, atN a w i ≠ atN a w (i+1)) ∧
    atN a w T.length = w.getLastD a := by
  induction T generalizing a A w with
  | nil =>
    cases w with
    | nil => simp [atN,List.getLastD,ha]
    | cons => simp [valid] at h
  | cons S T ih =>
    cases w with
    | nil => simp [valid] at h
    | cons b w =>
      simp only [valid] at h
      obtain ⟨fit,ne,last⟩ := ih b w h.2.2 S h.1
      refine ⟨?_,?_,?_⟩
      · rintro (_|i) le
        · exact ha
        exact fit i (Nat.le_of_succ_le_succ le)
      · rintro (_|i) le
        · simpa only [atN] using h.2.1.symm
        exact ne i (Nat.lt_of_succ_lt_succ le)
      simpa only [List.length_cons,atN,List.getLastD_cons] using last

structure Block where
  A : List ℕ
  T : Tables
  ring : Prop

def Cert (B : Block) := ∃ a ∈ B.A, ∃ w, valid a B.T w ∧
  (B.ring → w.getLastD a ≠ a)

def Pass (B : Block) := if B.ring then B.A.any (fun a => possible a B.T) = true
  else ∃ z, z ∈ reach B.A B.T

theorem cert (B : Block) (h : Pass B) : Cert B := by
  unfold Pass at h
  split at h
  · obtain ⟨a,m,w,v,ne⟩ := (cycleExact _ _).mp h
    exact ⟨a,m,w,v,fun _ => ne⟩
  next no =>
    obtain ⟨a,m,w,v⟩ := (exactPath _ _).mp h
    exact ⟨a,m,w,v,fun r => (no r).elim⟩

def Next (B : Block) (i j : ℕ) := j = i+1 ∨ (B.ring ∧ i = B.T.length ∧ j = 0)

theorem read (B : Block) (h : Cert B) :
    ∃ f : ℕ → ℕ, (∀ i ≤ B.T.length, f i ∈ atN B.A B.T i) ∧
      ∀ i j, j ≤ B.T.length → Next B i j → f i ≠ f j := by
  obtain ⟨a,m,w,v,endp⟩ := h
  obtain ⟨fit,ne,last⟩ := trace _ _ _ v _ m
  refine ⟨_,fit,?_⟩
  intro i j le adj
  rcases adj with rfl|⟨r,rfl,rfl⟩
  · exact ne i le
  rw [last,atN]
  exact endp r

variable {V E I : Type} {g : E → Sym2 V} {L : E → Finset ℕ} {P : E → Prop}
    {c : E → ℕ} {B : I → Block}

structure Layout (g : E → Sym2 V) (L : E → Finset ℕ) (P : E → Prop)
    (c : E → ℕ) (B : I → Block) where
  part : {e // ¬ P e} → I
  pos : {e // ¬ P e} → ℕ
  bound : ∀ e, pos e ≤ (B (part e)).T.length
  lists : ∀ e a, a ∈ atN (B (part e)).A (B (part e)).T (pos e) →
    a ∈ residual g L P c e.val
  order : ∀ e f, Adj g e.val f.val → part e = part f ∧
    (Next (B (part e)) (pos e) (pos f) ∨ Next (B (part e)) (pos f) (pos e))

theorem tail (l : Layout g L P c B) (h : ∀ i, Cert (B i)) :
    ∃ d, TailOK g L P c d := by
  choose F fit ne using fun i => read _ (h i)
  refine ⟨fun e => F (l.part e) (l.pos e),?_,fun e => l.lists e _ (fit _ _ (l.bound e))⟩
  intro e f a
  obtain ⟨eq,adj⟩ := l.order e f ((tailAdj g P e f).mp a)
  have bf := l.bound f
  change F (l.part e) (l.pos e) ≠ F (l.part f) (l.pos f)
  rw [← eq] at bf ⊢
  rcases adj with left|right
  · exact ne _ _ _ bf left
  exact (ne _ _ _ (l.bound e) right).symm

theorem finish (l : Layout g L P c B) (hp : PrefixOK g L P c)
    (h : ∀ i, Pass (B i)) : ∃ w, Proper g w ∧ ∀ e, w e ∈ L e :=
  complete g L P c hp (tail l fun i => cert _ (h i))

#print axioms trace
#print axioms tail
#print axioms finish
end LECC.TwinArc
