import LECC_BOUNDARY_PRODUCT
import LECC_STAR_PORTS
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Sum
/-!
# Replacing a genuine two-port side while fixing all outside edge colours
The two pin labels are Fin 2. Each parallel edge has its own identity.
-/
namespace LECC.Boundary.Poles
open LECC.General Finset
variable {I E F F' V W W' : Type}
variable {g : E → Sym2 V} {b : I → V} {L : E → Finset ℕ}
variable {h : F → Sym2 W} {d : I → W} {M : F → Finset ℕ}
variable {k : F' → Sym2 W'} {a : I → W'} {N : F' → Finset ℕ}
variable {T : I → Finset ℕ}

/-- The same port list is used on the outside and inside. -/
def Valid (g : E → Sym2 V) (b : I → V) (L : E → Finset ℕ)
    (h : F → Sym2 W) (d : I → W) (M : F → Finset ℕ)
    (T : I → Finset ℕ) (f : (E ⊕ F) ⊕ I → ℕ) : Prop :=
  Proper (sewn g b h d) f ∧ ∀ e, f e ∈ Sum.elim (Sum.elim L M) T e

theorem unsew {f : (E ⊕ F) ⊕ I → ℕ} (ok : Valid g b L h d M T f) :
    Side g b L (f ∘ Sum.inr) (fun e => f (.inl (.inl e))) ∧
    Side h d M (f ∘ Sum.inr) (fun e => f (.inl (.inr e))) ∧
    (∀ i, f (.inr i) ∈ T i) := by
  refine ⟨⟨?_,fun e => ok.2 (.inl (.inl e)),?_,?_⟩,
    ⟨?_,fun e => ok.2 (.inl (.inr e)),?_,?_⟩,fun i => ok.2 (.inr i)⟩
  · rintro e e' ⟨ne,v,hv,hv'⟩
    exact ok.1 _ _ ⟨by simpa using ne, .inl v, Sym2.mem_map.mpr ⟨v,hv,rfl⟩,
      Sym2.mem_map.mpr ⟨v,hv',rfl⟩⟩
  · intro i e inc
    exact ok.1 (.inr i) (.inl (.inl e)) ⟨by simp,.inl (b i),
      Sym2.mem_mk_left _ _,Sym2.mem_map.mpr ⟨_,inc,rfl⟩⟩
  · intro i j ne eq
    exact ok.1 (.inr i) (.inr j) ⟨by simpa using ne,.inl (b i), Sym2.mem_mk_left _ _,
      by rw [eq]; exact Sym2.mem_mk_left _ _⟩
  · rintro e e' ⟨ne,v,hv,hv'⟩
    exact ok.1 _ _ ⟨by simpa using ne, .inr v, Sym2.mem_map.mpr ⟨v,hv,rfl⟩,
      Sym2.mem_map.mpr ⟨v,hv',rfl⟩⟩
  · intro i e inc
    exact ok.1 (.inr i) (.inl (.inr e)) ⟨by simp,.inr (d i),
      Sym2.mem_mk_right _ _,Sym2.mem_map.mpr ⟨_,inc,rfl⟩⟩
  · intro i j ne eq
    exact ok.1 (.inr i) (.inr j) ⟨by simpa using ne,.inr (d i), Sym2.mem_mk_right _ _,
      by rw [eq]; exact Sym2.mem_mk_right _ _⟩

def Refines (h : F → Sym2 W) (d : I → W) (M : F → Finset ℕ)
    (k : F' → Sym2 W') (a : I → W') (N : F' → Finset ℕ)
    (T : I → Finset ℕ) : Prop :=
  ∀ y f, (∀ i, y i ∈ T i) → Side h d M y f → ∃ u, Side k a N y u

theorem install (incl : Refines h d M k a N T) {f : (E ⊕ F) ⊕ I → ℕ}
    (ok : Valid g b L h d M T f) :
    ∃ z, Valid g b L k a N T z ∧
    (∀ e, z (.inl (.inl e)) = f (.inl (.inl e))) ∧
    (∀ i, z (.inr i) = f (.inr i)) := by
  obtain ⟨out,inside,port⟩ := unsew ok
  obtain ⟨u,hu⟩ := incl _ _ port inside
  refine ⟨Sum.elim (Sum.elim (fun e => f (.inl (.inl e))) u) (f ∘ Sum.inr),
    ⟨properSewn _ _ _ _ _ _ out hu,?_⟩,fun _ => rfl, fun _ => rfl⟩
  rintro ((e|e)|i)
  · exact out.listed e
  · exact hu.listed e
  · exact port i

abbrev Port := Fin 2
def pal (x y z : ℕ) : Finset ℕ := {x,y,z}

theorem bundle {i j x y a b c : ℕ} (hi : i ∈ pal a b c) (hj : j ∈ pal a b c)
    (ne : i ≠ j) (xi : x ≠ i) (xj : x ≠ j) (yi : y ≠ i) (yj : y ≠ j)
    (hx : x ∈ pal a b c) (hy : y ∈ pal a b c) : x = y := by
  simp only [pal,mem_insert,mem_singleton] at hi hj hx hy
  grind

def one (_ : Fin 2) : Sym2 (Fin 2) := s(0,1)
def onePal (x y z : ℕ) (_ : Fin 2) := pal x y z

def two : Fin 5 → Sym2 (Fin 4) :=
  ![s(0,1),s(0,1),s(1,2),s(2,3),s(2,3)]
def pinTwo : Port → Fin 4 := ![0,3]
def twoPal (x y z w : ℕ) : Fin 5 → Finset ℕ :=
  ![pal x y z,pal x y z,pal y z w,pal x y w,pal x y w]

def fork : Fin 8 → Sym2 (Fin 6) :=
  ![s(0,2),s(0,4),s(1,3),s(1,5),s(2,3),s(2,3),s(4,5),s(4,5)]
def pinFork : Port → Fin 6 := ![0,1]
def forkPal (x y z w : ℕ) : Fin 8 → Finset ℕ :=
  ![pal x y z,pal x y z,pal x y w,pal x y w,pal y z w,pal y z w,pal x z w,pal x z w]

variable {x y z w : ℕ} {t : Port → ℕ}

theorem one_forbids {f : Fin 2 → ℕ} (a : Side one id (onePal x y z) t f)
    (l : t 0 ∈ pal x y z) (r : t 1 ∈ pal x y z) : t 0 = t 1 :=
  bundle (a.listed 0) (a.listed 1) (a.proper 0 1 ⟨by decide,0,by decide,by decide⟩)
    (a.avoid 0 0 (by decide)) (a.avoid 0 1 (by decide))
    (a.avoid 1 0 (by decide)) (a.avoid 1 1 (by decide)) l r

theorem two_forbids {f : Fin 5 → ℕ} (a : Side two pinTwo (twoPal x y z w) t f)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) :
    ¬ ((t 0 = x ∧ t 1 = x) ∨ (t 0 = x ∧ t 1 = y) ∨ (t 0 = y ∧ t 1 = x)) := by
  have left : t 0 ∈ pal x y z → f 2 ∈ pal x y z → t 0 = f 2 :=
    bundle (a.listed 0) (a.listed 1)
      (a.proper 0 1 ⟨by decide,0,by decide,by decide⟩)
      (a.avoid 0 0 (by decide)) (a.avoid 0 1 (by decide))
      (a.proper 2 0 ⟨by decide,1,by decide,by decide⟩)
      (a.proper 2 1 ⟨by decide,1,by decide,by decide⟩)
  have right : t 1 ∈ pal x y w → f 2 ∈ pal x y w → t 1 = f 2 :=
    bundle (a.listed 3) (a.listed 4)
      (a.proper 3 4 ⟨by decide,3,by decide,by decide⟩)
      (a.avoid 1 3 (by decide)) (a.avoid 1 4 (by decide))
      (a.proper 2 3 ⟨by decide,2,by decide,by decide⟩)
      (a.proper 2 4 ⟨by decide,2,by decide,by decide⟩)
  have mid : f 2 ∈ pal y z w := a.listed 2
  simp only [pal,mem_insert,mem_singleton] at mid left right
  grind

private theorem lane {p q i j r s : ℕ}
    (l : p ∈ pal i j r) (h : q ∈ pal i j s)
    (rs : r ≠ s) (jr : j ≠ r) (js : j ≠ s)
    (lock : p ∈ pal j r s → q ∈ pal j r s → p = q) :
    p = i ∨ q = i ∨ (p = j ∧ q = j) := by
  simp only [pal,mem_insert,mem_singleton] at l h lock
  grind

theorem fork_forbids {f : Fin 8 → ℕ} (a : Side fork pinFork (forkPal x y z w) t f)
    (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) :
    ¬ ((t 0 = x ∧ t 1 = x) ∨ (t 0 = y ∧ t 1 = y)) := by
  have up : f 0 = x ∨ f 2 = x ∨ (f 0 = y ∧ f 2 = y) :=
    lane (a.listed 0) (a.listed 2) zw yz yw (bundle (a.listed 4) (a.listed 5)
      (a.proper 4 5 ⟨by decide,2,by decide,by decide⟩)
      (a.proper 0 4 ⟨by decide,2,by decide,by decide⟩)
      (a.proper 0 5 ⟨by decide,2,by decide,by decide⟩)
      (a.proper 2 4 ⟨by decide,3,by decide,by decide⟩)
      (a.proper 2 5 ⟨by decide,3,by decide,by decide⟩))
  have l : f 1 ∈ pal y x z := by
    have hc : f 1 ∈ pal x y z := a.listed 1
    simpa only [pal,insert_comm] using hc
  have r : f 3 ∈ pal y x w := by
    have hc : f 3 ∈ pal x y w := a.listed 3
    simpa only [pal,insert_comm] using hc
  have dn : f 1 = y ∨ f 3 = y ∨ (f 1 = x ∧ f 3 = x) :=
    lane l r zw xz xw (bundle (a.listed 6) (a.listed 7)
      (a.proper 6 7 ⟨by decide,4,by decide,by decide⟩)
      (a.proper 1 6 ⟨by decide,4,by decide,by decide⟩)
      (a.proper 1 7 ⟨by decide,4,by decide,by decide⟩)
      (a.proper 3 6 ⟨by decide,5,by decide,by decide⟩)
      (a.proper 3 7 ⟨by decide,5,by decide,by decide⟩))
  have l0 := a.avoid 0 0 (by decide)
  have l1 := a.avoid 0 1 (by decide)
  have r0 := a.avoid 1 2 (by decide)
  have r1 := a.avoid 1 3 (by decide)
  have ll := a.proper 0 1 ⟨by decide,0,by decide,by decide⟩
  have rr := a.proper 2 3 ⟨by decide,1,by decide,by decide⟩
  grind

def StdPort {m n : ℕ} (H : Fin m → Sym2 (Fin n)) (d : Port → Fin n)
    (f : Fin m → ℕ) : Prop :=
  (∀ i, ¬(H i).IsDiag) ∧ Proper H f ∧ (∀ i, f i < 3) ∧
  Function.Injective d ∧ (∀ i e, d i ∈ H e → f e ≠ 0)

theorem ordinaryOne : StdPort one id ![1,2] := by
  unfold StdPort Proper Adj Function.Injective
  decide +kernel

theorem ordinaryTwo : StdPort two pinTwo ![1,2,0,1,2] := by
  unfold StdPort Proper Adj Function.Injective
  decide +kernel

theorem ordinaryFork : StdPort fork pinFork ![1,2,1,2,0,2,0,1] := by
  unfold StdPort Proper Adj Function.Injective
  decide +kernel

theorem size (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (pal x y z).card = 3 := by simp [pal,xy,xz,yz]

variable {orig : F' → Sym2 W'} {target : Port → W'} {lists : F' → Finset ℕ}
  {portL : Port → Finset ℕ}

/-- Statements about any attempted pair that does not extend. Each of the three
forms includes any subset of the forbidden positions. -/
def Bad (orig : F' → Sym2 W') (target : Port → W') (lists : F' → Finset ℕ)
    (portL : Port → Finset ℕ) (t : Port → ℕ) :=
  (∀ i, t i ∈ portL i) ∧ ¬ ∃ f, Side orig target lists t f

inductive Cover (orig : F' → Sym2 W') (target : Port → W') (lists : F' → Finset ℕ)
    (portL : Port → Finset ℕ) : ℕ → Prop
  | plain (x y z : ℕ) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
      (ban : ∀ t, Bad orig target lists portL t →
        t 0 ∈ pal x y z ∧ t 1 ∈ pal x y z ∧ t 0 ≠ t 1) :
      Cover orig target lists portL 2
  | serial (x y : ℕ) (xy : x ≠ y)
      (ban : ∀ t, Bad orig target lists portL t →
        (t 0 = x ∧ t 1 = x) ∨ (t 0 = x ∧ t 1 = y) ∨ (t 0 = y ∧ t 1 = x)) :
      Cover orig target lists portL 5
  | diagonal (x y : ℕ) (xy : x ≠ y)
      (ban : ∀ t, Bad orig target lists portL t →
        (t 0 = x ∧ t 1 = x) ∨ (t 0 = y ∧ t 1 = y)) :
      Cover orig target lists portL 8

private theorem fresh (x y : ℕ) :
    ∃ z w : ℕ, x ≠ z ∧ y ≠ z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w := by
  exact ⟨x+y+1,x+y+2,by omega⟩

/-- Explicit edge cost. No assumptions on the outside, no recolouring of a port. -/
theorem chooseSmall {m : ℕ} (cov : Cover orig target lists portL m) :
    ∃ (n : ℕ) (G : Fin m → Sym2 (Fin n)) (pin : Port → Fin n)
      (B : Fin m → Finset ℕ) (row : Fin m → ℕ),
      StdPort G pin row ∧ (∀ i, (B i).card = 3) ∧
      Refines G pin B orig target lists portL := by
  cases cov with
  | plain x y z xy xz yz ban =>
    refine ⟨2,one,id,onePal x y z,_,ordinaryOne,fun _ => size xy xz yz,?_⟩
    intro t f ht hf
    by_contra hn
    obtain ⟨left,right,ne⟩ := ban t ⟨ht,hn⟩
    exact ne (one_forbids hf left right)
  | serial x y xy ban =>
    obtain ⟨z,w,xz,yz,xw,yw,zw⟩ := fresh x y
    refine ⟨4,two,pinTwo,twoPal x y z w,_,ordinaryTwo,?_,?_⟩
    · intro i
      fin_cases i
      all_goals first | exact size xy xz yz | exact size xy xw yw | exact size yz yw zw
    intro t f ht hf
    by_contra hn
    exact two_forbids hf xy xz xw yz yw (ban t ⟨ht,hn⟩)
  | diagonal x y xy ban =>
    obtain ⟨z,w,xz,yz,xw,yw,zw⟩ := fresh x y
    refine ⟨6,fork,pinFork,forkPal x y z w,_,ordinaryFork,?_,?_⟩
    · intro i
      fin_cases i
      all_goals first | exact size xy xz yz | exact size xy xw yw | exact size yz yw zw |
        exact size xz xw zw
    intro t f ht hf
    by_contra hn
    exact fork_forbids hf xz xw yz yw zw (ban t ⟨ht,hn⟩)

private def exch (r i : ℕ) := if i = 0 then r else if i = r then 0 else i

private theorem exch_back (r i : ℕ) : exch r (exch r i) = i := by
  unfold exch
  split_ifs <;> omega

theorem sameRow {m n : ℕ} {G : Fin m → Sym2 (Fin n)}
    {pin : Port → Fin n} {row : Fin m → ℕ} (s : StdPort G pin row)
    {p : Port → ℕ} (lt : ∀ i, p i < 3) (eq : p 0 = p 1) :
    ∃ f, Side G pin (fun _ => range 3) p f := by
  obtain ⟨_,reg,bd,ip,free⟩ := s
  refine ⟨fun i => exch (p 0) (row i),?_,?_,?_,?_⟩
  · intro i j adj same
    have e := congrArg (exch (p 0)) same
    rw [exch_back,exch_back] at e
    exact reg i j adj e
  · intro e
    apply mem_range.mpr
    have := lt 0
    have := bd e
    unfold exch
    split_ifs <;> omega
  · intro i e mem
    have h : p i = p 0 := by fin_cases i <;> first | exact eq.symm | rfl
    have ne := free i e mem
    rw [h]
    unfold exch
    split_ifs <;> omega
  · exact fun i j ne same => (ne (ip same)).elim

variable {outer : Port → V}

/-- A strict reduction for the ordinary-witness version of LECC.
All old exterior edges and the two port identities are left in place. -/
theorem strict [Fintype E] [Fintype F'] {m : ℕ}
    (smaller : LECC.Ports.Smaller 3 (Fintype.card ((E ⊕ F') ⊕ Port)))
    (nl : ∀ e, ¬(g e).IsDiag)
    (cov : Cover orig target lists portL m) (save : m < Fintype.card F')
    (s : (E ⊕ F') ⊕ Port → ℕ) (proper : Proper (sewn g outer orig target) s)
    (bd : ∀ i, s i < 3) (eq : s (.inr 0) = s (.inr 1))
    (large : ∀ e, 3 ≤ (L e).card) (ports : ∀ i, 3 ≤ (portL i).card) :
    ∃ f, Valid g outer L orig target lists portL f := by
  have hs : Valid g outer (fun _ => range 3) orig target (fun _ => range 3)
      (fun _ => range 3) s := by
    refine ⟨proper,?_⟩
    rintro ((e|e)|i)
    · exact mem_range.mpr (bd _)
    · exact mem_range.mpr (bd _)
    · exact mem_range.mpr (bd _)
  have left := (unsew hs).1
  obtain ⟨n,G,pin,B,row,ordinary,sizeB,incl⟩ := chooseSmall cov
  obtain ⟨r,hr⟩ := sameRow ordinary (p := s ∘ Sum.inr) (fun i => bd _) eq
  have ok := properSewn _ _ _ _ _ _ left hr
  have size : Fintype.card ((E ⊕ Fin m) ⊕ Port) < Fintype.card ((E ⊕ F') ⊕ Port) := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have loopfree : ∀ e, ¬(sewn g outer G pin e).IsDiag := by
    rintro ((e|e)|i)
    · exact fun h => nl e ((Sym2.isDiag_map Sum.inl_injective).mp h)
    · exact fun h => ordinary.1 e ((Sym2.isDiag_map Sum.inr_injective).mp h)
    · simp [sewn]
  have bound : ∀ i, (Sum.elim (Sum.elim (fun e => s (.inl (.inl e))) r)
      (s ∘ Sum.inr) : (E ⊕ Fin m) ⊕ Port → ℕ) i < 3 := by
    rintro ((e|e)|i)
    · exact bd _
    · exact mem_range.mp (hr.listed e)
    · exact bd _
  have listsOK : ∀ i, 3 ≤ (Sum.elim (Sum.elim L B) portL i).card := by
    rintro ((e|e)|i)
    · exact large e
    · exact le_of_eq (sizeB e).symm
    · exact ports i
  obtain ⟨f,pf,lf⟩ := smaller _ _ size _ loopfree _ ok bound _ listsOK
  obtain ⟨z,hz,_,_⟩ := install (g := g) (b := outer) (L := L) incl (f := f) ⟨pf,lf⟩
  exact ⟨z,hz⟩

#print axioms unsew
#print axioms install
#print axioms bundle
#print axioms one_forbids
#print axioms two_forbids
#print axioms fork_forbids
#print axioms ordinaryOne
#print axioms ordinaryTwo
#print axioms ordinaryFork
#print axioms size
#print axioms chooseSmall
#print axioms sameRow
#print axioms strict
end LECC.Boundary.Poles
