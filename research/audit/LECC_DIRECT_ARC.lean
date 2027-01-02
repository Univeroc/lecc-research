import Std
namespace LECC.Arc
abbrev Tables := List (List Nat)

def valid : Nat → Tables → List Nat → Prop
  | _, [], [] => True
  | a, S::T, b::w => b ∈ S ∧ b ≠ a ∧ valid b T w
  | _, _, _ => False

def step (A S : List Nat) := S.filter fun b => A.any fun a => a != b

theorem memStep (A S : List Nat) (b : Nat) :
    b ∈ step A S ↔ b ∈ S ∧ ∃ a ∈ A, a ≠ b := by
  simp [step]

def reach (A : List Nat) : Tables → List Nat
  | [] => A
  | S::T => reach (step A S) T

theorem exactPath (T : Tables) (A : List Nat) :
    (∃ z, z ∈ reach A T) ↔ ∃ a ∈ A, ∃ w, valid a T w := by
  induction T generalizing A with
  | nil =>
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,ha,[],by simp [valid]⟩
    · rintro ⟨a,ha,_⟩
      exact ⟨a,ha⟩
  | cons S T ih =>
    rw [reach, ih]
    constructor
    · rintro ⟨b,hb,w,hw⟩
      obtain ⟨hs,a,ha,h⟩ := (memStep A S b).mp hb
      exact ⟨a,ha,b::w,hs,Ne.symm h,hw⟩
    · rintro ⟨a,ha,w,hw⟩
      cases w with
      | nil => simp [valid] at hw
      | cons b w =>
        simp only [valid] at hw
        exact ⟨b,(memStep A S b).mpr ⟨hw.1,a,ha,Ne.symm hw.2.1⟩,w,hw.2.2⟩
#print axioms exactPath
end LECC.Arc
namespace LECC.Arc

def pick (A : List Nat) (h : ∃ a, a ∈ A) : {a // a ∈ A} :=
  match A with
  | [] => False.elim (by simp at h)
  | a::_ => ⟨a, by simp⟩

def build (A : List Nat) (T : Tables) (h : ∃ z, z ∈ reach A T) :
    {p : Nat × List Nat // p.1 ∈ A ∧ valid p.1 T p.2} :=
  match T with
  | [] =>
    let a := pick A h
    ⟨(a.val, []), a.property, by simp [valid]⟩
  | S::U =>
    let p := build (step A S) U h
    let b := p.val.1
    have hb := (memStep A S b).mp p.property.1
    let D := A.filter fun a => a != b
    have hd : ∃ a, a ∈ D := by
      simpa [D] using hb.2
    let a := pick D hd
    have ha : a.val ∈ A ∧ a.val ≠ b := by
      simpa [D] using a.property
    ⟨(a.val,b::p.val.2),ha.1,hb.1,Ne.symm ha.2,p.property.2⟩

#print axioms build
#eval (build [1] [[1,2],[2,3],[1,3]] ⟨1,by decide⟩).val
end LECC.Arc

namespace LECC.Arc
def solve (A : List Nat) (T : Tables) :
    {p : Nat × List Nat // p.1 ∈ A ∧ valid p.1 T p.2} ⊕
    PLift (¬ ∃ a ∈ A, ∃ w, valid a T w) :=
  if h : reach A T = [] then
    .inr ⟨by
      intro hw
      have he := (exactPath T A).mpr hw
      simp [h] at he⟩
  else
    .inl (build A T (by
      cases e : reach A T with
      | nil => exact False.elim (h e)
      | cons a l => exact ⟨a,by simp⟩))
#print axioms solve
def run (A : List Nat) (T : Tables) : Option (Nat × List Nat) :=
  match solve A T with
  | .inl p => some p.val
  | .inr _ => none
#eval run [1] [[1,2],[2,3],[3]]
#eval run [1] [[1,2],[2,3],[1,3]]
end LECC.Arc
namespace LECC.Arc
def closed (a : Nat) (T : Tables) (w : List Nat) :=
  valid a T w ∧ w.getLastD a ≠ a

theorem closeSpec (a b : Nat) (T : Tables) (w : List Nat) :
    valid b (T ++ [[a]]) (w ++ [a]) ↔ valid b T w ∧ w.getLastD b ≠ a := by
  induction T generalizing b w with
  | nil =>
    cases w with
    | nil => simp [valid, List.getLastD, ne_comm]
    | cons c w =>
      cases w <;> simp [valid]
  | cons S T ih =>
    cases w with
    | nil => cases T <;> simp [valid]
    | cons c w =>
      simp only [List.cons_append,valid,ih]
      have h : (c::w).getLastD b = w.getLastD c := by
        cases w <;> rfl
      rw [h]
      simp [and_assoc]

theorem splitLast (a b : Nat) (T : Tables) (w : List Nat)
    (h : valid b (T ++ [[a]]) w) : ∃ u, w = u ++ [a] := by
  induction T generalizing b w with
  | nil =>
    cases w with
    | nil => simp [valid] at h
    | cons c w =>
      cases w <;> simp [valid] at h
      exact ⟨[], by simp [h.1]⟩
  | cons S T ih =>
    cases w with
    | nil => simp [valid] at h
    | cons c w =>
      simp only [List.cons_append,valid] at h
      obtain ⟨u,rfl⟩ := ih c w h.2.2
      exact ⟨c::u,rfl⟩
#print axioms closeSpec
#print axioms splitLast
end LECC.Arc
namespace LECC.Arc
def possible (a : Nat) (T : Tables) := reach [a] (T ++ [[a]]) != []

theorem possible_iff (a : Nat) (T : Tables) :
    possible a T = true ↔ ∃ w, closed a T w := by
  simp only [possible, bne_iff_ne]
  constructor
  · intro h
    have he : ∃ z, z ∈ reach [a] (T ++ [[a]]) := by
      cases e : reach [a] (T ++ [[a]]) with
      | nil => exact False.elim (h e)
      | cons x xs => exact ⟨x,by simp⟩
    obtain ⟨b,hb,w,hw⟩ := (exactPath _ _).mp he
    simp only [List.mem_singleton] at hb
    subst b
    obtain ⟨u,rfl⟩ := splitLast a a T w hw
    exact ⟨u,(closeSpec a a T u).mp hw⟩
  · rintro ⟨w,hw⟩ h
    have he := (exactPath (T ++ [[a]]) [a]).mpr
      ⟨a,by simp,w ++ [a],(closeSpec a a T w).mpr hw⟩
    simp [h] at he

theorem cycleExact (A : List Nat) (T : Tables) :
    A.any (fun a => possible a T) = true ↔ ∃ a ∈ A, ∃ w, closed a T w := by
  simp [possible_iff]
#print axioms cycleExact
#eval [0,1].any (fun a => possible a [[0,1],[0,1]])
#eval [0,1].any (fun a => possible a [[0,1],[0,1],[0,1]])
end LECC.Arc
namespace LECC.Arc
def cycleBuild (A : List Nat) (T : Tables)
    (h : A.any (fun a => possible a T) = true) :
    {p : Nat × List Nat // p.1 ∈ A ∧ closed p.1 T p.2} :=
  let B := A.filter (fun a => possible a T)
  have hb : ∃ b, b ∈ B := by
    simpa [B] using h
  let a := pick B hb
  have ha := List.mem_filter.mp a.property
  have he : ∃ z, z ∈ reach [a.val] (T ++ [[a.val]]) := by
    have hn := ha.2
    simp only [possible,bne_iff_ne] at hn
    cases e : reach [a.val] (T ++ [[a.val]]) with
    | nil => exact False.elim (hn e)
    | cons x xs => exact ⟨x,by simp⟩
  let p := build [a.val] (T ++ [[a.val]]) he
  ⟨(a.val,p.val.2.dropLast),ha.1,by
    have hp := p.property.2
    rw [List.mem_singleton.mp p.property.1] at hp
    obtain ⟨u,hu⟩ := splitLast _ _ _ _ hp
    rw [hu] at hp
    change closed a.val T p.val.2.dropLast
    have hd : ∀ l : List Nat, (l ++ [a.val]).dropLast = l := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys => exact congrArg (List.cons x) ih
    rw [hu,hd]
    exact (closeSpec _ _ _ _).mp hp⟩
#print axioms cycleBuild
#eval (cycleBuild [0,1] [[0,1],[0,1],[0,1]] (by decide)).val
end LECC.Arc

namespace LECC.Arc
def Wide (S : List Nat) : Prop := ∀ a : Nat, ∃ b ∈ S, b ≠ a

theorem stepWide {A : List Nat} (ha : Wide A) (B : List Nat) :
    ∀ b ∈ B, b ∈ step A B := by
  intro b hb
  exact (memStep A B b).mpr ⟨hb, ha b⟩

theorem reachWide (T : Tables) (A : List Nat) (ha : Wide A)
    (ht : ∀ S ∈ T, Wide S) : Wide (reach A T) := by
  induction T generalizing A with
  | nil => exact ha
  | cons B T ih =>
    apply ih (step A B)
    · intro a
      obtain ⟨b,hb,h⟩ := ht B (by simp) a
      exact ⟨b,stepWide ha B b hb,h⟩
    · exact fun S hs => ht S (List.mem_cons_of_mem _ hs)

theorem continueWide (T : Tables) (A : List Nat) (ha : ∃ a, a ∈ A)
    (ht : ∀ S ∈ T, Wide S) : ∃ b, b ∈ reach A T := by
  induction T generalizing A with
  | nil => exact ha
  | cons B T ih =>
    obtain ⟨a,h⟩ := ha
    obtain ⟨b,hb,hn⟩ := ht B (by simp) a
    exact ih (step A B) ⟨b,(memStep A B b).mpr ⟨hb,a,h,Ne.symm hn⟩⟩
      (fun S hs => ht S (List.mem_cons_of_mem _ hs))

theorem reachCat (T U : Tables) (A : List Nat) :
    reach A (T ++ U) = reach (reach A T) U := by
  induction T generalizing A with
  | nil => rfl
  | cons B T ih => exact ih (step A B)

def oneThin (A B : List Nat) (T U : Tables) (ha : Wide A)
    (ht : ∀ S ∈ T, Wide S) (hb : ∃ b, b ∈ B) (hu : ∀ S ∈ U, Wide S) :
    {p : Nat × List Nat // p.1 ∈ A ∧ valid p.1 (T ++ B::U) p.2} :=
  build A (T ++ B::U) (by
    rw [reachCat,reach]
    obtain ⟨b,h⟩ := hb
    exact continueWide U _ ⟨b,stepWide (reachWide T A ha ht) B b h⟩ hu)
#print axioms oneThin
#print axioms continueWide
end LECC.Arc
namespace LECC.Arc
def Spare (B : List Nat) := ∀ a b : Nat, ∃ c ∈ B, c ≠ a ∧ c ≠ b

def cycleSpare (A B : List Nat) (T U : Tables) (ha : ∃ a, a ∈ A)
    (ht : ∀ S ∈ T, Wide S) (hb : Spare B) (hu : ∀ S ∈ U, Wide S) :
    {p : Nat × List Nat // p.1 ∈ A ∧ closed p.1 (T ++ B::U) p.2} :=
  cycleBuild A (T ++ B::U) (by
    obtain ⟨a,ha'⟩ := ha
    apply List.any_eq_true.mpr
    refine ⟨a,ha',?_⟩
    simp only [possible,bne_iff_ne]
    rw [reachCat,reachCat,reach]
    obtain ⟨b,hb'⟩ := continueWide T [a] ⟨a,by simp⟩ ht
    have hw : Wide (step (reach [a] T) B) := by
      intro x
      obtain ⟨c,hc,hcb,hcx⟩ := hb b x
      exact ⟨c,(memStep _ _ _).mpr ⟨hc,b,hb',Ne.symm hcb⟩,hcx⟩
    have h := stepWide (reachWide U _ hw hu) [a] a (by simp)
    intro he
    simp only [reach] at he
    simp [he] at h)
#print axioms cycleSpare
end LECC.Arc
namespace LECC.Arc
theorem spread {A S : List Nat} {a : Nat} (ha : a ∈ A)
    (hs : Wide S) (hn : a ∉ S) : Wide (step A S) := by
  intro x
  obtain ⟨b,hb,h⟩ := hs x
  exact ⟨b,(memStep _ _ _).mpr ⟨hb,a,ha,fun e => hn (e.symm ▸ hb)⟩,h⟩

theorem pairReach (T : Tables) (A B : List Nat) (a b : Nat)
    (ha : a ∈ A) (hb : b ∈ B) (hne : a ≠ b) (ht : ∀ S ∈ T, Wide S) :
    Wide (reach A T) ∨ Wide (reach B T) ∨
    (if T.length % 2 = 0 then a ∈ reach A T ∧ b ∈ reach B T
     else b ∈ reach A T ∧ a ∈ reach B T) := by
  induction T generalizing A B a b with
  | nil => exact Or.inr (Or.inr (by simp [reach,ha,hb]))
  | cons S T ih =>
    have hs := ht S (by simp)
    have hu : ∀ U ∈ T, Wide U := fun U h => ht U (by simp [h])
    by_cases h : a ∈ S
    · by_cases g : b ∈ S
      · have r := ih (step A S) (step B S) b a
          ((memStep _ _ _).mpr ⟨g,a,ha,hne⟩)
          ((memStep _ _ _).mpr ⟨h,b,hb,Ne.symm hne⟩) (Ne.symm hne) hu
        simp only [reach,List.length_cons]
        rcases r with r|r|r
        · exact .inl r
        · exact .inr (.inl r)
        · right; right
          split <;> split at r <;> first | assumption | omega
      · exact .inr (.inl (reachWide T _ (spread hb hs g) hu))
    · exact .inl (reachWide T _ (spread ha hs h) hu)
#print axioms pairReach
end LECC.Arc
namespace LECC.Arc
theorem canClose (a : Nat) (T : Tables) (h : ∃ b ∈ reach [a] T, b ≠ a) :
    possible a T = true := by
  simp only [possible,bne_iff_ne,reachCat,reach]
  have hm := (memStep (reach [a] T) [a] a).mpr ⟨by simp,h⟩
  intro he
  simp [he] at hm

def evenBuild (A : List Nat) (T : Tables) (ha : Wide A)
    (ht : ∀ S ∈ T, Wide S) (he : T.length % 2 = 1) :
    {p : Nat × List Nat // p.1 ∈ A ∧ closed p.1 T p.2} :=
  cycleBuild A T (by
    obtain ⟨a,h,_⟩ := ha 0
    obtain ⟨b,g,n⟩ := ha a
    apply List.any_eq_true.mpr
    have r := pairReach T [a] [b] a b (by simp) (by simp) (Ne.symm n) ht
    simp only [he,show ¬(1:Nat) = 0 by decide,ite_false] at r
    rcases r with r|r|r
    · exact ⟨a,h,canClose a T (r a)⟩
    · exact ⟨b,g,canClose b T (r b)⟩
    · exact ⟨a,h,canClose a T ⟨b,r.1,n⟩⟩)
#print axioms evenBuild
end LECC.Arc

