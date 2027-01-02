import LECC_U3_DIFF_LAYERS

/-!
# Completing the ordinary labels after the two matchings
-/
noncomputable section
namespace U3DiffPrivate

open Finset U3DiffOverlap.Columns
open scoped Classical

variable {n d : ℕ} {P : Row n → Finset (Col n)} {R : Finset (Row n)}
  {q b : Row n} {c z : Col n} {S : Finset (Col n)} {m f : Row n → Col n}

theorem make_top (left : ∀ r, (P r).card = d)
    (inj : Function.Injective m) (inside : ∀ r, m r ∈ P r)
    (right : ∀ i, (occ (fun r => (P r).erase (m r)) i).card ≤ d-1) :
    ∃ u, Numbering P d u ∧ (∀ r, u (r,m r) = d) ∧
      ∀ e : Cell n, e.2 ∈ P e.1 → e.2 ≠ m e.1 → u e < d := by
  let Q := fun r => (P r).erase (m r)
  have size (r) : (Q r).card = d-1 := by
    unfold Q
    rw [card_erase_of_mem (inside r),left]
  obtain ⟨v,good⟩ := number size right
  let u (e : Cell n) := if e.2 = m e.1 then d else v e
  have pos (e : Cell n) : 0 < d := by rw [← left e.1]; exact card_pos.mpr ⟨_,inside _⟩
  have below (e : Cell n) (he : e.2 ∈ P e.1) (ne : e.2 ≠ m e.1) : v e < d := by
    have h := good.hi e (mem_erase.mpr ⟨ne,he⟩)
    have l := pos e
    omega
  refine ⟨u,⟨?_,?_,?_⟩,fun r => ite_eq_left rfl,?_⟩
  · intro e he
    unfold u
    split
    · exact pos e
    next ne => exact good.lo _ (mem_erase.mpr ⟨ne,he⟩)
  · intro e he
    unfold u
    split
    · exact le_rfl
    next ne => exact (below _ he ne).le
  · intro e me t mt meet eq
    unfold u at eq
    split at eq <;> split at eq
    next a b =>
      have row : e.1 = t.1 :=
        meet.elim id (fun col => inj (a.symm.trans (col.trans b)))
      exact Prod.ext row (a.trans ((congrArg m row).trans b.symm))
    next _ b => exact ((below _ mt b).ne eq.symm).elim
    next a _ => exact ((below _ me a).ne eq).elim
    next a b =>
      exact good.apart _ (mem_erase.mpr ⟨a,me⟩) _ (mem_erase.mpr ⟨b,mt⟩) meet eq
  intro e me ne
  rw [show u e = v e from ite_eq_right ne]
  exact below _ me ne

def strip (P : Row n → Finset (Col n)) (R : Finset (Row n))
    (f : Row n → Col n) (r : Row n) := if r ∈ R then P r else (P r).erase (f r)

theorem in_strip {r : Row n} {i : Col n} :
    i ∈ strip P R f r ↔ i ∈ P r ∧ (r ∉ R → i ≠ f r) := by
  unfold strip
  by_cases yes : r ∈ R <;> simp [yes,and_comm]

namespace Shape

variable (s : Shape P R q b c S)
include s

theorem strip_size (fit : ∀ r ∉ R, f r ∈ P r) (r : Row n) :
    (strip P R f r).card = n-1 := by
  unfold strip
  split
  next m => exact s.narrow _ m
  next m => rw [card_erase_of_mem (fit _ m),s.wide _ m]

theorem strip_bound (cover : ∀ i ∉ S, ∃ r ∉ R, f r = i) (i : Col n) :
    (occ (strip P R f) i).card ≤ n-1 := by
  by_cases sp : i ∈ S
  · have sub : occ (strip P R f) i ⊆ occ P i := fun _ m =>
      mem_occ.mpr (in_strip.mp (mem_occ.mp m)).1
    exact (card_le_card sub).trans ((s.thin _ sp).trans (by omega))
  obtain ⟨r,m,eq⟩ := cover i sp
  have sub : occ (strip P R f) i ⊂ univ := by
    refine ⟨subset_univ _,?_⟩
    intro rev
    exact (in_strip.mp (mem_occ.mp (rev (mem_univ r)))).2 m eq.symm
  have lt := card_lt_card sub
  rw [card_univ,Fintype.card_fin] at lt
  omega

theorem both_bound (cover : ∀ i ∉ S, ∃ r ∉ R, f r = i)
    (inside : ∀ r, m r ∈ strip P R f r) (full : ∀ i ∉ S, ∃ r, m r = i)
    (i : Col n) :
    (occ (fun r => (strip P R f r).erase (m r)) i).card ≤ (n-1)-1 := by
  let X := fun r => (strip P R f r).erase (m r)
  have sub : occ X i ⊆ occ (strip P R f) i :=
    by
      intro r hr
      have he : i ∈ (strip P R f r).erase (m r) := (mem_occ (P := X)).mp hr
      exact (mem_occ (P := strip P R f)).mpr (mem_erase.mp he).2
  by_cases sp : i ∈ S
  · have small : occ (strip P R f) i ⊆ occ P i :=
      fun _ h => mem_occ.mpr (in_strip.mp (mem_occ.mp h)).1
    apply (card_le_card (sub.trans small)).trans
    exact (s.thin _ sp).trans (by omega)
  obtain ⟨r,eq⟩ := full i sp
  have strict : occ X i ⊂ occ (strip P R f) i := by
    refine ⟨sub,?_⟩
    intro rev
    have h : i ∈ strip P R f r := eq ▸ inside r
    have he : i ∈ (strip P R f r).erase (m r) :=
      (mem_occ (P := X)).mp (rev ((mem_occ (P := strip P R f)).mpr h))
    exact (mem_erase.mp he).1 eq.symm
  have lt := (card_lt_card strict).trans_le (s.strip_bound cover i)
  change (occ X i).card ≤ _
  omega


theorem lift {v : Cell n → ℕ} (inj : Set.InjOn f ↑(Rᶜ))
    (num : Numbering (strip P R f) (n-1) v) :
    ∃ u, Plan P q c u (floor R) ∧ ∀ e : Cell n, e.2 ∈ strip P R f e.1 → u e = v e + 1 := by
  let A (e : Cell n) := e.1 ∉ R ∧ e.2 = f e.1
  let u (e : Cell n) := if A e then 1 else v e + 1
  have hn := s.low_n
  have off (e : Cell n) (me : e.2 ∈ P e.1) (no : ¬ A e) : e.2 ∈ strip P R f e.1 :=
    in_strip.mpr ⟨me,fun h eq => no ⟨h,eq⟩⟩
  refine ⟨u,⟨s.gap,⟨?_,?_,?_⟩,?_,?_⟩,?_⟩
  · intro e _
    unfold u
    split <;> omega
  · intro e me
    unfold u
    split
    · omega
    next no =>
      have le := num.hi _ (off _ me no)
      omega
  · intro e me t mt meet eq
    unfold u at eq
    split at eq <;> split at eq
    next a b =>
      have row : e.1 = t.1 := meet.elim id (fun col =>
        inj (mem_compl.mpr a.1) (mem_compl.mpr b.1) (a.2.symm.trans (col.trans b.2)))
      exact Prod.ext row (a.2.trans ((congrArg f row).trans b.2.symm))
    next _ b =>
      have le := num.lo _ (off _ mt b)
      omega
    next a _ =>
      have le := num.lo _ (off _ me a)
      omega
    next a b =>
      exact num.apart _ (off _ me a) _ (off _ mt b) meet (Nat.succ.inj eq)
  · intro e me
    unfold u floor
    by_cases yes : A e
    · rw [ite_eq_left yes,ite_eq_right yes.1]
    rw [ite_eq_right yes]
    have le := num.lo _ (off _ me yes)
    split <;> omega
  · intro r
    unfold floor
    split <;> omega
  intro e me
  exact ite_eq_right (fun h => (in_strip.mp me).2 h.1 h.2)

theorem single (out : z ∉ S) :
    ∃ u, Plan P q c u (floor R) ∧ u (b,z) = n := by
  let a (r : Row n) := if r = b then z else c
  have aq : a q ∈ S := by simpa [a,s.diff.symm] using s.cs
  obtain ⟨f,fi,good,cover⟩ := s.first a (.inr aq)
  have m : z ∈ strip P R f b := by
    refine in_strip.mpr ⟨s.outside _ (.inr (.inr rfl)) _ out,fun _ => ?_⟩
    simpa [a,ne_comm] using (good b s.br).2
  obtain ⟨v,num,top⟩ := number_top (s.strip_size (fun r mr => (good r mr).1))
    (s.strip_bound cover) (b,z) m
  obtain ⟨u,plan,same⟩ := s.lift fi num
  refine ⟨u,plan,?_⟩
  rw [same _ m,top]
  have hn := s.low_n
  omega

theorem double (out : z ∉ S) :
    ∃ u, Plan P q c u (floor R) ∧ u (b,c) = n ∧ u (q,z) = n := by
  obtain ⟨m,mi,good,bc,qz,full⟩ := s.top out
  obtain ⟨f,fi,fit,cover⟩ := s.first m (.inl (bc.symm ▸ s.cs))
  have inside (r) : m r ∈ strip P R f r :=
    in_strip.mpr ⟨good _,fun h => (fit _ h).2.symm⟩
  obtain ⟨v,num,top,_⟩ := make_top (s.strip_size (fun r mr => (fit r mr).1))
    mi inside (s.both_bound cover inside full)
  obtain ⟨u,plan,same⟩ := s.lift fi num
  have most (r) : u (r,m r) = n := by
    rw [same _ (inside _),top]
    have hn := s.low_n
    omega
  exact ⟨u,plan,by rw [← bc,most],by rw [← qz,most]⟩

#print axioms make_top
#print axioms single
#print axioms double
end Shape
end U3DiffPrivate
end
