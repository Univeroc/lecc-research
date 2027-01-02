import LECC_U3_DIFF_EXTRA

/-!
# Two extreme labels in the residual rectangle
-/
noncomputable section
namespace U3DiffPrivate

open Finset U3DiffOverlap.Columns
open scoped Classical

variable {n : ℕ} {P : Row n → Finset (Col n)} {R : Finset (Row n)}
  {q b : Row n} {c : Col n} {S : Finset (Col n)}

/-- The guaranteed incidence data after all but one tight row has been served. -/
structure Shape (P : Row n → Finset (Col n)) (R : Finset (Row n))
    (q b : Row n) (c : Col n) (S : Finset (Col n)) : Prop where
  diff : b ≠ q
  br : b ∉ R
  qr : q ∉ R
  cs : c ∈ S
  gap : c ∉ P q
  bc : c ∈ P b
  size : S.card = R.card + 1
  wide : ∀ r ∉ R, (P r).card = n
  narrow : ∀ r ∈ R, (P r).card = n-1
  thin : ∀ i ∈ S, (occ P i).card ≤ n-2
  outside : ∀ r, r ∈ R ∨ r = q ∨ r = b → ∀ z ∉ S, z ∈ P r
  star : ∃ r ∈ R, c ∉ P r

namespace Shape

variable (s : Shape P R q b c S)
include s

theorem low_n : 3 ≤ n := by
  obtain ⟨r,rm,_⟩ := s.star
  have pair : ({q,b} : Finset (Row n)) ⊆ Rᶜ := by
    intro i mi
    simp only [mem_insert,mem_singleton] at mi
    rcases mi with e|e
    · rw [e]; exact mem_compl.mpr s.qr
    rw [e]; exact mem_compl.mpr s.br
  have le := card_le_card pair
  rw [card_pair s.diff.symm,card_compl,Fintype.card_fin] at le
  have ge := card_pos.mpr (show R.Nonempty from ⟨r,rm⟩)
  omega

theorem balance : Sᶜ.card = Rᶜ.card := by
  rw [card_compl,card_compl,Fintype.card_fin,Fintype.card_fin,s.size]
  omega

theorem sizeU : 2 ≤ Rᶜ.card ∧ Rᶜ.card ≤ n-1 := by
  obtain ⟨r,rm,_⟩ := s.star
  have pair : ({q,b} : Finset (Row n)) ⊆ Rᶜ := by
    intro i mi
    simp only [mem_insert,mem_singleton] at mi
    rcases mi with e|e
    · rw [e]; exact mem_compl.mpr s.qr
    rw [e]; exact mem_compl.mpr s.br
  have le := card_le_card pair
  rw [card_pair s.diff.symm] at le
  refine ⟨le,?_⟩
  rw [card_compl,Fintype.card_fin]
  have ge := card_pos.mpr (show R.Nonempty from ⟨r,rm⟩)
  omega

theorem large (r : Row n) (m : r ∉ R) : Sᶜ.card ≤ ((Sᶜ) ∩ P r).card + 1 := by
  have cap : (Sᶜ \ P r).card ≤ 1 := by
    have sub : Sᶜ \ P r ⊆ (P r)ᶜ := by
      intro i mi
      exact mem_compl.mpr (mem_sdiff.mp mi).2
    apply (card_le_card sub).trans
    rw [card_compl,Fintype.card_fin,s.wide r m]
    omega
  have eq := card_sdiff_add_card_inter (Sᶜ) (P r)
  omega

def target (P : Row n → Finset (Col n)) (q b : Row n) (c z : Col n) (r : Row n) :
    Finset (Col n) := if r = q then {z} else if r = b then {c} else P r

theorem top_all {z : Col n} (out : z ∉ S) :
    ∃ m : Row n → Col n, Function.Injective m ∧ ∀ r, m r ∈ target P q b c z r := by
  let T := target P q b c z
  have bc : c ∈ T b := by simp [T,target,s.diff]
  apply (all_card_le_biUnion_card_iff_existsInjective' T).mp
  intro V
  by_cases full : V = univ
  · subst V
    obtain ⟨r,mr,no⟩ := s.star
    have nq : r ≠ q := fun eq => s.qr (eq ▸ mr)
    have nb : r ≠ b := fun eq => s.br (eq ▸ mr)
    have sub : insert c (P r) ⊆ univ.biUnion T := by
      intro i mi
      rcases mem_insert.mp mi with rfl|m
      · exact mem_biUnion.mpr ⟨b,mem_univ _,bc⟩
      exact mem_biUnion.mpr ⟨r,mem_univ _,by simpa [T,target,nq,nb] using m⟩
    apply le_trans _ (card_le_card sub)
    rw [card_insert_of_notMem no,s.narrow _ mr,card_univ,Fintype.card_fin]
    omega
  have lt : V.card < n := by
    have h := card_lt_card (show V ⊂ univ from Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,full⟩)
    simpa only [card_univ,Fintype.card_fin] using h
  by_cases small : V ⊆ {q,b}
  · let a := fun r : Row n => if r = q then z else c
    have zc : z ≠ c := fun eq => out (eq ▸ s.cs)
    apply card_le_card_of_injOn a
    · intro r mr
      rcases mem_insert.mp (small mr) with rfl|v
      · exact mem_biUnion.mpr ⟨r,mr,by simp [a,T,target]⟩
      obtain rfl := mem_singleton.mp v
      exact mem_biUnion.mpr ⟨r,mr,by simp [a,T,target,s.diff]⟩
    · intro i mi j mj eq
      have a1 := small mi
      have a2 := small mj
      simp only [mem_insert,mem_singleton] at a1 a2
      unfold a at eq
      split at eq <;> split at eq <;> grind
  obtain ⟨r,m⟩ := sdiff_nonempty.mpr small
  obtain ⟨mr,no⟩ := mem_sdiff.mp m
  simp only [mem_insert,mem_singleton,not_or] at no
  have sub : P r ⊆ V.biUnion T := fun _ h =>
    mem_biUnion.mpr ⟨r,mr,by simpa [T,target,no.1,no.2] using h⟩
  refine le_trans ?_ (card_le_card sub)
  by_cases m : r ∈ R
  · rw [s.narrow _ m]
    omega
  rw [s.wide _ m]
  omega


theorem top_cover {z : Col n} (out : z ∉ S) :
    ∃ g : ↥(Sᶜ) → Row n, Function.Injective g ∧
      ∀ i, i.val ∈ target P q b c z (g i) := by
  obtain ⟨a,ma,_⟩ := s.star
  have nq : a ≠ q := fun eq => s.qr (eq ▸ ma)
  have nb : a ≠ b := fun eq => s.br (eq ▸ ma)
  let U := insert a (Rᶜ.erase b)
  let T := target P q b c z
  let X := fun r : U => Sᶜ ∩ T r.val
  have ub : b ∈ Rᶜ := mem_compl.mpr s.br
  have ua : a ∉ Rᶜ.erase b := fun h => mem_compl.mp (mem_erase.mp h).2 ma
  have size : Fintype.card U = Sᶜ.card := by
    unfold U
    rw [Fintype.card_coe,card_insert_of_notMem ua,card_erase_of_mem ub,s.balance]
    have le := s.sizeU
    omega
  let A : U := ⟨a,mem_insert_self _ _⟩
  have all : X A = Sᶜ := by
    refine le_antisymm inter_subset_left ?_
    intro i mi
    apply mem_inter.mpr
    exact ⟨mi,by simpa [T,A,target,nq,nb] using s.outside _ (.inl ma) _ (mem_compl.mp mi)⟩
  have hall (V : Finset U) : V.card ≤ (V.biUnion X).card := by
    by_cases has : A ∈ V
    · have sub : Sᶜ ⊆ V.biUnion X := fun i m =>
        mem_biUnion.mpr ⟨A,has,by rw [all]; exact m⟩
      exact (card_le_univ V).trans (size.le.trans (card_le_card sub))
    have lt : V.card < Sᶜ.card := by
      rw [← size,← card_univ]
      apply card_lt_card
      exact ⟨subset_univ _,fun rev => has (rev (mem_univ _))⟩
    by_cases some : ∃ r ∈ V, r.val ≠ q
    · obtain ⟨r,hr,ne⟩ := some
      have or := mem_insert.mp r.property
      have eq : r.val ≠ a := fun h => has ((show r = A from Subtype.ext h) ▸ hr)
      obtain ⟨notb,inU⟩ := mem_erase.mp (or.resolve_left eq)
      have sub : X r ⊆ V.biUnion X := fun _ m => mem_biUnion.mpr ⟨r,hr,m⟩
      refine le_trans ?_ (card_le_card sub)
      have l := s.large _ (mem_compl.mp inU)
      change V.card ≤ (Sᶜ ∩ target P q b c z r.val).card
      rw [target,ite_eq_right ne,ite_eq_right notb]
      omega
    push Not at some
    have few : V.card ≤ 1 := card_le_one.mpr (fun i mi j mj =>
      Subtype.ext ((some _ mi).trans (some _ mj).symm))
    rcases V.eq_empty_or_nonempty with rfl|⟨r,mr⟩
    · simp
    have inX : z ∈ X r := mem_inter.mpr ⟨mem_compl.mpr out,by simp [T,target,some _ mr]⟩
    exact few.trans (card_pos.mpr ⟨z,mem_biUnion.mpr ⟨r,mr,inX⟩⟩)
  obtain ⟨f,inj,fit⟩ := (all_card_le_biUnion_card_iff_existsInjective' X).mp hall
  have img : univ.image f = Sᶜ := by
    apply eq_of_subset_of_card_le
    · intro i mi
      obtain ⟨r,_,rfl⟩ := mem_image.mp mi
      exact (mem_inter.mp (fit _)).1
    rw [card_image_of_injective _ inj,card_univ,size]
  have sur (i : ↥(Sᶜ)) : ∃ r, f r = i.val := by
    have m : i.val ∈ univ.image f := img.symm ▸ i.property
    obtain ⟨r,_,eq⟩ := mem_image.mp m
    exact ⟨r,eq⟩
  choose g right using sur
  refine ⟨fun i => (g i).val,?_,?_⟩
  · intro i j eq
    have same : g i = g j := Subtype.ext eq
    exact Subtype.ext ((right i).symm.trans ((congrArg f same).trans (right j)))
  intro i
  have good := (mem_inter.mp (fit (g i))).2
  rw [right] at good
  exact good

theorem top {z : Col n} (out : z ∉ S) :
    ∃ m : Row n → Col n, Function.Injective m ∧ (∀ r, m r ∈ P r) ∧
      m b = c ∧ m q = z ∧ ∀ i ∉ S, ∃ r, m r = i := by
  obtain ⟨f,fi,fit⟩ := s.top_all out
  obtain ⟨g,gi,gt⟩ := s.top_cover out
  obtain ⟨m,mi,good,cover⟩ := combine (target P q b c z) (fun i : ↥(Sᶜ) => i.val)
    Subtype.val_injective f fi fit g gi gt
  have bc : m b = c := by simpa [target,s.diff] using good b
  have qz : m q = z := by simpa [target] using good q
  refine ⟨m,mi,?_,bc,qz,fun i hi => cover ⟨i,mem_compl.mpr hi⟩⟩
  intro r
  by_cases rq : r = q
  · rw [rq,qz]
    exact s.outside _ (.inr (.inl rfl)) _ out
  by_cases rb : r = b
  · rw [rb,bc]
    exact s.bc
  simpa [target,rq,rb] using good r

theorem first (avoid : Row n → Col n) (free : avoid b ∈ S ∨ avoid q ∈ S) :
    ∃ f : Row n → Col n, Set.InjOn f ↑(Rᶜ) ∧
      (∀ r ∉ R, f r ∈ P r ∧ f r ≠ avoid r) ∧
      ∀ i ∉ S, ∃ r ∉ R, f r = i := by
  let U := Rᶜ
  let X := fun r : U => (Sᶜ ∩ P r.val).erase (avoid r.val)
  let A : U := ⟨b,mem_compl.mpr s.br⟩
  let B : U := ⟨q,mem_compl.mpr s.qr⟩
  have ne : A ≠ B := fun eq => s.diff (congrArg Subtype.val eq)
  have size : Fintype.card U = Sᶜ.card := (Fintype.card_coe _).trans s.balance.symm
  have sub (r : U) : X r ⊆ Sᶜ := (erase_subset _ _).trans inter_subset_left
  have rich (r : U) (sp : r = A ∨ r = B) : Sᶜ ∩ P r.val = Sᶜ := by
    refine le_antisymm inter_subset_left ?_
    intro i mi
    have some : r.val = q ∨ r.val = b :=
      sp.elim (fun e => .inr (congrArg Subtype.val e)) (fun e => .inl (congrArg Subtype.val e))
    exact mem_inter.mpr ⟨mi,s.outside _ (.inr some) _ (mem_compl.mp mi)⟩
  have all : X A = Sᶜ ∨ X B = Sᶜ := by
    rcases free with inA|inB
    · left
      unfold X
      rw [rich A (.inl rfl),erase_eq_of_notMem (fun h => mem_compl.mp h inA)]
    right
    unfold X
    rw [rich B (.inr rfl),erase_eq_of_notMem (fun h => mem_compl.mp h inB)]
  have hall (V : Finset U) : V.card ≤ (V.biUnion X).card := by
    have enough (r : U) (mr : r ∈ V) : (X r).card ≤ (V.biUnion X).card :=
      card_le_card (fun _ m => mem_biUnion.mpr ⟨r,mr,m⟩)
    by_cases full : V = univ
    · subst V
      rw [card_univ,size]
      rcases all with a|b
      · exact a ▸ enough A (mem_univ _)
      exact b ▸ enough B (mem_univ _)
    have lt : V.card < Sᶜ.card := by
      rw [← size,← card_univ]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,full⟩)
    by_cases existsAB : A ∈ V ∨ B ∈ V
    · have pick : ∃ r ∈ V, r = A ∨ r = B :=
        existsAB.elim (fun m => ⟨A,m,.inl rfl⟩) (fun m => ⟨B,m,.inr rfl⟩)
      obtain ⟨r,mr,sp⟩ := pick
      apply le_trans _ (enough r mr)
      unfold X
      rw [rich r sp]
      by_cases hit : avoid r.val ∈ Sᶜ
      · rw [card_erase_of_mem hit]
        omega
      rw [erase_eq_of_notMem hit]
      omega
    have small : V.card + 2 ≤ Sᶜ.card := by
      have ab : ({A,B} : Finset U) ⊆ Vᶜ := by
        intro i mi
        simp only [mem_insert,mem_singleton] at mi
        apply mem_compl.mpr
        intro bad
        exact existsAB (mi.elim (fun e => Or.inl (e ▸ bad)) (fun e => Or.inr (e ▸ bad)))
      have le := card_le_card ab
      rw [card_pair ne,card_compl,size] at le
      omega
    rcases V.eq_empty_or_nonempty with rfl|⟨r,mr⟩
    · simp
    apply le_trans _ (enough r mr)
    have l := s.large _ (mem_compl.mp r.property)
    unfold X
    by_cases hit : avoid r.val ∈ Sᶜ ∩ P r.val
    · rw [card_erase_of_mem hit]
      omega
    rw [erase_eq_of_notMem hit]
    omega
  obtain ⟨f,fi,fit⟩ := (all_card_le_biUnion_card_iff_existsInjective' X).mp hall
  let g (r : Row n) := if h : r ∈ U then f ⟨r,h⟩ else c
  have link (r : U) : g r.val = f r := by simp [g,r.property]
  have img : univ.image f = Sᶜ := by
    apply eq_of_subset_of_card_le
    · intro i mi
      obtain ⟨r,_,rfl⟩ := mem_image.mp mi
      exact sub r (fit _)
    rw [card_image_of_injective _ fi,card_univ,size]
  refine ⟨g,?_,?_,?_⟩
  · intro i mi j mj eq
    have same : f ⟨i,mi⟩ = f ⟨j,mj⟩ := (link ⟨i,mi⟩).symm.trans (eq.trans (link ⟨j,mj⟩))
    exact congrArg Subtype.val (fi same)
  · intro r mr
    let t : U := ⟨r,mem_compl.mpr mr⟩
    obtain ⟨not,inside⟩ := mem_erase.mp (fit t)
    change g t.val ∈ P t.val ∧ g t.val ≠ avoid t.val
    rw [link]
    exact ⟨(mem_inter.mp inside).2,not⟩
  intro i mi
  have m : i ∈ univ.image f := by rw [img]; exact mem_compl.mpr mi
  obtain ⟨r,_,eq⟩ := mem_image.mp m
  exact ⟨r.val,mem_compl.mp r.property,(link r).trans eq⟩

#print axioms top
#print axioms first
end Shape
end U3DiffPrivate
end
