import LECC_U3_DIFF_SDR

/-!
# One common port rule from the remaining bad words
This file handles unequal column differences, using arbitrary natural colors.
The equal-difference case can be handled by the general rectangle theorem.
-/
namespace U3DiffSDR

open Finset
variable {A B C D E F : Box} {a b c d e f p q x y z : ℕ}

structure Full (A B C D E F : Box) : Prop where
  a : A.card = 3
  b : B.card = 3
  c : C.card = 3
  d : D.card = 3
  e : E.card = 3
  f : F.card = 3

theorem Full.ab (h : Full A B C D E F) : Full B A C E D F :=
  ⟨h.b,h.a,h.c,h.e,h.d,h.f⟩

theorem Full.bc (h : Full A B C D E F) : Full A C B D F E :=
  ⟨h.a,h.c,h.b,h.d,h.f,h.e⟩

theorem Full.ca (h : Full A B C D E F) : Full C B A F E D :=
  h.ab.bc.ab

abbrev Block (A B C D E F : Box) (x y z : ℕ) : Prop :=
  No (A.erase x) (B.erase y) (C.erase z) (D.erase x) (E.erase y) (F.erase z)

abbrev Short (A B C : Box) (x y z : ℕ) : Prop :=
  Tight (A.erase x) (B.erase y) (C.erase z)

abbrev Fix (A B C D E F : Box) (x y z : ℕ) : Prop :=
  Forced (A.erase x) (B.erase y) (C.erase z) (D.erase x) (E.erase y) (F.erase z)

def Cross (A B C D E F : Box) (x y z : ℕ) : Prop :=
  ∃ b c : ℕ, b ≠ c ∧ sig A D = ({b},{c}) ∧ B = E ∧ B.erase y = {b,c} ∧
    sig C F = ({c},{b}) ∧ x ∈ A ∩ D ∧ z ∈ C ∩ F

def Equal (A B C D E F : Box) : Prop :=
  sig A D = sig B E ∧ sig A D = sig C F

/-- Three sufficient outcomes in the unequal-difference case. -/
inductive Plan (A B C D E F : Box) : Prop where
  | distinct (ok : ∀ x y z, Block A B C D E F x y z → x = y ∨ x = z ∨ y = z)
  | one (U V W : Box) (su : U.card ≤ 2) (sv : V.card ≤ 2) (sw : W.card ≤ 2)
      (ok : ∀ x y z, Block A B C D E F x y z → x ∈ U ∧ y ∈ V ∧ z ∈ W)
  | two (a b c : ℕ) (ok : ∀ x y z, Block A B C D E F x y z →
      (x = y ∧ x = z) ∨ (x = a ∧ y = b ∧ z = c))

theorem Plan.ab (u : Plan A B C D E F) : Plan B A C E D F := by
  cases u with
  | distinct ok =>
    refine .distinct ?_
    intro x y z w
    have m := ok y x z w.ab
    grind
  | one U V W su sv sw ok =>
    refine .one V U W sv su sw ?_
    intro x y z w
    obtain ⟨u,v,r⟩ := ok y x z w.ab
    exact ⟨v,u,r⟩
  | two a b c ok =>
    refine .two b a c ?_
    intro x y z w
    have m := ok y x z w.ab
    grind

theorem Plan.bc (u : Plan A B C D E F) : Plan A C B D F E := by
  cases u with
  | distinct ok =>
    refine .distinct ?_
    intro x y z w
    have m := ok x z y w.bc
    grind
  | one U V W su sv sw ok =>
    refine .one U W V su sw sv ?_
    intro x y z w
    obtain ⟨u,v,r⟩ := ok x z y w.bc
    exact ⟨u,r,v⟩
  | two a b c ok =>
    refine .two a c b ?_
    intro x y z w
    have m := ok x z y w.bc
    grind

theorem Plan.ca (h : Plan A B C D E F) : Plan C B A F E D := h.ab.bc.ab

theorem erase_room (sz : A.card = 3) (x : ℕ) : 2 ≤ (A.erase x).card := by
  by_cases m : x ∈ A
  · rw [card_erase_of_mem m,sz]
  rw [erase_eq_of_notMem m,sz]
  decide

theorem erased (sz : A.card = 3) (small : (A.erase x).card = 2) : x ∈ A := by
  by_contra h
  rw [erase_eq_of_notMem h,sz] at small
  contradiction

theorem keep_sig (ma : x ∈ A) (md : x ∈ D) :
    sig (A.erase x) (D.erase x) = sig A D := by
  apply Prod.ext <;> ext i <;> simp only [mem_sdiff,mem_erase] <;> grind

theorem cross_raw (h : Full A B C D E F)
    (u : Link (A.erase x) (B.erase y) (C.erase z) (D.erase x) (E.erase y) (F.erase z))
    (a : (A.erase x).card = 2) (b : (B.erase y).card = 2) (c : (C.erase z).card = 2)
    (d : (D.erase x).card = 2) (e : (E.erase y).card = 2) (f : (F.erase z).card = 2) :
    Cross A B C D E F x y z := by
  have xa := erased h.a a
  have xd := erased h.d d
  have zc := erased h.c c
  have zf := erased h.f f
  obtain ⟨p,q,pq,left,mid,mid',right⟩ := u
  rw [keep_sig xa xd] at left
  rw [keep_sig zc zf] at right
  have eq : B = E := by
    calc
      B = insert y (B.erase y) := (insert_erase (erased h.b b)).symm
      _ = insert y (E.erase y) := by rw [mid,mid']
      _ = E := insert_erase (erased h.e e)
  exact ⟨p,q,pq,left,eq,mid,right,mem_inter.mpr ⟨xa,xd⟩,mem_inter.mpr ⟨zc,zf⟩⟩

theorem alternatives (h : Full A B C D E F) (w : Block A B C D E F x y z) :
    Short A B C x y z ∨ Short D E F x y z ∨
    Fix A B C D E F x y z ∨ Fix B A C E D F y x z ∨ Fix C B A F E D z y x ∨
    Equal A B C D E F ∨ Cross A B C D E F x y z ∨
    Cross B A C E D F y x z ∨ Cross A C B D F E x z y := by
  rcases classify w (erase_room h.a x) (erase_room h.b y) (erase_room h.c z)
      (erase_room h.d x) (erase_room h.e y) (erase_room h.f z) with k|k
  · rcases k with j|j|j|j|j
    · exact .inl j
    · exact .inr (.inl j)
    · exact .inr (.inr (.inl j))
    · exact .inr (.inr (.inr (.inl j)))
    · exact .inr (.inr (.inr (.inr (.inl j))))
  refine .inr (.inr (.inr (.inr (.inr ?_))))
  obtain ⟨a,b,c,d,e,f,m⟩ := k
  rcases m with j|j|j|j
  · rw [keep_sig (erased h.a a) (erased h.d d),keep_sig (erased h.b b) (erased h.e e),
      keep_sig (erased h.c c) (erased h.f f)] at j
    exact .inl j
  · exact .inr (.inl (cross_raw h j a b c d e f))
  · exact .inr (.inr (.inl (cross_raw h.ab j b a c e d f)))
  · exact .inr (.inr (.inr (cross_raw h.bc j a c b d f e)))

theorem fix_sig (h : Full A B C D E F) (w : Fix A B C D E F x y z) :
    sig B E = sig C F := by
  obtain ⟨b,bc,e,ef,_⟩ := w
  have c : (C.erase z).card = 2 := bc ▸ b
  have f : (F.erase z).card = 2 := ef ▸ e
  rw [← keep_sig (erased h.b b) (erased h.e e),
    ← keep_sig (erased h.c c) (erased h.f f),bc,ef]

theorem cross_distinct (w : Cross A B C D E F x y z) :
    sig A D ≠ sig B E ∧ sig A D ≠ sig C F ∧ sig B E ≠ sig C F := by
  obtain ⟨p,q,pq,a,b,_,c,_⟩ := w
  rw [a,c,b]
  simp [sig,pq]


theorem erase_unique (h : A.card = 3) (s : (A.erase x).card = 2)
    (same : A.erase x = A.erase y) : x = y := by
  have xA := erased h s
  by_contra ne
  have j : x ∈ A.erase x := same.symm ▸ (mem_erase.mpr ⟨ne,xA⟩ : x ∈ A.erase y)
  exact (mem_erase.mp j).1 rfl

theorem short_impossible (nc : c ∉ A) (nb : b ∉ C) (mid : B.erase y = {b,c})
    (s : Short A B C d e f) : False := by
  have sub : A.erase d ⊆ {y} := by
    intro i mi
    have bi : i ∈ B := (mem_erase.mp (s.2.1 ▸ mi : i ∈ B.erase e)).2
    have ci : i ∈ C := (mem_erase.mp (s.2.2 ▸ mi : i ∈ C.erase f)).2
    have ai := (mem_erase.mp mi).2
    apply mem_singleton.mpr
    by_contra ne
    have t : i ∈ B.erase y := mem_erase.mpr ⟨ne,bi⟩
    rw [mid] at t
    simp only [mem_insert,mem_singleton] at t
    grind
  have le := card_le_card sub
  rw [s.1,card_singleton] at le
  contradiction

theorem sig_excludes (m : sig A D = ({b},{c})) :
    c ∉ A ∧ b ∉ D ∧ A ≠ D := by
  have fst : A \ D = {b} := congrArg Prod.fst m
  have snd : D \ A = {c} := congrArg Prod.snd m
  have cb := mem_sdiff.mp (show c ∈ D \ A by simp [snd])
  have bd := mem_sdiff.mp (show b ∈ A \ D by simp [fst])
  exact ⟨cb.2,bd.2,fun eq => bd.2 (eq ▸ bd.1)⟩

theorem cross_no_short (w : Cross A B C D E F x y z) :
    ¬ Short A B C d e f ∧ ¬ Short D E F d e f := by
  obtain ⟨p,q,_,left,be,mid,right,_⟩ := w
  obtain ⟨qa,pd,_⟩ := sig_excludes left
  obtain ⟨pc,qf,_⟩ := sig_excludes right
  exact ⟨short_impossible qa pc mid,
    short_impossible pd qf (by rw [← be,mid,pair_comm])⟩

theorem cross_unequal (w : Cross A B C D E F x y z) :
    A ≠ D ∧ B = E ∧ C ≠ F := by
  obtain ⟨p,q,_,left,be,_,right,_⟩ := w
  exact ⟨(sig_excludes left).2.2,be,(sig_excludes right).2.2⟩

theorem inter_small (sz : A.card = 3) (len : D.card = 3) (ne : A ≠ D) :
    (A ∩ D).card ≤ 2 := by
  by_contra! lt
  have l : A ∩ D = A := eq_of_subset_of_card_le inter_subset_left (sz.le.trans lt)
  have r : A ∩ D = D := eq_of_subset_of_card_le inter_subset_right (len.le.trans lt)
  exact ne (l.symm.trans r)

theorem cross_plan (h : Full A B C D E F) (w : Cross A B C D E F x y z) :
    Plan A B C D E F := by
  obtain ⟨ad,_,cf⟩ := cross_unequal w
  obtain ⟨ab,ac,bc⟩ := cross_distinct w
  refine .one (A ∩ D) {y} (C ∩ F) (inter_small h.a h.d ad)
    (by simp) (inter_small h.c h.f cf) ?_
  intro d e f v
  rcases alternatives h v with r|r|r|r|r|r|r|r|r
  · exact ((cross_no_short w).1 r).elim
  · exact ((cross_no_short w).2 r).elim
  · exact (bc (fix_sig h r)).elim
  · exact (ac (fix_sig h.ab r)).elim
  · exact (ab (fix_sig h.ca r).symm).elim
  · exact (ab r.1).elim
  · obtain ⟨p,q,pq,sg,_,mid,_⟩ := w
    obtain ⟨i,j,_,sg',_,mid',_,md,mf⟩ := r
    have pairs : (({p} : Box),({q} : Box)) = ({i},{j}) := sg.symm.trans sg'
    simp only [Prod.mk.injEq,singleton_inj] at pairs
    rw [← pairs.1,← pairs.2] at mid'
    have card : (B.erase e).card = 2 := by rw [mid',card_pair pq]
    exact ⟨md,mem_singleton.mpr (erase_unique h.b card (mid'.trans mid.symm)),mf⟩
  · exact (ad (cross_unequal r).2.1).elim
  · exact (cf (cross_unequal r).2.1).elim


theorem fix_or_short (h : Full A B C D E F) (ne : ¬ Equal A B C D E F)
    (w : Fix A B C D E F x y z) (v : Block A B C D E F d e f) :
    Short A B C d e f ∨ Short D E F d e f ∨ Fix A B C D E F d e f := by
  have bc := fix_sig h w
  rcases alternatives h v with r|r|r|r|r|r|r|r|r
  · exact .inl r
  · exact .inr (.inl r)
  · exact .inr (.inr r)
  · have ac := fix_sig h.ab r
    exact (ne ⟨ac.trans bc.symm,ac⟩).elim
  · have ab := (fix_sig h.ca r).symm
    exact (ne ⟨ab,ab.trans bc⟩).elim
  · exact (ne r).elim
  · exact ((cross_distinct r).2.2 bc).elim
  · exact ((cross_distinct r).2.1 bc).elim
  · exact ((cross_distinct r).2.2 bc.symm).elim

theorem erased_equal (l : B.card = 3) (r : C.card = 3)
    (two : (B.erase y).card = 2) (same : B.erase y = C.erase y) : B = C := by
  calc
    B = insert y (B.erase y) := (insert_erase (erased l two)).symm
    _ = insert y (C.erase y) := by rw [same]
    _ = C := insert_erase (erased r (same ▸ two))

theorem erased_aligned (l : B.card = 3) (r : C.card = 3)
    (two : (B.erase y).card = 2) (same : B.erase y = C.erase z) (ne : y ≠ z)
    (also : B.erase e = C.erase f) : e = y ∧ f = z := by
  have yB := erased l two
  have zC := erased r (same ▸ two)
  constructor
  · by_contra diff
    have m : y ∈ B.erase e := mem_erase.mpr ⟨Ne.symm diff,yB⟩
    rw [also] at m
    have k : y ∈ C.erase z := mem_erase.mpr ⟨ne,(mem_erase.mp m).2⟩
    rw [← same] at k
    exact (mem_erase.mp k).1 rfl
  · by_contra diff
    have m : z ∈ C.erase f := mem_erase.mpr ⟨Ne.symm diff,zC⟩
    rw [← also] at m
    have k : z ∈ B.erase y := mem_erase.mpr ⟨ne.symm,(mem_erase.mp m).2⟩
    rw [same] at k
    exact (mem_erase.mp k).1 rfl

theorem fix_small (w : Fix A B C D E F x y z) :
    ((A \ B.erase y) ∪ (D \ E.erase y)).card ≤ 2 := by
  obtain ⟨_,_,_,_,p,up,low⟩ := w
  have sub : (A \ B.erase y) ∪ (D \ E.erase y) ⊆ {x,p} := by
    intro i mi
    apply mem_insert.mpr
    by_cases eq : i = x
    · exact .inl eq
    right
    rcases mem_union.mp mi with v|v
    · obtain ⟨m,n⟩ := mem_sdiff.mp v
      rw [← up]
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨eq,m⟩,n⟩
    · obtain ⟨m,n⟩ := mem_sdiff.mp v
      rw [← low]
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨eq,m⟩,n⟩
  exact (card_le_card sub).trans card_le_two

theorem restore_pair (sz : A.card = 3) (k : B.card = 2)
    (one : A.erase x \ B = {p}) (miss : x ∉ A \ B) :
    p ∈ A ∧ A.erase p = B := by
  have pm : p ∈ A.erase x \ B := by simp [one]
  have pa := (mem_erase.mp (mem_sdiff.mp pm).1).2
  refine ⟨pa,eq_of_subset_of_card_le ?_ (by rw [card_erase_of_mem pa,sz,k])⟩
  intro i mi
  obtain ⟨ne,ma⟩ := mem_erase.mp mi
  by_contra nb
  by_cases eq : i = x
  · exact miss (eq ▸ (mem_sdiff.mpr ⟨ma,nb⟩ : i ∈ A \ B))
  have m : i ∈ A.erase x \ B := mem_sdiff.mpr ⟨mem_erase.mpr ⟨eq,ma⟩,nb⟩
  rw [one] at m
  exact ne (mem_singleton.mp m)

theorem fix_mem (h : Full A B C D E F) (ne : ¬ Equal A B C D E F)
    (w : Fix A B C D E F x y z) :
    x ∈ (A \ B.erase y) ∪ (D \ E.erase y) := by
  by_contra out
  have bc := fix_sig h w
  obtain ⟨b,_,e,_,p,up,low⟩ := w
  obtain ⟨pa,rb⟩ := restore_pair h.a b up (fun m => out (mem_union.mpr (.inl m)))
  obtain ⟨pd,re⟩ := restore_pair h.d e low (fun m => out (mem_union.mpr (.inr m)))
  have eq := keep_sig pa pd
  rw [rb,re,keep_sig (erased h.b b) (erased h.e e)] at eq
  exact ne ⟨eq.symm,eq.symm.trans bc⟩

theorem short_out (sz : A.card = 3) (r : Short A B C x y z) :
    x ∈ A \ B.erase y := by
  apply mem_sdiff.mpr
  exact ⟨erased sz r.1,by rw [← r.2.1]; exact notMem_erase _ _⟩


theorem fix_plan (h : Full A B C D E F) (ne : ¬ Equal A B C D E F)
    (w : Fix A B C D E F x y z) : Plan A B C D E F := by
  have saved := w
  obtain ⟨b,bc,e,ef,_⟩ := saved
  by_cases eq : y = z
  · subst z
    have l := erased_equal h.b h.c b bc
    have r := erased_equal h.e h.f e ef
    subst C F
    refine .distinct ?_
    intro d j k v
    right
    right
    rcases fix_or_short h ne w v with u|u|u
    · exact erase_unique h.b (u.2.1 ▸ u.1) (u.2.1.symm.trans u.2.2)
    · exact erase_unique h.e (u.2.1 ▸ u.1) (u.2.1.symm.trans u.2.2)
    · exact erase_unique h.b u.1 u.2.1
  refine .one _ {y} {z} (fix_small w) (by simp) (by simp) ?_
  intro d j k v
  rcases fix_or_short h ne w v with u|u|u
  · obtain ⟨rfl,rfl⟩ := erased_aligned h.b h.c b bc eq (u.2.1.symm.trans u.2.2)
    exact ⟨mem_union.mpr (.inl (short_out h.a u)),by simp,by simp⟩
  · obtain ⟨rfl,rfl⟩ := erased_aligned h.e h.f e ef eq (u.2.1.symm.trans u.2.2)
    exact ⟨mem_union.mpr (.inr (short_out h.d u)),by simp,by simp⟩
  · obtain ⟨rfl,rfl⟩ := erased_aligned h.b h.c b bc eq u.2.1
    exact ⟨fix_mem h ne u,by simp,by simp⟩

theorem short_unique (a : A.card = 3) (b : B.card = 3) (c : C.card = 3)
    (w : Short A B C x y z) (ne : ¬(x = y ∧ x = z))
    (r : Short A B C d e f) : d = x ∧ e = y ∧ f = z := by
  have dx : d = x := by
    by_cases eq : x = y
    · have nx : x ≠ z := fun zz => ne ⟨eq,zz⟩
      exact (erased_aligned a c w.1 w.2.2 nx r.2.2).1
    exact (erased_aligned a b w.1 w.2.1 eq r.2.1).1
  have byy : B.erase e = B.erase y := by rw [← r.2.1,dx,w.2.1]
  have czz : C.erase f = C.erase z := by rw [← r.2.2,dx,w.2.2]
  exact ⟨dx,erase_unique b (r.2.1 ▸ r.1) byy,erase_unique c (r.2.2 ▸ r.1) czz⟩

theorem short_form (a : A.card = 3) (b : B.card = 3) (c : C.card = 3) :
    (∀ x y z, Short A B C x y z → x = y ∧ x = z) ∨
    (∃ d e f, ∀ x y z, Short A B C x y z → x = d ∧ y = e ∧ z = f) := by
  by_cases diag : ∀ x y z, Short A B C x y z → x = y ∧ x = z
  · exact .inl diag
  push Not at diag
  obtain ⟨x,y,z,s,bad⟩ := diag
  exact .inr ⟨x,y,z,fun _ _ _ r =>
    short_unique a b c s (fun ⟨eq,eq'⟩ => bad eq eq') r⟩

theorem short_plan (h : Full A B C D E F)
    (g : ∀ x y z, Block A B C D E F x y z → Short A B C x y z ∨ Short D E F x y z) :
    Plan A B C D E F := by
  rcases short_form h.a h.b h.c with p|⟨a,b,c,p⟩ <;>
    rcases short_form h.d h.e h.f with q|⟨d,e,f,q⟩
  · refine .distinct fun x y z m => .inl ?_
    exact ((g _ _ _ m).elim (p x y z) (q x y z)).1
  · refine .two d e f fun x y z m => ?_
    exact (g _ _ _ m).imp (p x y z) (q x y z)
  · refine .two a b c fun x y z m => ?_
    exact (g _ _ _ m).symm.imp (q x y z) (p x y z)
  · refine .one {a,d} {b,e} {c,f} card_le_two card_le_two card_le_two ?_
    intro x y z m
    simp only [mem_insert,mem_singleton]
    rcases g _ _ _ m with k|k
    · obtain ⟨rfl,rfl,rfl⟩ := p _ _ _ k
      exact ⟨.inl rfl,.inl rfl,.inl rfl⟩
    · obtain ⟨rfl,rfl,rfl⟩ := q _ _ _ k
      exact ⟨.inr rfl,.inr rfl,.inr rfl⟩

theorem plan_of_unequal (h : Full A B C D E F) (ne : ¬ Equal A B C D E F) :
    Plan A B C D E F := by
  by_contra fail
  apply fail
  apply short_plan h
  intro x y z w
  rcases alternatives h w with k|k|k|k|k|k|k|k|k
  · exact .inl k
  · exact .inr k
  · exact (fail (fix_plan h ne k)).elim
  · have g : ¬ Equal B A C E D F := fun ⟨r,s⟩ => ne ⟨r.symm,r.symm.trans s⟩
    exact (fail (fix_plan h.ab g k).ab).elim
  · have g : ¬ Equal C B A F E D := fun ⟨r,s⟩ => ne ⟨s.symm.trans r,s.symm⟩
    exact (fail (fix_plan h.ca g k).ca).elim
  · exact (ne k).elim
  · exact (fail (cross_plan h k)).elim
  · exact (fail (cross_plan h.ab k).ab).elim
  · exact (fail (cross_plan h.bc k).bc).elim

#print axioms alternatives
#print axioms cross_plan
#print axioms fix_plan
#print axioms short_plan
#print axioms plan_of_unequal

end U3DiffSDR
