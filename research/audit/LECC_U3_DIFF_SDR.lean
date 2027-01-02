import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose

/-!
# A three-by-two array of residual lists

Every cell has at least two choices. If simultaneous distinct representatives
do not exist, the two rigid cases are a row with three equal pairs or a
forced common value in a column. Otherwise every list is a pair, and its
three column differences are either equal or in the crossed configuration.
Only one row is shrunk at a time in the proof.
-/
namespace U3DiffSDR

open Finset

abbrev Box := Finset ℕ

variable {A B C D E F : Box} {a b c d e f p q x y z : ℕ}

def Pick (A B C : Box) (a b c : ℕ) : Prop :=
  a ∈ A ∧ b ∈ B ∧ c ∈ C ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

def No (A B C D E F : Box) : Prop :=
  ∀ ⦃a b c d e f⦄, Pick A B C a b c → Pick D E F d e f →
    a = d ∨ b = e ∨ c = f

theorem Pick.ab (u : Pick A B C a b c) : Pick B A C b a c :=
  ⟨u.2.1,u.1,u.2.2.1,u.2.2.2.1.symm,u.2.2.2.2.2,u.2.2.2.2.1⟩

theorem Pick.bc (u : Pick A B C a b c) : Pick A C B a c b :=
  ⟨u.1,u.2.2.1,u.2.1,u.2.2.2.2.1,u.2.2.2.1,u.2.2.2.2.2.symm⟩

theorem Pick.ca (u : Pick A B C a b c) : Pick C B A c b a := u.ab.bc.ab

theorem No.ab (u : No A B C D E F) : No B A C E D F := by
  intro a b c d e f v w
  exact or_left_comm.mp (u v.ab w.ab)

theorem No.bc (u : No A B C D E F) : No A C B D F E := by
  intro a b c d e f v w
  exact Or.imp_right Or.symm (u v.bc w.bc)

theorem No.ca (u : No A B C D E F) : No C B A F E D := u.ab.bc.ab

theorem No.swap (u : No A B C D E F) : No D E F A B C := by
  intro a b c d e f v w
  rcases u w v with e' | e' | e'
  · exact .inl e'.symm
  · exact .inr (.inl e'.symm)
  · exact .inr (.inr e'.symm)

theorem No.cut {X Y Z : Box} (u : No A B C D E F) (x : X ⊆ A) (y : Y ⊆ B)
    (z : Z ⊆ C) : No X Y Z D E F := by
  intro a b c d e f v w
  exact u (a := a) (b := b) (c := c) ⟨x v.1, y v.2.1, z v.2.2.1, v.2.2.2⟩ w

def Separate (A B : Box) : Prop := A.card = 2 → A ≠ B

theorem Separate.symm (u : Separate A B) : Separate B A := by
  rintro two rfl
  exact u two rfl

structure Flex (A B C : Box) : Prop where
  one : 2 ≤ A.card
  two : 2 ≤ B.card
  thr : 2 ≤ C.card
  first : Separate A B
  last : Separate B C
  ends : Separate A C

theorem Flex.ab (u : Flex A B C) : Flex B A C :=
  ⟨u.two,u.one,u.thr,u.first.symm,u.ends,u.last⟩

theorem Flex.bc (u : Flex A B C) : Flex A C B :=
  ⟨u.one,u.thr,u.two,u.ends,u.last.symm,u.first⟩

theorem Flex.ca (u : Flex A B C) : Flex C B A := u.ab.bc.ab

theorem large_pair (h : 2 ≤ A.card) (sub : A ⊆ {a,b}) : A = {a,b} :=
  eq_of_subset_of_card_le sub (le_trans card_le_two h)

theorem complete_or_pair (u : 2 ≤ B.card) (v : 2 ≤ C.card) (m : a ∈ A)
    (fail : ¬ ∃ b c, Pick A B C a b c) : B.card = 2 ∧ B = C ∧ a ∈ B := by
  obtain ⟨b, hb, ba⟩ := exists_mem_ne u a
  have cv : C = {a,b} := by
    apply large_pair v
    intro c hc
    by_contra out
    simp only [mem_insert,mem_singleton,not_or] at out
    exact fail ⟨b,c,m,hb,hc,ba.symm,Ne.symm out.1,Ne.symm out.2⟩
  have bv : B = {a,b} := by
    apply large_pair u
    intro c hc
    by_contra out
    simp only [mem_insert,mem_singleton,not_or] at out
    have bc : b ∈ C := by simp [cv]
    exact fail ⟨c,b,m,hc,bc,Ne.symm out.1,ba.symm,out.2⟩
  exact ⟨bv ▸ card_pair ba.symm, bv.trans cv.symm, by simp [bv]⟩

theorem Flex.fill (h : Flex A B C) (m : a ∈ A) : ∃ b c, Pick A B C a b c := by
  by_contra no
  obtain ⟨sz,eq,_⟩ := complete_or_pair h.two h.thr m no
  exact h.last sz eq

theorem Flex.miss (h : Flex A B C) (d : ℕ) :
    ∃ a b c, Pick A B C a b c ∧ a ≠ d := by
  obtain ⟨a, ha, bad⟩ := exists_mem_ne h.one d
  obtain ⟨b, c, fit⟩ := h.fill ha
  exact ⟨a,b,c,fit,bad⟩

theorem choosePairs (U : Fin 3 → Box) (len : ∀ i, 2 ≤ (U i).card)
    (diff : ∀ i j, i ≠ j → Separate (U i) (U j)) :
    ∃ g : Fin 3 → Box, Function.Injective g ∧ ∀ i, g i ⊆ U i ∧ (g i).card = 2 := by
  let P := fun i => powersetCard 2 (U i)
  suffices h : ∀ t : Finset (Fin 3), t.card ≤ (t.biUnion P).card by
    obtain ⟨g,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' P).mp h
    exact ⟨g,inj,fun i => mem_powersetCard.mp (ok i)⟩
  intro t
  by_cases big : ∃ i ∈ t, 3 ≤ (U i).card
  · obtain ⟨i, hi, cap⟩ := big
    have sub : P i ⊆ t.biUnion P := fun _ m => mem_biUnion.mpr ⟨i,hi,m⟩
    refine le_trans ?_ (card_le_card sub)
    have bu : t.card ≤ 3 := by simpa using card_le_univ t
    unfold P
    rw [card_powersetCard]
    exact bu.trans ((show 3 ≤ (3 : ℕ).choose 2 from by decide).trans (Nat.choose_le_choose 2 cap))
  have small (i) (h : i ∈ t) : (U i).card = 2 :=
    le_antisymm (Nat.le_of_not_lt (fun gt => big ⟨i,h,gt⟩)) (len i)
  apply card_le_card_of_injOn U
  · intro i hi
    exact mem_biUnion.mpr ⟨i,hi,mem_powersetCard.mpr ⟨Subset.rfl,small i hi⟩⟩
  · intro i hi j _ eq
    by_contra ne
    exact diff i j ne (small i hi) eq

theorem Flex.shrink (u : Flex A B C) :
    ∃ X Y Z : Box, X ⊆ A ∧ Y ⊆ B ∧ Z ⊆ C ∧
      X.card = 2 ∧ Y.card = 2 ∧ Z.card = 2 ∧ X ≠ Y ∧ Y ≠ Z ∧ X ≠ Z := by
  let U : Fin 3 → Box := fun i => if i = 0 then A else if i = 1 then B else C
  have len (i) : 2 ≤ (U i).card := by
    fin_cases i
    · exact u.one
    · exact u.two
    · exact u.thr
  have diff (i j) (ne : i ≠ j) : Separate (U i) (U j) := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl ne
    · exact u.first
    · exact u.ends
    · exact u.first.symm
    · exact absurd rfl ne
    · exact u.last
    · exact u.ends.symm
    · exact u.last.symm
    · exact absurd rfl ne
  obtain ⟨g,inj,ok⟩ := choosePairs U len diff
  exact ⟨g 0,g 1,g 2,(ok 0).1,(ok 1).1,(ok 2).1,(ok 0).2,(ok 1).2,(ok 2).2,
    inj.ne (by decide),inj.ne (by decide),inj.ne (by decide)⟩


/-- A forced agreement among the first two leaves of a star. -/
theorem star_hit (z : No {p,a} {p,b} {p,c} D E F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (pa : p ≠ a) (pb : p ≠ b) (pc : p ≠ c)
    (t : Pick D E F d e f) : d = a ∨ e = b := by
  have u := z (a := a) (b := b) (c := c) ⟨by simp,by simp,by simp,ab,ac,bc⟩ t
  have v := z (a := a) (b := b) (c := p)
    ⟨by simp,by simp,by simp,ab,pa.symm,pb.symm⟩ t
  by_contra h
  have one : c = f := by grind
  have two : p = f := by grind
  exact pc (two.trans one.symm)

theorem star_branch (z : No {p,a} {p,b} {p,c} D E F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (pa : p ≠ a) (pb : p ≠ b) (pc : p ≠ c)
    (u : Flex D E F)
    (md : d ∈ D) (da : d ≠ a) (me : e ∈ E) (eb : e ≠ b) (de : d ≠ e) :
    F = {d,e} := by
  apply large_pair u.thr
  intro f mf
  by_contra out
  simp only [mem_insert,mem_singleton,not_or] at out
  have q := star_hit z ab ac bc pa pb pc
    (d := d) (e := e) (f := f) ⟨md,me,mf,de,Ne.symm out.1,Ne.symm out.2⟩
  exact eb (q.resolve_left da)

theorem star_equal (z : No {p,a} {p,b} {p,c} D E F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (pa : p ≠ a) (pb : p ≠ b) (pc : p ≠ c)
    (u : Flex D E F)
    (md : d ∈ D) (da : d ≠ a) (me : e ∈ E) (eb : e ≠ b) : d = e := by
  by_contra de
  have pair := star_branch z ab ac bc pa pb pc u md da me eb de
  obtain ⟨f,mf,fc⟩ := exists_mem_ne u.thr c
  have choices : f = d ∨ f = e := by simpa only [pair,mem_insert,mem_singleton] using mf
  rcases choices with rfl|rfl
  · have eq := star_branch z.ab.bc bc ab.symm ac.symm pb pc pa u.ab.bc
      me eb mf fc (Ne.symm de)
    apply u.ends ((eq ▸ card_pair (Ne.symm de)))
    rw [eq,pair,pair_comm]
  · have eq := star_branch z.bc ac ab bc.symm pa pc pb u.bc
      md da mf fc de
    exact u.last (eq ▸ card_pair de) (eq.trans pair.symm)

theorem star_bottom (z : No {p,a} {p,b} {p,c} D E F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (pa : p ≠ a) (pb : p ≠ b) (pc : p ≠ c)
    (u : Flex D E F) :
    ∃ q, q ≠ a ∧ q ≠ b ∧ q ≠ c ∧ D = {q,a} ∧ E = {q,b} ∧ F = {q,c} := by
  obtain ⟨q,mq,qa⟩ := exists_mem_ne u.one a
  obtain ⟨e,me,eb⟩ := exists_mem_ne u.two b
  obtain ⟨f,mf,fc⟩ := exists_mem_ne u.thr c
  have st {g h} (gD : g ∈ D) (ga : g ≠ a) (hE : h ∈ E) (hb : h ≠ b) :=
    star_equal z ab ac bc pa pb pc u gD ga hE hb
  have en {g h} (gD : g ∈ D) (ga : g ≠ a) (hF : h ∈ F) (hc : h ≠ c) :=
    star_equal z.bc ac ab bc.symm pa pc pb u.bc gD ga hF hc
  have qe := st mq qa me eb
  have qf := en mq qa mf fc
  subst e f
  refine ⟨q,qa,eb,fc,large_pair u.one ?_,large_pair u.two ?_,large_pair u.thr ?_⟩
  · intro d md
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_right.mpr (fun da => st md da me eb)
  · intro d md
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_right.mpr (fun db => (st mq qa md db).symm)
  · intro d md
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_right.mpr (fun dc => (en mq qa md dc).symm)


/-- On the path ab,bc,cd any bottom representative missing the initial
leaf must use b,d on its remaining two edges. -/
theorem path_hit (u : No {a,b} {b,c} {c,d} D E F)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (sel : Pick D E F x y z) (xa : x ≠ a) : y = b ∧ z = d := by
  have h₁ := u (a := a) (b := b) (c := c) ⟨by simp,by simp,by simp,ab,ac,bc⟩ sel
  have h₂ := u (a := a) (b := b) (c := d) ⟨by simp,by simp,by simp,ab,ad,bd⟩ sel
  have h₃ := u (a := a) (b := c) (c := d) ⟨by simp,by simp,by simp,ac,ad,cd⟩ sel
  grind

theorem path_first (u : No {a,b} {b,c} {c,d} D E F)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (t : Flex D E F) : D = {a,c} := by
  have rev : No {d,c} {c,b} {b,a} F E D := by
    rw [pair_comm d c,pair_comm c b,pair_comm b a]
    exact u.ca
  obtain ⟨z,y,x,s,zd⟩ := t.ca.miss d
  have cy := (path_hit rev cd.symm bd.symm ad.symm bc.symm ac.symm ab.symm s zd).1
  have ce : c ∈ E := cy ▸ s.2.1
  apply large_pair t.one
  intro v mv
  by_contra out
  simp only [mem_insert,mem_singleton,not_or] at out
  obtain ⟨w,r,f⟩ := t.fill mv
  obtain ⟨_,eq⟩ := path_hit u ab ac ad bc bd cd f out.1
  have bad := path_hit u ab ac ad bc bd cd (x := v) (y := c) (z := r)
    ⟨mv,ce,f.2.2.1,out.2,f.2.2.2.2.1,by rw [eq]; exact cd⟩ out.1
  exact bc bad.1.symm

theorem path_bottom (u : No {a,b} {b,c} {c,d} D E F)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (t : Flex D E F) :
    D = {a,c} ∧ E = {b,c} ∧ F = {b,d} := by
  have hd := path_first u ab ac ad bc bd cd t
  have rev : No {d,c} {c,b} {b,a} F E D := by
    rw [pair_comm d c,pair_comm c b,pair_comm b a]
    exact u.ca
  have hf : F = {b,d} :=
    (path_first rev cd.symm bd.symm ad.symm bc.symm ac.symm ab.symm t.ca).trans
      (pair_comm _ _)
  refine ⟨hd,large_pair t.two ?_,hf⟩
  intro y my
  by_contra out
  simp only [mem_insert,mem_singleton,not_or] at out
  exact out.1 (path_hit u ab ac ad bc bd cd (x := c) (y := y) (z := b)
    ⟨by simp [hd],my,by simp [hf],Ne.symm out.2,bc.symm,out.1⟩ ac.symm).1


theorem triangle_hit (u : No {a,b} {b,c} {c,a} D E F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (sel : Pick D E F x y z) :
    (x = a ∧ y = c) ∨ (y = b ∧ z = a) ∨ (x = b ∧ z = c) := by
  have h₁ := u (a := a) (b := b) (c := c) ⟨by simp,by simp,by simp,ab,ac,bc⟩ sel
  have h₂ := u (a := b) (b := c) (c := a)
    ⟨by simp,by simp,by simp,bc,ab.symm,ac.symm⟩ sel
  have h₃ := sel.2.2.2
  grind

/-- An outside name is impossible even if only the top row has been shrunk. -/
theorem triangle_sub (u : No {a,b} {b,c} {c,a} D E F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (t : Flex D E F) : D ⊆ {a,b,c} := by
  intro x mx
  by_contra out
  simp only [mem_insert,mem_singleton,not_or] at out
  obtain ⟨y,z,fit⟩ := t.fill mx
  have yz := triangle_hit u ab ac bc fit
  have yb : y = b := by grind
  have za : z = a := by grind
  subst y z
  obtain ⟨d,md,dx⟩ := exists_mem_ne t.one x
  obtain ⟨e,me,eb⟩ := exists_mem_ne t.two b
  obtain ⟨f,mf,fa⟩ := exists_mem_ne t.thr a
  have rule {r s t} (mr : r ∈ D) (ms : s ∈ E) (mt : t ∈ F) :
      r = s ∨ r = t ∨ s = t ∨
      (r = a ∧ s = c) ∨ (s = b ∧ t = a) ∨ (r = b ∧ t = c) := by
    refine or_iff_not_imp_left.mpr fun rs => or_iff_not_imp_left.mpr fun rt =>
      or_iff_not_imp_left.mpr fun st => ?_
    exact triangle_hit u ab ac bc (x := r) (y := s) (z := t) ⟨mr,ms,mt,rs,rt,st⟩
  have h₁ := rule mx me fit.2.2.1
  have h₂ := rule mx fit.2.1 mf
  have h₃ := rule mx me mf
  have h₄ := rule md me fit.2.2.1
  have h₅ := rule md fit.2.1 mf
  have h₆ := rule md me mf
  grind

theorem triangle_first (u : No {a,b} {b,c} {c,a} D E F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (t : Flex D E F) (miss : a ∉ D) :
    D = {b,c} ∧ E = {a,b} ∧ F = {c,a} := by
  have subD := triangle_sub u ab ac bc t
  have subE := triangle_sub u.ab.bc bc ab.symm ac.symm t.ab.bc
  have subF := triangle_sub u.bc.ab ac.symm bc.symm ab t.bc.ab
  have hd : D = {b,c} := by
    apply large_pair t.one
    intro x hx
    exact (mem_insert.mp (subD hx)).resolve_left (fun h => miss (h ▸ hx))
  have ae : a ∈ E := by
    by_contra no
    have eq : E = {b,c} := by
      apply large_pair t.two
      intro x hx
      have h := subE hx
      simp only [mem_insert,mem_singleton] at h ⊢
      grind
    exact t.first (hd ▸ card_pair bc) (hd.trans eq.symm)
  have af : a ∈ F := by
    by_contra no
    have eq : F = {b,c} := by
      apply large_pair t.thr
      intro x hx
      have h := subF hx
      simp only [mem_insert,mem_singleton] at h ⊢
      grind
    exact t.ends (hd ▸ card_pair bc) (hd.trans eq.symm)
  have ce : c ∉ E := by
    intro ce
    have bad := triangle_hit u ab ac bc (x := b) (y := c) (z := a)
      ⟨by simp [hd],ce,af,bc,ab.symm,ac.symm⟩
    grind
  have bf : b ∉ F := by
    intro bf
    have bad := triangle_hit u ab ac bc (x := c) (y := a) (z := b)
      ⟨by simp [hd],ae,bf,ac.symm,bc.symm,ab⟩
    grind
  refine ⟨hd,large_pair t.two ?_,large_pair t.thr ?_⟩
  · intro x hx
    have h := subE hx
    simp only [mem_insert,mem_singleton] at h ⊢
    grind
  · intro x hx
    have h := subF hx
    simp only [mem_insert,mem_singleton] at h ⊢
    grind

theorem triangle_bottom (u : No {a,b} {b,c} {c,a} D E F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (t : Flex D E F) :
    (D = {b,c} ∧ E = {a,b} ∧ F = {c,a}) ∨
    (E = {c,a} ∧ F = {b,c} ∧ D = {a,b}) ∨
    (F = {a,b} ∧ D = {c,a} ∧ E = {b,c}) := by
  by_cases da : a ∈ D
  · by_cases eb : b ∈ E
    · right
      right
      apply triangle_first u.bc.ab ac.symm bc.symm ab t.bc.ab
      intro fc
      have bad := triangle_hit u ab ac bc (x := a) (y := b) (z := c)
        ⟨da,eb,fc,ab,ac,bc⟩
      grind
    · exact .inr (.inl (triangle_first u.ab.bc bc ab.symm ac.symm t.ab.bc eb))
  · exact .inl (triangle_first u ab ac bc t da)


abbrev sig (A D : Box) : Box × Box := (A \ D, D \ A)

/-- The middle column agrees, while the first and third exchange b and c. -/
def Link (A B C D E F : Box) : Prop :=
  ∃ b c : ℕ, b ≠ c ∧ sig A D = ({b},{c}) ∧ B = {b,c} ∧ E = {b,c} ∧
    sig C F = ({c},{b})

theorem Link.ca (u : Link A B C D E F) : Link C B A F E D := by
  obtain ⟨r,s,ne,ad,b,e,cf⟩ := u
  exact ⟨s,r,ne.symm,cf,b.trans (pair_comm _ _),e.trans (pair_comm _ _),ad⟩

def Form (A B C D E F : Box) : Prop :=
  (sig A D = sig B E ∧ sig A D = sig C F) ∨
  Link A B C D E F ∨ Link B A C E D F ∨ Link A C B D F E

structure Bottom (A B C D E F : Box) : Prop where
  one : D.card = 2
  two : E.card = 2
  thr : F.card = 2
  form : Form A B C D E F

theorem Bottom.ab (u : Bottom A B C D E F) : Bottom B A C E D F := by
  refine ⟨u.two,u.one,u.thr,?_⟩
  rcases u.form with ⟨r,s⟩|h|h|h
  · exact .inl ⟨r.symm,r.symm.trans s⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr h.ca))

theorem Bottom.bc (u : Bottom A B C D E F) : Bottom A C B D F E := by
  refine ⟨u.one,u.thr,u.two,?_⟩
  rcases u.form with ⟨r,s⟩|h|h|h
  · exact .inl ⟨s,r⟩
  · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inl h.ca))
  · exact .inr (.inl h)

theorem bottom_star (u : No {p,a} {p,b} {p,c} D E F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (pa : p ≠ a) (pb : p ≠ b) (pc : p ≠ c)
    (t : Flex D E F) : Bottom {p,a} {p,b} {p,c} D E F := by
  obtain ⟨q,qa,qb,qc,rfl,rfl,rfl⟩ := star_bottom u ab ac bc pa pb pc t
  refine ⟨card_pair qa,card_pair qb,card_pair qc,.inl ?_⟩
  constructor <;> apply Prod.ext <;> ext x <;> simp only [mem_sdiff,
    mem_insert,mem_singleton] <;> grind

theorem bottom_cross (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Bottom {a,b} {b,c} {c,d} {a,c} {b,c} {b,d} := by
  refine ⟨card_pair ac,card_pair bc,card_pair bd,.inr (.inl ⟨b,c,bc,?_,rfl,rfl,?_⟩)⟩
  all_goals
    apply Prod.ext <;> ext x <;> simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind

theorem bottom_path (u : No {a,b} {b,c} {c,d} D E F)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (t : Flex D E F) :
    Bottom {a,b} {b,c} {c,d} D E F := by
  obtain ⟨rfl,rfl,rfl⟩ := path_bottom u ab ac ad bc bd cd t
  exact bottom_cross ab ac bc bd cd

theorem bottom_triangle (u : No {a,b} {b,c} {c,a} D E F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (t : Flex D E F) :
    Bottom {a,b} {b,c} {c,a} D E F := by
  rcases triangle_bottom u ab ac bc t with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have h := (bottom_cross ab.symm bc ac ab bc.symm).bc
    simpa only [pair_comm c b,pair_comm b a,pair_comm a c] using h
  · have h := (bottom_cross bc.symm ac.symm ab.symm bc ac).ab
    simpa only [pair_comm c b,pair_comm b a,pair_comm a c] using h
  · have h := bottom_cross ab ac bc ab.symm ac.symm
    simpa only [pair_comm c b,pair_comm b a,pair_comm a c] using h


theorem other_of_pair (h : A.card = 2) (m : a ∈ A) :
    ∃ b, a ≠ b ∧ A = {a,b} := by
  obtain ⟨b,mb,ne⟩ := exists_mem_ne h.ge a
  have sub : ({a,b} : Box) ⊆ A := by
    intro c mc
    simp only [mem_insert,mem_singleton] at mc
    rcases mc with rfl|rfl
    · exact m
    · exact mb
  exact ⟨b,ne.symm,(eq_of_subset_of_card_le sub (by rw [h,card_pair ne.symm])).symm⟩

theorem pair_join (u : No {p,a} {p,b} C D E F) (pa : p ≠ a)
    (pb : p ≠ b) (ab : a ≠ b) (size : C.card = 2) (no : p ∉ C)
    (m : b ∈ C) (t : Flex D E F) : Bottom {p,a} {p,b} C D E F := by
  obtain ⟨d,bd,rfl⟩ := other_of_pair size m
  have pd : p ≠ d := by
    rintro rfl
    exact no (by simp)
  rw [pair_comm p a] at u ⊢
  by_cases eq : a = d
  · subst d
    exact bottom_triangle u pa.symm ab pb t
  exact bottom_path u pa.symm ab eq pb pd bd t

theorem joined (u : No A B C D E F) (aa : A.card = 2) (bb : B.card = 2)
    (cc : C.card = 2) (ne : A ≠ B) (nf : B ≠ C) (ng : A ≠ C)
    (m : p ∈ A) (n : p ∈ B) (t : Flex D E F) : Bottom A B C D E F := by
  obtain ⟨a,pa,rfl⟩ := other_of_pair aa m
  obtain ⟨b,pb,rfl⟩ := other_of_pair bb n
  have ab : a ≠ b := by
    rintro rfl
    exact ne rfl
  by_cases pc : p ∈ C
  · obtain ⟨c,pc',rfl⟩ := other_of_pair cc pc
    exact bottom_star u ab (fun eq => ng (by rw [eq])) (fun eq => nf (by rw [eq]))
      pa pb pc' t
  by_cases bc : b ∈ C
  · exact pair_join u pa pb ab cc pc bc t
  by_cases ac : a ∈ C
  · exact (pair_join u.ab pb pa ab.symm cc pc ac t.ab).ab
  obtain ⟨x,y,z,r,xa⟩ := t.miss a
  obtain ⟨c,mc,cz⟩ := exists_mem_ne cc.ge z
  have cp : p ≠ c := fun eq => pc (eq.symm ▸ mc)
  have ca : a ≠ c := fun eq => ac (eq.symm ▸ mc)
  have cb : b ≠ c := fun eq => bc (eq.symm ▸ mc)
  have h₁ := u (a := a) (b := b) (c := c)
    ⟨by simp,by simp,mc,ab,ca,cb⟩ r
  have h₂ := u (a := a) (b := p) (c := c)
    ⟨by simp,by simp,mc,pa.symm,ca,cp⟩ r
  grind

theorem pairs_form (u : No A B C D E F) (aa : A.card = 2) (bb : B.card = 2)
    (cc : C.card = 2) (ne : A ≠ B) (nf : B ≠ C) (ng : A ≠ C)
    (t : Flex D E F) : Bottom A B C D E F := by
  by_cases ab : ∃ p ∈ A, p ∈ B
  · obtain ⟨p,m,n⟩ := ab
    exact joined u aa bb cc ne nf ng m n t
  by_cases ac : ∃ p ∈ A, p ∈ C
  · obtain ⟨p,m,n⟩ := ac
    exact (joined u.bc aa cc bb ng nf.symm ne m n t.bc).bc
  by_cases bc : ∃ p ∈ B, p ∈ C
  · obtain ⟨p,m,n⟩ := bc
    exact (joined u.ab.bc bb cc aa nf ng.symm ne.symm m n t.ab.bc).bc.ab
  obtain ⟨x,y,z,r,_⟩ := t.miss 0
  obtain ⟨a,ma,ax⟩ := exists_mem_ne aa.ge x
  obtain ⟨b,mb,byy⟩ := exists_mem_ne bb.ge y
  obtain ⟨c,mc,cz⟩ := exists_mem_ne cc.ge z
  have h₁ : a ≠ b := fun eq => ab ⟨a,ma,eq.symm ▸ mb⟩
  have h₂ : a ≠ c := fun eq => ac ⟨a,ma,eq.symm ▸ mc⟩
  have h₃ : b ≠ c := fun eq => bc ⟨b,mb,eq.symm ▸ mc⟩
  have h := u (a := a) (b := b) (c := c) ⟨ma,mb,mc,h₁,h₂,h₃⟩ r
  grind

theorem lower_sizes (u : No A B C D E F) (s : Flex A B C) (t : Flex D E F) :
    D.card = 2 ∧ E.card = 2 ∧ F.card = 2 := by
  obtain ⟨X,Y,Z,x,y,z,xx,yy,zz,xy,yz,xz⟩ := s.shrink
  have r := pairs_form (u.cut x y z) xx yy zz xy yz xz t
  exact ⟨r.one,r.two,r.thr⟩

theorem no_flexible (u : No A B C D E F) (s : Flex A B C) (t : Flex D E F) :
    A.card = 2 ∧ B.card = 2 ∧ C.card = 2 ∧ D.card = 2 ∧ E.card = 2 ∧ F.card = 2 ∧
    Form A B C D E F := by
  obtain ⟨xx,yy,zz⟩ := lower_sizes u.swap t s
  have r := pairs_form u xx yy zz (s.first xx) (s.last yy) (s.ends xx) t
  exact ⟨xx,yy,zz,r.one,r.two,r.thr,r.form⟩

#print axioms choosePairs
#print axioms Flex.fill
#print axioms star_bottom
#print axioms path_bottom
#print axioms triangle_bottom
#print axioms no_flexible


def Forced (A B C D E F : Box) : Prop :=
  B.card = 2 ∧ B = C ∧ E.card = 2 ∧ E = F ∧ ∃ p, A \ B = {p} ∧ D \ E = {p}

def Tight (A B C : Box) : Prop := A.card = 2 ∧ A = B ∧ A = C

theorem Forced.swap (u : Forced A B C D E F) : Forced D E F A B C := by
  obtain ⟨b,bc,e,ef,p,h,k⟩ := u
  exact ⟨e,ef,b,bc,p,k,h⟩

theorem Tight.ab (u : Tight A B C) : Tight B A C :=
  ⟨u.2.1 ▸ u.1,u.2.1.symm,u.2.1.symm.trans u.2.2⟩

theorem Tight.ca (u : Tight A B C) : Tight C B A :=
  ⟨u.2.2 ▸ u.1,u.2.2.symm.trans u.2.1,u.2.2.symm⟩

theorem free_mem (h : 2 ≤ A.card) (k : B.card = 2) (ne : A ≠ B) : ∃ p ∈ A, p ∉ B := by
  have sub : ¬ A ⊆ B := fun le => ne (eq_of_subset_of_card_le le (k.le.trans h))
  obtain ⟨p,mem⟩ := sdiff_nonempty.mpr sub
  exact ⟨p,mem_sdiff.mp mem⟩

theorem force_hit (u : No A B B D E F) (sz : B.card = 2) (ap : p ∈ A)
    (bp : p ∉ B) (sel : Pick D E F x y z) : p = x := by
  obtain ⟨b,c,bc,rfl⟩ := card_eq_two.mp sz
  simp only [mem_insert,mem_singleton,not_or] at bp
  have h₁ := u (a := p) (b := b) (c := c)
    ⟨ap,by simp,by simp,bp.1,bp.2,bc⟩ sel
  have h₂ := u (a := p) (b := c) (c := b)
    ⟨ap,by simp,by simp,bp.2,bp.1,bc.symm⟩ sel
  have h₃ := sel.2.2.2.2.2
  grind

theorem pair_pick (h : B.card = 2) (ap : p ∈ A) (bp : p ∉ B) :
    ∃ b c, Pick A B B p b c := by
  obtain ⟨b,c,bc,rfl⟩ := card_eq_two.mp h
  simp only [mem_insert,mem_singleton,not_or] at bp
  exact ⟨b,c,ap,by simp,by simp,bp.1,bp.2,bc⟩

theorem repeated (u : No A B C D E F) (aa : 2 ≤ A.card)
    (dd : 2 ≤ D.card) (ee : 2 ≤ E.card) (ff : 2 ≤ F.card)
    (sz : B.card = 2) (same : B = C) :
    Tight A B C ∨ Tight D E F ∨ Forced A B C D E F := by
  subst C
  by_cases eq : A = B
  · subst A
    exact .inl ⟨sz,rfl,rfl⟩
  obtain ⟨p,ap,bp⟩ := free_mem aa sz eq
  obtain ⟨d,md,dp⟩ := exists_mem_ne dd p
  have fail : ¬ ∃ e f, Pick D E F d e f := by
    rintro ⟨e,f,s⟩
    exact dp (force_hit u sz ap bp s).symm
  obtain ⟨se,ef,_⟩ := complete_or_pair ee ff md fail
  subst F
  by_cases de : D = E
  · subst D
    exact .inr (.inl ⟨se,rfl,rfl⟩)
  obtain ⟨q,mq,nq⟩ := free_mem dd se de
  obtain ⟨e,f,low⟩ := pair_pick se mq nq
  have pq := force_hit u sz ap bp low
  subst q
  refine .inr (.inr ⟨sz,rfl,se,rfl,p,?_,?_⟩)
  · ext x
    simp only [mem_sdiff,mem_singleton]
    exact ⟨fun h => force_hit u sz h.1 h.2 low,fun eq => eq.symm ▸ And.intro ap bp⟩
  · ext x
    simp only [mem_sdiff,mem_singleton]
    constructor
    · intro h
      obtain ⟨e,f,pick⟩ := pair_pick se h.1 h.2
      exact (force_hit u sz ap bp pick).symm
    · intro eq
      exact eq.symm ▸ And.intro mq nq

def Constraint (A B C D E F : Box) : Prop :=
  Tight A B C ∨ Tight D E F ∨ Forced A B C D E F ∨
  Forced B A C E D F ∨ Forced C B A F E D

theorem Constraint.swap (u : Constraint A B C D E F) : Constraint D E F A B C := by
  rcases u with h|h|h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inl h.swap))
  · exact .inr (.inr (.inr (.inl h.swap)))
  · exact .inr (.inr (.inr (.inr h.swap)))

theorem loose_or_constrained (u : No A B C D E F)
    (aa : 2 ≤ A.card) (bb : 2 ≤ B.card) (cc : 2 ≤ C.card)
    (dd : 2 ≤ D.card) (ee : 2 ≤ E.card) (ff : 2 ≤ F.card) :
    Flex A B C ∨ Constraint A B C D E F := by
  by_cases h : Separate B C
  · by_cases g : Separate A C
    · by_cases j : Separate B A
      · exact .inl ⟨aa,bb,cc,j.symm,h,g⟩
      unfold Separate at j
      push Not at j
      rcases repeated u.ca cc ff ee dd j.1 j.2 with r|r|r
      · exact .inr (.inl r.ca)
      · exact .inr (.inr (.inl r.ca))
      · exact .inr (.inr (.inr (.inr (.inr r))))
    unfold Separate at g
    push Not at g
    rcases repeated u.ab bb ee dd ff g.1 g.2 with r|r|r
    · exact .inr (.inl r.ab)
    · exact .inr (.inr (.inl r.ab))
    · exact .inr (.inr (.inr (.inr (.inl r))))
  unfold Separate at h
  push Not at h
  rcases repeated u aa dd ee ff h.1 h.2 with r|r|r
  · exact .inr (.inl r)
  · exact .inr (.inr (.inl r))
  · exact .inr (.inr (.inr (.inl r)))

theorem classify (u : No A B C D E F)
    (aa : 2 ≤ A.card) (bb : 2 ≤ B.card) (cc : 2 ≤ C.card)
    (dd : 2 ≤ D.card) (ee : 2 ≤ E.card) (ff : 2 ≤ F.card) :
    Constraint A B C D E F ∨
    (A.card = 2 ∧ B.card = 2 ∧ C.card = 2 ∧ D.card = 2 ∧ E.card = 2 ∧ F.card = 2 ∧
      Form A B C D E F) := by
  rcases loose_or_constrained u aa bb cc dd ee ff with r|r
  · rcases loose_or_constrained u.swap dd ee ff aa bb cc with s|s
    · exact .inr (no_flexible u r s)
    · exact .inl s.swap
  · exact .inl r

#print axioms repeated
#print axioms classify

end U3DiffSDR
