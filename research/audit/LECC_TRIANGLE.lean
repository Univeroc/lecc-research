import LECC_STAR_VARY
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.FinCases

/-!
# Extension across a triangle

The lists on the three edges are A (01), B (02) and C (12).
If the three lists are different, then among any three possible colours
at port 0 one colour has at most one bad completion at the other two ports.
The quantification at ports 1 and 2 is over all natural numbers.
-/

open Finset
open scoped Classical
namespace LECC.Triangle

variable {A B C P : Finset ℕ} {x y z u v : ℕ}

def triple {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i = 0 then a else if i = 1 then b else c

def Select (A B C : Finset ℕ) :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem sdr (aa : A.Nonempty) (bb : B.Nonempty) (cc : C.Nonempty)
    (ab : 2 ≤ (A ∪ B).card) (ac : 2 ≤ (A ∪ C).card) (bc : 2 ≤ (B ∪ C).card)
    (abc : 3 ≤ (A ∪ B ∪ C).card) : Select A B C := by
  let t := triple A B C
  have pos : ∀ i, 1 ≤ (t i).card := by
    intro i
    fin_cases i
    · exact one_le_card.mpr aa
    · exact one_le_card.mpr bb
    · exact one_le_card.mpr cc
  have pair : ∀ i j, i ≠ j → 2 ≤ (t i ∪ t j).card := by
    intro i j ne
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | exact ab
      | exact ac
      | exact bc
      | rw [union_comm]; first | exact ab | exact ac | exact bc
  have hall (s : Finset (Fin 3)) : s.card ≤ (s.biUnion t).card := by
    have le : s.card ≤ 3 := by simpa using card_le_univ s
    by_cases z : s.card = 0
    · omega
    by_cases a : s.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp a
      simpa using pos i
    by_cases b : s.card = 2
    · obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp b
      rw [card_pair ne,biUnion_insert, singleton_biUnion]
      exact pair i j ne
    have e : s = {0,1,2} := by
      rw [eq_univ_of_card s (by simp; omega)]
      decide
    rw [e,biUnion_insert,biUnion_insert,singleton_biUnion,← union_assoc]
    exact abc
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f 0,mem 0,f 1,mem 1,f 2,mem 2,inj.ne (by decide),inj.ne (by decide),inj.ne (by decide)⟩

def rest (A : Finset ℕ) (x y : ℕ) := A \ {x,y}

@[simp] theorem restMem {a : ℕ} : a ∈ rest A x y ↔ a ∈ A ∧ a ≠ x ∧ a ≠ y := by
  simp [rest]

theorem restSwap (A : Finset ℕ) (x y : ℕ) : rest A x y = rest A y x := by
  ext i
  simp only [restMem,and_comm,and_assoc]

theorem pairBound (x y : ℕ) : ({x,y} : Finset ℕ).card ≤ 2 := by
  simpa using card_insert_le x ({y} : Finset ℕ)

theorem restNonempty (aa : A.card = 3) (x y : ℕ) : (rest A x y).Nonempty := by
  apply one_le_card.mp
  have le := card_le_card_sdiff_add_card (s := A) (t := {x,y})
  have := pairBound x y
  unfold rest
  omega

theorem plusTwo (aa : A.card = 3) (nx : x ∉ A) (y : ℕ) :
    2 ≤ (rest A x y).card := by
  have sub : A ⊆ insert y (rest A x y) := by
    intro i hi
    by_cases hi' : i = y
    · exact mem_insert.mpr (.inl hi')
    exact mem_insert.mpr (.inr (restMem.mpr ⟨hi,fun eq => nx (eq ▸ hi),hi'⟩))
  have := (card_le_card sub).trans (card_insert_le y _)
  omega

theorem gap (aa : A.card = 3) (bb : B.card = 3) (ne : A ≠ B) :
    ∃ a ∈ A, a ∉ B :=
  not_subset.mp (fun h => ne (eq_of_subset_of_card_le h (by omega)))

/-- A two-list Hall failure forces every colour in A but not B
to be the deletion at the nonshared end of A. -/
theorem pin (bb : B.card = 3) (ua : u ∈ A) (ub : u ∉ B)
    (low : (rest A x y ∪ rest B x z).card < 2) : u = y := by
  have xb : x ∈ B := by
    by_contra nx
    exact (not_le.mpr low) ((plusTwo bb nx z).trans (card_le_card subset_union_right))
  by_contra uy
  have ux : u ≠ x := fun h => ub (h.symm ▸ xb)
  obtain ⟨t,ht⟩ := restNonempty bb x z
  have eq := card_le_one.mp (show (rest A x y ∪ rest B x z).card ≤ 1 by omega)
    u (mem_union_left _ (restMem.mpr ⟨ua,ux,uy⟩)) t (mem_union_right _ ht)
  exact ub (eq.symm ▸ (restMem.mp ht).1)

def Fill (A B C : Finset ℕ) (x y z : ℕ) :=
  Select (rest A x y) (rest B x z) (rest C y z)

theorem enough (aa : A.card = 3) (bb : B.card = 3) (cc : C.card = 3)
    (ua : u ∈ A) (uc : u ∉ C) (ux : u ≠ x)
    (vb : v ∈ B) (vc : v ∉ C) (vx : v ≠ x)
    (ab : 2 ≤ (rest A x y ∪ rest B x z).card)
    (all : 3 ≤ (rest A x y ∪ rest B x z ∪ rest C y z).card) :
    Fill A B C x y z := by
  apply sdr (restNonempty aa x y) (restNonempty bb x z) (restNonempty cc y z) ab _ _ all
  · rw [restSwap A x y]
    exact le_of_not_gt fun low => ux (pin cc ua uc low)
  rw [restSwap B x z,restSwap C y z]
  exact le_of_not_gt fun low => vx (pin cc vb vc low)

#print axioms sdr
#print axioms enough

/-- Having five colours before the last two deletions settles the
three-list Hall inequality. -/
theorem five (cc : C.card = 3) (ua : u ∈ A) (uc : u ∉ C) (ux : u ≠ x)
    (vb : v ∈ B) (vc : v ∉ C) (vx : v ≠ x) (uv : u ≠ v) (y z : ℕ) :
    3 ≤ (rest A x y ∪ rest B x z ∪ rest C y z).card := by
  let U := insert u (insert v C)
  have hc : U.card = 5 := by
    rw [show U = insert u (insert v C) by rfl,card_insert_of_notMem (by simp [uc,uv]),
      card_insert_of_notMem vc,cc]
  have le := card_le_card_sdiff_add_card (s := U) (t := {y,z})
  have sub : U \ {y,z} ⊆ rest A x y ∪ rest B x z ∪ rest C y z := by
    intro i hi
    change i ∈ rest U y z at hi
    obtain ⟨hi,iy,iz⟩ := restMem.mp hi
    simp only [U,mem_insert] at hi
    simp only [mem_union,restMem]
    rcases hi with rfl|rfl|inside
    · exact .inl (.inl ⟨ua,ux,iy⟩)
    · exact .inl (.inr ⟨vb,vx,iz⟩)
    exact .inr ⟨inside,iy,iz⟩
  have := card_le_card sub
  have := pairBound y z
  omega

theorem firstCase (aa : A.card = 3) (bb : B.card = 3) (cc : C.card = 3)
    (ne : A ≠ B) (ua : u ∈ A) (uc : u ∉ C) (vb : v ∈ B) (vc : v ∉ C)
    (uv : u ≠ v) :
    ∃ a b : ℕ, ∀ x, x ∉ ({u,v} : Finset ℕ) →
      ∀ y z, ¬ Fill A B C x y z → y = a ∧ z = b := by
  obtain ⟨a,ha,na⟩ := gap aa bb ne
  obtain ⟨b,hb,nb⟩ := gap bb aa ne.symm
  refine ⟨a,b,?_⟩
  intro x nx y z bad
  have ux : u ≠ x := fun h => nx (by simp [h])
  have vx : v ≠ x := fun h => nx (by simp [h])
  have low : (rest A x y ∪ rest B x z).card < 2 :=
    lt_of_not_ge fun ab => bad (enough aa bb cc ua uc ux vb vc vx ab
      (five cc ua uc ux vb vc vx uv y z))
  exact ⟨(pin bb ha na low).symm,(pin aa hb nb (by rwa [union_comm])).symm⟩

/-- In a four-colour union, when x is not in A, a failure of the
three-list Hall inequality forces the other two boundary colours. -/
theorem narrow {a b : ℕ} (aa : A.card = 3) (nx : x ∉ A)
    (ac : a ∈ C) (na : a ∉ A) (sub : A ⊆ insert b B)
    (low : (rest A x y ∪ rest B x z ∪ rest C y z).card < 3) :
    y = b ∧ z = a := by
  let R := rest A x y ∪ rest B x z ∪ rest C y z
  have ty : ∀ m ∈ A, m ≠ y → m ∈ R := fun m hm ne =>
    mem_union_left _ (mem_union_left _ (restMem.mpr ⟨hm,fun eq => nx (eq ▸ hm),ne⟩))
  have force : z = a := by
    by_contra ne
    have ss : insert a A ⊆ insert y R := by
      intro i hi
      by_cases iy : i = y
      · exact mem_insert.mpr (.inl iy)
      apply mem_insert.mpr
      right
      rcases mem_insert.mp hi with rfl|hin
      · exact mem_union_right _ (restMem.mpr ⟨ac,iy,Ne.symm ne⟩)
      exact ty i hin iy
    have le := (card_le_card ss).trans (card_insert_le _ _)
    rw [card_insert_of_notMem na,aa] at le
    change R.card < 3 at low
    omega
  refine ⟨?_,force⟩
  by_contra ne
  have ss : A ⊆ R := by
    intro i hi
    by_cases iy : i = y
    · subst i
      have yb := (mem_insert.mp (sub hi)).resolve_left ne
      have yx : y ≠ x := fun eq => nx (eq ▸ hi)
      have yz : y ≠ z := fun eq => na ((eq.trans force) ▸ hi)
      exact mem_union_left _ (mem_union_right _ (restMem.mpr ⟨yb,yx,yz⟩))
    exact ty i hi iy
  exact (not_le.mpr low) (aa ▸ card_le_card ss)

theorem mirror (A B C : Finset ℕ) (x y z : ℕ) :
    Fill A B C x y z ↔ Fill B A C x z y := by
  unfold Fill Select
  rw [restSwap C y z]
  constructor <;> rintro ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ <;>
    exact ⟨b,hb,a,ha,c,hc,ab.symm,bc,ac⟩

theorem runNarrow (aa : A.card = 3) (bb : B.card = 3) (cc : C.card = 3)
    (ua : u ∈ A) (ub : u ∈ B) (uc : u ∉ C) (nx : x ∉ A)
    (sub : A ⊆ insert u C) (sub' : B ⊆ insert u C) :
    ∃ e f : ℕ, ∀ y z, ¬ Fill A B C x y z → y = e ∧ z = f := by
  obtain ⟨a,ha,na⟩ := gap cc aa (fun eq => uc (eq.symm ▸ ua))
  have one : ((insert u C) \ B).card = 1 := by
    rw [card_sdiff_of_subset sub',card_insert_of_notMem uc,cc,bb]
  obtain ⟨b,hb⟩ := card_eq_one.mp one
  have incl : A ⊆ insert b B := by
    intro i hi
    by_cases h : i ∈ B
    · exact mem_insert_of_mem h
    have mem : i ∈ (insert u C) \ B := mem_sdiff.mpr ⟨sub hi,h⟩
    rw [hb,mem_singleton] at mem
    exact mem_insert.mpr (.inl mem)
  refine ⟨b,a,?_⟩
  intro y z fail
  have ux : u ≠ x := fun h => nx (h ▸ ua)
  apply narrow aa nx ha na incl
  apply lt_of_not_ge
  exact fun enough3 => fail (enough aa bb cc ua uc ux ub uc ux
    ((plusTwo aa nx y).trans (card_le_card subset_union_left)) enough3)

#print axioms firstCase
#print axioms runNarrow

/-- The set of colours with two or more bad completions has size at most two.
The bound does not refer to any lists on the other two ports. -/
theorem exceptional (aa : A.card = 3) (bb : B.card = 3) (cc : C.card = 3)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) :
    ∃ X : Finset ℕ, X.card ≤ 2 ∧ ∀ x ∉ X, ∃ e f : ℕ,
      ∀ y z, ¬ Fill A B C x y z → y = e ∧ z = f := by
  by_cases two : ∃ i ∈ A, i ∉ C ∧ ∃ j ∈ B, j ∉ C ∧ i ≠ j
  · obtain ⟨i,ia,ic,j,jb,jc,ne⟩ := two
    obtain ⟨e,f,h⟩ := firstCase aa bb cc ab ia ic jb jc ne
    exact ⟨{i,j},pairBound i j,fun x nx => ⟨e,f,h x nx⟩⟩
  obtain ⟨i,ia,ic⟩ := gap aa cc ac
  obtain ⟨j,jb,jc⟩ := gap bb cc bc
  have eq : i = j := Classical.byContradiction fun ne => two ⟨i,ia,ic,j,jb,jc,ne⟩
  subst j
  have sub : A ⊆ insert i C := by
    intro l hl
    by_cases lc : l ∈ C
    · exact mem_insert_of_mem lc
    exact mem_insert.mpr (.inl (Classical.byContradiction fun ne => two ⟨l,hl,lc,i,jb,ic,ne⟩))
  have sub' : B ⊆ insert i C := by
    intro l hl
    by_cases lc : l ∈ C
    · exact mem_insert_of_mem lc
    exact mem_insert.mpr (.inl (Classical.byContradiction fun ne => two ⟨i,ia,ic,l,hl,lc,Ne.symm ne⟩))
  have small : (A ∩ B).card ≤ 2 := by
    obtain ⟨t,ht,nt⟩ := gap aa bb ab
    have lt : (A ∩ B).card < A.card := card_lt_card
      ((ssubset_iff_of_subset inter_subset_left).mpr ⟨t,ht,fun h => nt (mem_inter.mp h).2⟩)
    omega
  refine ⟨A ∩ B,small,?_⟩
  intro x hx
  by_cases xa : x ∈ A
  · have xb : x ∉ B := fun h => hx (mem_inter.mpr ⟨xa,h⟩)
    obtain ⟨e,f,h⟩ := runNarrow bb aa cc jb ia ic xb sub' sub
    exact ⟨f,e,fun y z bad => (h z y (fun ok => bad ((mirror ..).mpr ok))).symm⟩
  exact runNarrow aa bb cc ia jb ic xa sub sub'

theorem rare (aa : A.card = 3) (bb : B.card = 3) (cc : C.card = 3)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (large : 3 ≤ P.card) :
    ∃ x ∈ P, ∃ e f : ℕ, ∀ y z, ¬ Fill A B C x y z → y = e ∧ z = f := by
  obtain ⟨X,hx,g⟩ := exceptional aa bb cc ab ac bc
  obtain ⟨x,hp,nx⟩ := exists_mem_notMem_of_card_lt_card (show X.card < P.card by omega)
  exact ⟨x,hp,g x nx⟩

#print axioms exceptional
#print axioms rare

/-- Given a value d on the opposite edge, select the other two from
a common set where neither x nor d occurs. -/
theorem useOpposite {d : ℕ} {S : Finset ℕ} (dc : d ∈ rest C y z)
    (sub : S ⊆ rest A x d) (big : 2 ≤ S.card)
    (unequal : y ≠ z ∨ y ∉ S) : Fill A A C x y z := by
  obtain ⟨m,hm,n,hn,ne⟩ := one_lt_card.mp big
  obtain ⟨a,ha,b,hb,ay,bz,ab⟩ : ∃ a ∈ S, ∃ b ∈ S, a ≠ y ∧ b ≠ z ∧ a ≠ b := by
    by_cases my : m = y
    · have yz := unequal.resolve_right (fun h => h (my ▸ hm))
      exact ⟨n,hn,m,hm,fun eq => ne (my.trans eq.symm),my.symm ▸ yz,ne.symm⟩
    by_cases nz : n = z
    · have ny : n ≠ y := by
        intro eq
        rcases unequal with yz|out
        · exact yz (eq.symm.trans nz)
        exact out (eq ▸ hn)
      exact ⟨n,hn,m,hm,ny,fun eq => ne (eq.trans nz.symm),ne.symm⟩
    exact ⟨m,hm,n,hn,my,nz,ne⟩
  obtain ⟨inA,ax,ad⟩ := restMem.mp (sub ha)
  obtain ⟨inB,bx,bd⟩ := restMem.mp (sub hb)
  exact ⟨a,restMem.mpr ⟨inA,ax,ay⟩,b,restMem.mpr ⟨inB,bx,bz⟩,d,dc,ab,ad,bd⟩

theorem useDistinct {d : ℕ} (aa : A.card = 3) (dc : d ∈ rest C y z)
    (yz : y ≠ z) (pick : x ∉ A ∨ d ∉ A ∨ d = x) : Fill A A C x y z := by
  apply useOpposite dc (Subset.refl _) _ (.inl yz)
  rcases pick with h|h|h
  · exact plusTwo aa h d
  · rw [restSwap]
    exact plusTwo aa h x
  subst d
  have := card_insert_le x ({x} : Finset ℕ)
  have le := card_le_card_sdiff_add_card (s := A) (t := {x,x})
  simpa [rest,aa] using (show 2 ≤ (A \ {x,x}).card by
    simp only [insert_eq_of_mem (mem_singleton_self x),card_singleton] at le
    simp only [insert_eq_of_mem (mem_singleton_self x)]
    omega)

theorem offList (aa : A.card = 3) (cc : C.card = 3) (ac : A ≠ C)
    (nx : x ∉ A) (y z : ℕ) : Fill A A C x y z := by
  obtain ⟨d,dc⟩ := restNonempty cc y z
  by_cases yz : y ≠ z
  · exact useDistinct aa dc yz (.inl nx)
  by_cases ny : y ∉ A
  · apply useOpposite dc (Subset.refl _) (plusTwo aa nx d)
    exact Or.inr fun h => ny (restMem.mp h).1
  have ye : y ∈ A := Classical.byContradiction ny
  obtain ⟨t,ht,nt⟩ := gap cc aa ac.symm
  have ty : t ≠ y := fun eq => nt (eq.symm ▸ ye)
  have tz : t ≠ z := fun eq => ty (eq.trans (not_not.mp yz).symm)
  apply useOpposite (restMem.mpr ⟨ht,ty,tz⟩) (S := A.erase y)
  · intro i hi
    have inA := (mem_erase.mp hi).2
    exact restMem.mpr ⟨inA,fun e => nx (e ▸ inA),fun e => nt (e ▸ inA)⟩
  · rw [card_erase_of_mem ye,aa]
  exact Or.inr (notMem_erase _ _)

theorem allSame (aa : A.card = 3) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Fill A A A x y z := by
  by_cases hx : x ∈ A
  · exact useDistinct aa (restMem.mpr ⟨hx,xy,xz⟩) yz (.inr (.inr rfl))
  obtain ⟨t,ht⟩ := restNonempty aa y z
  exact useDistinct aa ht yz (.inl hx)

#print axioms offList
#print axioms allSame

end LECC.Triangle
