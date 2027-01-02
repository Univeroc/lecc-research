import LECC_U3_DIFF_NEIGHBOR

/-!
# A common color is the only possible source of column collisions
-/
noncomputable section
namespace U3DiffPrivate
open Finset
open scoped Classical
namespace Profile
namespace Exclusive
open Demand

variable {n : ℕ} {V : Table n} {a : ℕ} {i j : Col n}
    {L D : Lists n} {B N : Finset (Row n)} {b : Row n} {x : Word n}

def alone (V : Table n) (a : ℕ) : Table n := fun i => (V i).erase a

def distinctOn (V : Table n) (J : Finset (Col n)) :=
  ∃ f : Word n, Set.InjOn f ↑J ∧ ∀ j ∈ J, f j ∈ V j

def live (V : Table n) := n+1 ≤ (univ.biUnion V).card

def options (V : Table n) (a : ℕ) :=
  univ.filter (fun i => distinctOn (alone V a) univ ∨
    (a ∈ V i ∧ distinctOn (alone V a) (univ.erase i)))

def core (V : Table n) (a : ℕ) := univ.biUnion (alone V a)

theorem full_hall {J : Finset (Col n)}
    (largeLists : ∀ i, J.card ≤ (V i).card+1)
    (bad : ¬ distinctOn V J) : (J.biUnion V).card < J.card := by
  by_contra! cap
  apply bad
  apply sdr
  intro S sub
  by_cases eq : S = J
  · rwa [eq]
  have lt := card_lt_card (show S ⊂ J from
    ⟨sub,fun back => eq (Subset.antisymm sub back)⟩)
  rcases S.eq_empty_or_nonempty with rfl|⟨i,mi⟩
  · simp
  have inc : V i ⊆ S.biUnion V := fun _ fit => mem_biUnion.mpr ⟨i,mi,fit⟩
  have := card_le_card inc
  have limit := largeLists i
  omega

theorem cap_after_erase (V : Table n) (a : ℕ) (i : Col n) :
    (V i).card ≤ (alone V a i).card + 1 := by
  unfold alone
  by_cases hit : a ∈ V i
  · rw [card_erase_of_mem hit]
    omega
  rw [erase_eq_of_notMem hit]
  omega

theorem broken (size : large V) (bad : ¬ distinctOn (alone V a) (univ.erase i)) :
    ∃ W : Finset ℕ, W.card = n ∧ a ∈ W ∧ ∀ j, j ≠ i → V j = W := by
  have count : (univ.erase i).card = n := by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    omega
  have fail := full_hall (fun j => count.le.trans ((size j).trans
    (cap_after_erase V a j))) bad
  let A := (univ.erase i).biUnion (alone V a)
  let W := insert a A
  have upper : W.card ≤ n := (card_insert_le _ _).trans (fail.trans_eq count)
  have each (j) (ne : j ≠ i) : V j ⊆ W := by
    intro c mc
    by_cases same : c = a
    · exact mem_insert.mpr (.inl same)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne,mem_univ _⟩,
      mem_erase.mpr ⟨same,mc⟩⟩)
  have ne : (univ.erase i).Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt fail)
  obtain ⟨j,mj⟩ := ne
  have lower := (size j).trans (card_le_card (each j (mem_erase.mp mj).1))
  exact ⟨W,le_antisymm upper lower,mem_insert_self _ _,fun s diff =>
    eq_of_subset_of_card_le (each s diff) (upper.trans (size s))⟩

theorem unique (hn : 2 ≤ n) (size : large V) (good : live V)
    (first : ¬ distinctOn (alone V a) (univ.erase i))
    (second : ¬ distinctOn (alone V a) (univ.erase j)) : i = j := by
  by_contra diff
  obtain ⟨A,num,_,left⟩ := broken size first
  obtain ⟨C,_,_,right⟩ := broken size second
  have cap : ({i,j} : Finset (Col n)).card < (univ : Finset (Col n)).card := by
    rw [card_univ,Fintype.card_fin]
    have le := card_insert_le i ({j} : Finset (Col n))
    rw [card_singleton] at le
    omega
  obtain ⟨z,_,out⟩ := exists_mem_notMem_of_card_lt_card cap
  simp at out
  have eq := (left z out.1).symm.trans (right z out.2)
  have sub : univ.biUnion V ⊆ A := by
    intro c mc
    obtain ⟨v,_,fit⟩ := mem_biUnion.mp mc
    by_cases same : v = i
    · subst v
      rwa [eq,← right i diff]
    rwa [← left v same]
  have := good.trans (card_le_card sub)
  omega

theorem missing (hn : 2 ≤ n) (size : large V) (good : live V)
    (small : (options V a).card < n) (i : Col n) :
    distinctOn (alone V a) (univ.erase i) := by
  by_contra no
  obtain ⟨W,_,hit,all⟩ := broken size no
  have inc : univ.erase i ⊆ options V a := by
    intro j mj
    have diff := (mem_erase.mp mj).1
    refine mem_filter.mpr ⟨mem_univ _,.inr ⟨by rwa [all j diff],?_⟩⟩
    by_contra also
    exact diff (unique hn size good also no)
  have le := card_le_card inc
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
  omega

theorem visible (hn : 2 ≤ n) (size : large V) (good : live V)
    (small : (options V a).card < n) (hit : a ∈ V i) : i ∈ options V a :=
  mem_filter.mpr ⟨mem_univ _,.inr ⟨hit,missing hn size good small i⟩⟩

theorem private_size (hn : 2 ≤ n) (size : large V) (good : live V)
    (small : (options V a).card < n) : (core V a).card = n := by
  have inc : univ.biUnion V ⊆ insert a (core V a) := by
    intro z mz
    obtain ⟨i,_,fit⟩ := mem_biUnion.mp mz
    by_cases eq : z = a
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_erase.mpr ⟨eq,fit⟩⟩)
  have lower := good.trans ((card_le_card inc).trans (card_insert_le _ _))
  have no : ¬ distinctOn (alone V a) univ := by
    intro solved
    have sub : univ ⊆ options V a := fun _ _ => mem_filter.mpr ⟨mem_univ _,.inl solved⟩
    have cap := card_le_card sub
    rw [card_univ,Fintype.card_fin] at cap
    omega
  by_contra ne
  apply no
  apply sdr
  intro S _
  by_cases whole : S = univ
  · rw [whole,card_univ,Fintype.card_fin]
    change n+1 ≤ (core V a).card
    omega
  obtain ⟨i,_,out⟩ := exists_of_ssubset (show S ⊂ univ from
    ⟨subset_univ S,fun rev => whole (Subset.antisymm (subset_univ _) rev)⟩)
  obtain ⟨f,inj,fit⟩ := missing hn size good small i
  have sub : S ⊆ univ.erase i := fun j mj =>
    mem_erase.mpr ⟨fun eq => out (eq ▸ mj),mem_univ _⟩
  have inside : S.image f ⊆ S.biUnion (alone V a) := by
    intro z mz
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mz
    exact mem_biUnion.mpr ⟨j,mj,fit j (sub mj)⟩
  have le := card_le_card inside
  rwa [card_image_of_injOn (show Set.InjOn f ↑S from fun _ mr _ ms =>
    inj (sub mr) (sub ms))] at le

#print axioms missing
#print axioms private_size


theorem choose_row (option : i ∈ options V a) :
    ∃ f : Word n, Function.Injective f ∧ (∀ j, f j ∈ V j) ∧ ∀ j, f j = a → j = i := by
  rcases (mem_filter.mp option).2 with ⟨f,inj,fit⟩|⟨hit,f,inj,fit⟩
  · exact ⟨f,fun _ _ => inj (mem_univ _) (mem_univ _),
      fun j => (mem_erase.mp (fit j (mem_univ _))).2,
      fun j eq => ((mem_erase.mp (fit j (mem_univ _))).1 eq).elim⟩
  let g : Word n := fun j => if j = i then a else f j
  have correct (j) (diff : j ≠ i) : f j ∈ (V j).erase a :=
    fit j (mem_erase.mpr ⟨diff,mem_univ _⟩)
  have only (j) (same : g j = a) : j = i := by
    by_contra diff
    exact (mem_erase.mp (correct j diff)).1 (by simpa [g,diff] using same)
  refine ⟨g,?_,?_,only⟩
  · intro j l eq
    by_cases ji : j = i
    · subst j
      exact (only l (eq.symm.trans (ite_eq_left rfl))).symm
    by_cases li : l = i
    · subst l
      exact only j (eq.trans (ite_eq_left rfl))
    apply inj (mem_erase.mpr ⟨ji,mem_univ _⟩) (mem_erase.mpr ⟨li,mem_univ _⟩)
    simpa [g,ji,li] using eq
  intro j
  by_cases same : j = i
  · subst j
    simpa [g] using hit
  simpa [g,same] using (mem_erase.mp (correct j same)).2

def Only (L : Lists n) (N : Finset (Row n)) (a : ℕ) :=
  ∀ b ∈ N, ∀ r ∈ N, b ≠ r → ∀ i z, z ∈ L (b,i) → z ∈ L (r,i) → z = a

def choicesAt (L : Lists n) (x : Word n) (a : ℕ) (b : Row n) :=
  options (row (Residue L x) b) a

theorem select (single : Only L N a)
    (hall : ∀ B ⊆ N, B.card ≤ (B.biUnion (choicesAt L x a)).card) :
    Frequency.Accept L x N := by
  obtain ⟨g,diff,good⟩ := sdr N (choicesAt L x a) hall
  have each (b) : ∃ f : Word n, b ∈ N →
      Function.Injective f ∧ (∀ j, f j ∈ Residue L x (b,j)) ∧ ∀ j, f j = a → j = g b := by
    by_cases mb : b ∈ N
    · obtain ⟨f,inj,fit,only⟩ := choose_row (good b mb)
      exact ⟨f,fun _ => ⟨inj,fit,only⟩⟩
    exact ⟨0,fun yes => (mb yes).elim⟩
  choose f ok using each
  refine ⟨fun e => f e.1 e.2,fun b mb i => (ok b mb).2.1 i,
    fun b mb => (ok b mb).1,?_⟩
  intro i b mb r mr same
  change f b i = f r i at same
  by_contra ne
  have left := (mem_erase.mp ((ok b mb).2.1 i)).2
  have right := (mem_erase.mp ((ok r mr).2.1 i)).2
  rw [← same] at right
  have eq := single b mb r mr ne i _ left right
  have first := (ok b mb).2.2 i eq
  have second := (ok r mr).2.2 i (same.symm.trans eq)
  exact ne (diff mb mr (first.symm.trans second))

structure Blocked (L : Lists n) (x : Word n) (B : Finset (Row n)) (a : ℕ) : Prop where
  small : (B.biUnion (choicesAt L x a)).card < B.card
  ready : ∀ b ∈ B, live (row (Residue L x) b)
  size : ∀ b ∈ B, (core (row (Residue L x) b) a).card = n
  visible : ∀ b ∈ B, ∀ i, a ∈ Residue L x (b,i) → i ∈ B.biUnion (choicesAt L x a)

theorem failure (hn : 2 ≤ n) (size : Normalize.lengths L) (single : Only L N a)
    (bad : ¬ Frequency.Accept L x N) :
    (∃ b ∈ N, Fault L b x) ∨ ∃ B ⊆ N, Blocked L x B a := by
  by_cases ready : ∀ b ∈ N, live (row (Residue L x) b)
  · right
    have no : ¬ ∀ B ⊆ N, B.card ≤ (B.biUnion (choicesAt L x a)).card :=
      fun hall => bad (select single hall)
    push Not at no
    obtain ⟨B,sub,less⟩ := no
    have cap : B.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
    have small (b) (mb : b ∈ B) : (choicesAt L x a b).card < n := by
      have inc : choicesAt L x a b ⊆ B.biUnion (choicesAt L x a) :=
        fun _ fit => mem_biUnion.mpr ⟨b,mb,fit⟩
      exact (card_le_card inc).trans_lt (less.trans_le cap)
    have largeRow (b) : large (row (Residue L x) b) := fun i => erase_lower (size (b,i)) _
    refine ⟨B,sub,less,fun b mb => ready b (sub mb),?_,?_⟩
    · intro b mb
      exact private_size hn (largeRow b) (ready b (sub mb)) (small b mb)
    intro b mb i hit
    exact mem_biUnion.mpr ⟨b,mb,visible hn (largeRow b) (ready b (sub mb)) (small b mb) hit⟩
  push Not at ready
  obtain ⟨b,mb,no⟩ := ready
  let U := univ.biUnion (row (Residue L x) b)
  have cap : U.card ≤ n := Nat.le_of_lt_succ (lt_of_not_ge no)
  have inc (i) : Residue L x (b,i) ⊆ U :=
    fun _ fit => mem_biUnion.mpr ⟨i,mem_univ _,fit⟩
  have lower (i) : n ≤ (Residue L x (b,i)).card := erase_lower (size (b,i)) _
  exact .inl ⟨b,mb,U,le_antisymm cap ((lower 0).trans (card_le_card (inc 0))),
    fun i => eq_of_subset_of_card_le (inc i) (cap.trans (lower i))⟩

#print axioms choose_row
#print axioms select
#print axioms failure

open U3DiffOverlap.Rectangle
variable {y : Word n}
theorem restore (h : Normalize.lengths L) {W : Finset ℕ} (size : W.card = n)
    (f : ∀ i, Residue L x (b,i) = W) (i : Col n) :
    x i ∈ L (b,i) ∧ x i ∉ W ∧ L (b,i) = insert (x i) W := by
  have er : (L (b,i)).erase (x i) = W := f i
  have m : x i ∈ L (b,i) := by
    by_contra out
    rw [erase_eq_of_notMem out] at er
    have s := h (b,i)
    rw [er,size] at s
    omega
  exact ⟨m,by rw [← er]; exact notMem_erase _ _,by rw [← er,insert_erase m]⟩

theorem constant_fault (h : Normalize.lengths L) (k : Constant L b) (u : Fault L b x)
    (i j) : x i = x j := by
  obtain ⟨W,size,f⟩ := u
  obtain ⟨m,no,_⟩ := restore h size f i
  rw [k i j,(restore h size f j).2.2] at m
  exact (mem_insert.mp m).resolve_right no

theorem unique_fault (h : Normalize.lengths L) (k : ¬ Constant L b)
    (u : Fault L b x) (v : Fault L b y) : x = y := by
  obtain ⟨W,sw,fx⟩ := u
  obtain ⟨Z,sz,fy⟩ := v
  have sub : Z ⊆ W := by
    by_contra out
    obtain ⟨a,ma⟩ := sdiff_nonempty.mpr out
    obtain ⟨az,aw⟩ := mem_sdiff.mp ma
    have each (i) : L (b,i) = insert a W := by
      have m : a ∈ L (b,i) := by
        rw [(restore h sz fy i).2.2]
        exact mem_insert_of_mem az
      rw [(restore h sw fx i).2.2] at m ⊢
      rw [(mem_insert.mp m).resolve_right aw]
    exact k (fun i j => (each i).trans (each j).symm)
  have eq := eq_of_subset_of_card_le sub (sw.le.trans sz.ge)
  subst Z
  funext i
  obtain ⟨m,no,_⟩ := restore h sw fx i
  rw [(restore h sz fy i).2.2] at m
  exact (mem_insert.mp m).resolve_right no

theorem marks (h : Normalize.lengths L) :
    ∃ a : Row n → Word n, ∀ b ∈ marked L, ∀ x, Fault L b x → x = a b := by
  have ok (r) : ∃ z : Word n, r ∈ marked L → ∀ x, Fault L r x → x = z := by
    by_cases m : r ∈ marked L
    · obtain ⟨k,y,f⟩ := (mem_filter.mp m).2
      exact ⟨y,fun _ _ g => unique_fault h k g f⟩
    exact ⟨0,fun yes => (m yes).elim⟩
  choose a good using ok
  exact ⟨a,good⟩




def normal (L : Lists n) (x : Word n) (a : ℕ) (b : Row n) :=
  insert a (core (row (Residue L x) b) a)

theorem Blocked.num (h : Blocked L x B a) (mb : b ∈ B) :
    (normal L x a b).card = n+1 := by
  have out : a ∉ core (row (Residue L x) b) a := by
    intro hit
    obtain ⟨i,_,mi⟩ := mem_biUnion.mp hit
    exact notMem_erase _ _ mi
  unfold normal
  rw [card_insert_of_notMem out,h.size b mb]

theorem Blocked.inc (h : Blocked L x B a) (mb : b ∈ B) (i : Col n) :
    Residue L x (b,i) ⊆ normal L x a b := by
  have sz := h.size b mb
  intro z mz
  by_cases eq : z = a
  · exact mem_insert.mpr (.inl eq)
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_erase.mpr ⟨eq,mz⟩⟩)

theorem Blocked.two (h : Blocked L x B a) : 2 ≤ B.card := by
  obtain ⟨b,mb⟩ := card_pos.mp ((Nat.zero_le _).trans_lt h.small)
  have ne : (B.biUnion (choicesAt L x a)).Nonempty := by
    by_contra miss
    have sub : univ.biUnion (row (Residue L x) b) ⊆ core (row (Residue L x) b) a := by
      intro z mz
      obtain ⟨i,_,fit⟩ := mem_biUnion.mp mz
      have diff : z ≠ a := by
        intro eq
        subst z
        exact miss ⟨i,h.visible b mb i fit⟩
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_erase.mpr ⟨diff,fit⟩⟩
    have le := (h.ready b mb).trans (card_le_card sub)
    rw [h.size b mb] at le
    omega
  have pos := card_pos.mpr ne
  have le := h.small
  omega

theorem Blocked.shows (h : Blocked L x B a) (size : Normalize.lengths L)
    (sub : B ⊆ N) (single : Only L N a)
    (ne : x i ≠ a) : i ∈ B.biUnion (choicesAt L x a) := by
  by_contra out
  have all (b) (mb : b ∈ B) : x i ∈ L (b,i) := by
    by_contra no
    have inc : L (b,i) ⊆ core (row (Residue L x) b) a := by
      intro z mz
      have live : z ∈ Residue L x (b,i) := mem_erase.mpr
        ⟨fun eq => no (eq ▸ mz),mz⟩
      have diff : z ≠ a := by
        intro eq
        subst z
        exact out (h.visible b mb i live)
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_erase.mpr ⟨diff,live⟩⟩
    have le := card_le_card inc
    rw [size,h.size b mb] at le
    omega
  obtain ⟨r,mr,b,mb,diff⟩ := one_lt_card.mp h.two
  exact ne (single r (sub mr) b (sub mb) diff i _ (all r mr) (all b mb))

theorem Blocked.charged (h : Blocked L x B a) (size : Normalize.lengths L)
    (sub : B ⊆ N) (single : Only L N a)
    (mb : b ∈ B) (notConst : ¬ Constant L b) (fault : Fault L b y) :
    ∃ i ∈ B.biUnion (choicesAt L x a), x i ∈ L (b,i) ∧ x i ≠ a ∧ x i = y i := by
  let A := normal L x a b
  have num : A.card = n+1 := h.num mb
  have get (i) (same : x i = a) : L (b,i) = A := by
    apply eq_of_subset_of_card_le _ (num.le.trans (size (b,i)).ge)
    intro z mz
    by_cases eq : z = x i
    · exact mem_insert.mpr (.inl (eq.trans same))
    exact h.inc mb i (mem_erase.mpr ⟨eq,mz⟩)
  have someDiff : ∃ i, ¬ L (b,i) ⊆ A := by
    by_contra! none
    have all (j) := eq_of_subset_of_card_le (none j) (num.le.trans (size (b,j)).ge)
    exact notConst (fun i j => (all i).trans (all j).symm)
  obtain ⟨i,outside⟩ := someDiff
  obtain ⟨z,hit⟩ := sdiff_nonempty.mpr outside
  obtain ⟨fit,out⟩ := mem_sdiff.mp hit
  have eq : z = x i := by
    by_contra diff
    exact out (h.inc mb i (mem_erase.mpr ⟨diff,fit⟩))
  subst z
  have diff : x i ≠ a := by
    intro same
    exact out (mem_insert.mpr (.inl same))
  refine ⟨i,h.shows size sub single diff,fit,diff,?_⟩
  have few : (B.biUnion (choicesAt L x a)).card < (univ : Finset (Col n)).card := by
    have short := h.small
    have cap : B.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨j,_,absent⟩ := exists_mem_notMem_of_card_lt_card few
  have anchored := get j (by by_contra off; exact absent (h.shows size sub single off))
  obtain ⟨W,sz,all⟩ := fault
  rw [(restore size sz all i).2.2] at fit
  apply (mem_insert.mp fit).resolve_right
  intro inside
  apply out
  rw [← anchored,(restore size sz all j).2.2]
  exact mem_insert_of_mem inside

#print axioms marks
#print axioms Blocked.shows
#print axioms Blocked.charged


variable {E : Col n → Finset ℕ}

def Covers (L : Lists n) (N : Finset (Row n)) (E : Col n → Finset ℕ) :=
  ∀ b ∈ N, ∀ _ : b ∈ marked L, ∀ y, Fault L b y → ∀ i, y i ∈ E i

theorem Blocked.bound (h : Blocked L x B a) (size : Normalize.lengths L)
    (sub : B ⊆ N) (single : Only L N a) (cover : Covers L N E) :
    (names E x).card + (N ∩ marked L).card ≤ N.card := by
  let S := B.biUnion (choicesAt L x a)
  let T := S.filter (fun i => x i ∈ E i)
  let X := B ∩ marked L
  have each (r : X) : ∃ i ∈ T, x i ∈ L (r,i) ∧ x i ≠ a := by
    obtain ⟨mb,known⟩ := mem_inter.mp r.property
    obtain ⟨nc,y,fault⟩ := (mem_filter.mp known).2
    obtain ⟨i,inside,fit,diff,eq⟩ := h.charged size sub single mb nc fault
    exact ⟨i,mem_filter.mpr ⟨inside,eq.symm ▸ cover r (sub mb) known y fault i⟩,fit,diff⟩
  choose g into hit diff using each
  have inj : Function.Injective g := by
    intro b r eq
    apply Subtype.ext
    by_contra ne
    have l := hit b
    rw [eq] at l
    exact diff r (single b (sub (mem_inter.mp b.property).1)
      r (sub (mem_inter.mp r.property).1) ne (g r) _ l (hit r))
  have inc : univ.image g ⊆ T := by
    intro i mi
    obtain ⟨r,_,rfl⟩ := mem_image.mp mi
    exact into r
  have credit := card_le_card inc
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at credit
  have remain : names E x ⊆ insert a ((S \ T).image x) := by
    intro z mz
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mz
    by_cases same : x i = a
    · exact mem_insert.mpr (.inl same)
    have inside := h.shows size sub single same
    have out : i ∉ T := fun mt => (mem_filter.mp mi).2 (mem_filter.mp mt).2
    exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨inside,out⟩,rfl⟩)
  have limit := (card_le_card remain).trans (card_insert_le _ _)
  have fewer : ((S \ T).image x).card ≤ (S \ T).card := card_image_le
  have ts : T ⊆ S := filter_subset _ _
  have ct := card_sdiff_add_card_eq_card ts
  have small : S.card < B.card := h.small
  have eq : (B \ marked L).card + X.card = B.card := card_sdiff_add_card_inter _ _
  have eq' := card_sdiff_add_card_inter N (marked L)
  have le : (B \ marked L).card ≤ (N \ marked L).card :=
    card_le_card (fun _ m => mem_sdiff.mpr
      ⟨sub (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩)
  omega

theorem single_bound (size : Normalize.lengths L) (cover : Covers L N E)
    (mb : b ∈ N) (bad : Fault L b x) :
    (names E x).card + (N ∩ marked L).card ≤ N.card := by
  by_cases same : Constant L b
  · have cap : (names E x).card ≤ 1 := by
      apply card_le_one.mpr
      intro u mu z mz
      obtain ⟨i,_,rfl⟩ := mem_image.mp mu
      obtain ⟨j,_,rfl⟩ := mem_image.mp mz
      exact constant_fault size same bad i j
    have lt : N ∩ marked L ⊂ N := by
      refine ⟨inter_subset_left,?_⟩
      intro rev
      exact (mem_filter.mp (mem_inter.mp (rev mb)).2).2.1 same
    have le := card_lt_card lt
    omega
  have known : b ∈ marked L := mem_filter.mpr ⟨mem_univ _,same,x,bad⟩
  have eq : names E x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z mz
    obtain ⟨i,mi,_⟩ := mem_image.mp mz
    exact (mem_filter.mp mi).2 (cover b mb known x bad i)
  rw [eq,card_empty,zero_add]
  exact card_le_card inter_subset_left

theorem localRule (hn : 2 ≤ n) (size : Normalize.lengths L) (single : Only L N a) :
    ∃ E, Local L N E (N ∩ marked L).card := by
  obtain ⟨f,univMark⟩ := marks size
  let E := fun i => (N ∩ marked L).image (fun b => f b i)
  have cover : Covers L N E := by
    intro b mb known y bad i
    exact mem_image.mpr ⟨b,mem_inter.mpr ⟨mb,known⟩,
      congrFun (univMark b known y bad).symm i⟩
  refine ⟨E,fun _ => card_image_le,card_le_card inter_subset_left,?_⟩
  intro x big
  by_contra no
  rcases failure hn size single no with ⟨b,mb,bad⟩|⟨B,sub,h⟩
  · exact not_lt_of_ge (single_bound size cover mb bad) big
  exact not_lt_of_ge (h.bound size sub single cover) big

#print axioms Blocked.bound
#print axioms single_bound
#print axioms localRule

end Exclusive
end Profile
end U3DiffPrivate
end
