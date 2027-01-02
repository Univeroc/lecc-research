import DIRECT_TWIN_ARC
/-!
2027-01-01. arXiv list edge coloring/colouring, union of two matchings,
alternating paths, Palomar 4907, GitHub and Goldbach OneHoleTransfer checked.
Offline known lists. Longest paths require no kernel. DP needs different tests.
-/
noncomputable section
namespace LECC.TwinLayout
open Finset General TwinArc TwinJoin
open scoped Classical
variable {X V : Type} {g : X → Sym2 V} {S : Finset X} {p : ℕ → X} {n : ℕ}

def Thin (g : X → Sym2 V) :=
  ∀ e a b c, Adj g e a → Adj g e b → Adj g e c → a ≠ b → c = a ∨ c = b

theorem flip {e f : X} (a : Adj g e f) : Adj g f e := by
  obtain ⟨v,h,k⟩ := a.2
  exact ⟨a.1.symm,v,k,h⟩

theorem two (d : X → Bool) (h : ∀ a b, Adj g a b → d a ≠ d b) : Thin g := by
  intro e a b c ha hb hc ab
  obtain ⟨u,eu,au⟩ := ha.2
  obtain ⟨v,ev,bv⟩ := hb.2
  obtain ⟨w,ew,cw⟩ := hc.2
  have same (r s : X) (x : V) (rx : x ∈ g r) (sx : x ∈ g s)
      (ar : Adj g e r) (as' : Adj g e s) : r = s := by
    by_contra ne
    have t := h r s ⟨ne,x,rx,sx⟩
    have l := h _ _ ar
    have m := h _ _ as'
    cases he : d e <;> cases hr : d r <;> cases hs : d s <;> simp_all
  have uv : u ≠ v := by rintro rfl; exact ab (same a b _ au bv ha hb)
  obtain ⟨y,eq⟩ := Sym2.mem_iff_exists.mp eu
  rw [eq,Sym2.mem_iff] at ev ew
  rcases ew with rfl|rfl
  · exact .inl (same _ _ _ cw au hc ha)
  have vy := ev.resolve_left uv.symm
  subst v
  exact .inr (same _ _ _ cw bv hc hb)

structure Path (g : X → Sym2 V) (S : Finset X) (p : ℕ → X) (n : ℕ) : Prop where
  mem : ∀ i ≤ n, p i ∈ S
  inj : ∀ i ≤ n, ∀ j ≤ n, p i = p j → i = j
  step : ∀ i < n, Adj g (p i) (p (i+1))

def nodes (p : ℕ → X) (n : ℕ) := (range (n+1)).image p

theorem inNodes {x : X} : x ∈ nodes p n ↔ ∃ i ≤ n, p i = x := by
  simp only [nodes,mem_image,mem_range,Nat.lt_succ_iff]

theorem Path.length (h : Path g S p n) : n < S.card := by
  have sub : nodes p n ⊆ S := by
    intro a ma
    obtain ⟨i,mi,rfl⟩ := mem_image.mp ma
    exact h.mem i (Nat.le_of_lt_succ (mem_range.mp mi))
  have le := card_le_card sub
  unfold nodes at le
  rw [card_image_of_injOn (fun i mi j mj => h.inj i (Nat.le_of_lt_succ (mem_range.mp mi))
    j (Nat.le_of_lt_succ (mem_range.mp mj))),card_range] at le
  exact le

theorem longest (g : X → Sym2 V) (non : S.Nonempty) :
    ∃ p n, Path g S p n ∧ ∀ q m, Path g S q m → m ≤ n := by
  let A := (range S.card).filter fun n => ∃ p, Path g S p n
  obtain ⟨x,hx⟩ := non
  have zero : 0 ∈ A := by
    refine mem_filter.mpr ⟨mem_range.mpr (card_pos.mpr ⟨x,hx⟩),fun _ => x,?_,?_,?_⟩
    · exact fun _ _ => hx
    · intros; omega
    · intros; omega
  obtain ⟨n,m,best⟩ := exists_max_image A id ⟨0,zero⟩
  obtain ⟨p,h⟩ := (mem_filter.mp m).2
  exact ⟨p,n,h,fun q r l => best r (mem_filter.mpr ⟨mem_range.mpr l.length,q,l⟩)⟩

theorem Path.back (h : Path g S p n) : Path g S (fun i => p (n-i)) n := by
  refine ⟨fun _ _ => h.mem _ (by omega),?_,?_⟩
  · intro i hi j hj e
    have := h.inj _ (by omega : n-i ≤ n) _ (by omega : n-j ≤ n) e
    omega
  intro i hi
  have a := flip (h.step (n-(i+1)) (by omega))
  rw [show n-(i+1)+1=n-i by omega] at a
  exact a

theorem start (h : Path g S p n) (best : ∀ q m, Path g S q m → m ≤ n)
    (x : X) (mx : x ∈ S) (a : Adj g (p 0) x) : ∃ i ≤ n, p i = x := by
  by_contra! no
  let q : ℕ → X := fun i => if i = 0 then x else p (i-1)
  suffices Path g S q (n+1) by have := best _ _ this; omega
  constructor
  · rintro (_|i) le
    · exact mx
    exact h.mem i (by omega)
  · rintro (_|i) hi (_|j) hj e
    · rfl
    · exact (no j (by omega) e.symm).elim
    · exact (no i (by omega) e).elim
    exact congrArg Nat.succ (h.inj i (by omega) j (by omega) e)
  rintro (_|i) le
  · exact flip a
  exact h.step i (by omega)


theorem inside (h : Path g S p n) (thin : Thin g) {i : ℕ} (pos : 0 < i)
    (lt : i < n) (x : X) (a : Adj g (p i) x) :
    x = p (i-1) ∨ x = p (i+1) := by
  have left := flip (h.step (i-1) (by omega))
  rw [Nat.sub_add_cancel pos] at left
  exact thin _ _ _ _ left (h.step i lt) a fun eq => by
    have := h.inj _ (by omega : i-1 ≤ n) _ lt eq
    omega

theorem closedSet (h : Path g S p n) (thin : Thin g)
    (best : ∀ q m, Path g S q m → m ≤ n)
    {x y : X} (mx : x ∈ nodes p n) (my : y ∈ S) (a : Adj g x y) :
    y ∈ nodes p n := by
  obtain ⟨i,mi,rfl⟩ := mem_image.mp mx
  have le := Nat.le_of_lt_succ (mem_range.mp mi)
  apply mem_image.mpr
  by_cases zero : i = 0
  · subst i
    obtain ⟨j,hj,e⟩ := start h best y my a
    exact ⟨j,mem_range.mpr (by omega),e⟩
  by_cases last : i = n
  · subst i
    obtain ⟨j,hj,e⟩ := start h.back best y my a
    exact ⟨n-j,mem_range.mpr (by omega),e⟩
  rcases inside h thin (by omega : 0 < i) (by omega) y a with e|e
  · exact ⟨i-1,mem_range.mpr (by omega),e.symm⟩
  exact ⟨i+1,mem_range.mpr (by omega),e.symm⟩

theorem chord (h : Path g S p n) (thin : Thin g) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) (lt : i < j) (a : Adj g (p i) (p j)) :
    j = i+1 ∨ (i = 0 ∧ j = n) := by
  have mid (u v) (hu : u ≤ n) (hv : v ≤ n) (pos : 0 < u) (lt' : u < n)
      (adj : Adj g (p u) (p v)) : v = u-1 ∨ v = u+1 := by
    rcases inside h thin pos lt' _ adj with e|e
    · exact Or.inl (h.inj _ hv _ (by omega) e)
    exact Or.inr (h.inj _ hv _ (by omega) e)
  by_cases pos : 0 < i
  · have := mid i j hi hj pos (by omega) a
    omega
  by_cases lt' : j < n
  · have := mid j i hj hi (by omega) lt' (flip a)
    omega
  omega

def Segment (g : X → Sym2 V) (S : Finset X) (p : ℕ → X) (n : ℕ) :=
  Path g S p n ∧ ∀ x ∈ nodes p n, ∀ y, Adj g x y → y ∈ nodes p n

theorem cover (thin : Thin g) (S : Finset X)
    (cl : ∀ x ∈ S, ∀ y, Adj g x y → y ∈ S) :
    ∃ F : Finset (ℕ × (ℕ → X)), (∀ r ∈ F, Segment g S r.2 r.1) ∧
      (∀ x ∈ S, ∃ r ∈ F, x ∈ nodes r.2 r.1) ∧
      ∀ r ∈ F, ∀ t ∈ F, ∀ x ∈ nodes r.2 r.1, x ∈ nodes t.2 t.1 → r = t := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|non
    · exact ⟨∅,by simp,by simp,by simp⟩
    obtain ⟨p,n,h,best⟩ := longest g non
    have sub : nodes p n ⊆ S := by
      intro x m
      obtain ⟨i,mi,rfl⟩ := mem_image.mp m
      exact h.mem _ (Nat.le_of_lt_succ (mem_range.mp mi))
    have sg : Segment g S p n :=
      ⟨h,fun x mx y a => closedSet h thin best mx (cl x (sub mx) y a) a⟩
    have lt : S \ nodes p n ⊂ S := by
      refine ⟨sdiff_subset,fun rev => (mem_sdiff.mp (rev (h.mem 0 (Nat.zero_le n)))).2 ?_⟩
      exact mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
    have next (x) (mx : x ∈ S \ nodes p n) (y) (a : Adj g x y) : y ∈ S \ nodes p n :=
      mem_sdiff.mpr ⟨cl x (mem_sdiff.mp mx).1 y a,
        fun m => (mem_sdiff.mp mx).2 (sg.2 _ m _ (flip a))⟩
    obtain ⟨F,segs,all,uniq⟩ := ih _ lt next
    have out (r) (mr : r ∈ F) (x) (mx : x ∈ nodes r.2 r.1) : x ∉ nodes p n := by
      obtain ⟨i,mi,rfl⟩ := mem_image.mp mx
      exact (mem_sdiff.mp ((segs r mr).1.mem i (Nat.le_of_lt_succ (mem_range.mp mi)))).2
    refine ⟨insert (n,p) F,?_,?_,?_⟩
    · intro r mr
      rcases mem_insert.mp mr with rfl|m
      · exact sg
      obtain ⟨l,c⟩ := segs _ m
      exact ⟨⟨fun i mi => (mem_sdiff.mp (l.mem i mi)).1,l.inj,l.step⟩,c⟩
    · intro x m
      by_cases hit : x ∈ nodes p n
      · exact ⟨_,mem_insert_self _ _,hit⟩
      obtain ⟨r,mr,u⟩ := all x (mem_sdiff.mpr ⟨m,hit⟩)
      exact ⟨_,mem_insert_of_mem mr,u⟩
    intro r mr t mt x xr xt
    rcases mem_insert.mp mr with rfl|a <;> rcases mem_insert.mp mt with rfl|b
    · rfl
    · exact (out _ b _ xt xr).elim
    · exact (out _ a _ xr xt).elim
    exact uniq _ a _ b _ xr xt

#print axioms cover


def seq (A : ℕ → List ℕ) : ℕ → Arc.Tables
  | 0 => []
  | n+1 => A 1 :: seq (fun i => A (i+1)) n

@[simp] theorem seq_len (A : ℕ → List ℕ) (n : ℕ) : (seq A n).length = n := by
  induction n generalizing A <;> simp_all [seq]

theorem seq_at (A : ℕ → List ℕ) (n i : ℕ) (le : i ≤ n) :
    atN (A 0) (seq A n) i = A i := by
  induction n generalizing A i with
  | zero => have : i = 0 := by omega
            simp [this,atN]
  | succ n ih =>
    cases i with
    | zero => simp [atN]
    | succ i => exact ih (fun j => A (j+1)) i (by omega)

def block (g : X → Sym2 V) (D : X → Finset ℕ) (p : ℕ → X) (n : ℕ) : Block :=
  ⟨(D (p 0)).toList, seq (fun i => (D (p i)).toList) n, 1 < n ∧ Adj g (p 0) (p n)⟩

theorem sides (thin : Thin g) (h : Path g S p n) (D : X → Finset ℕ)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (adj : Adj g (p i) (p j)) :
    Next (block g D p n) i j ∨ Next (block g D p n) j i := by
  have ne : i ≠ j := fun eq => adj.1 (congrArg p eq)
  unfold Next block
  simp only [seq_len]
  rcases lt_or_gt_of_ne ne with l|l
  · rcases chord h thin hi hj l adj with eq|⟨rfl,rfl⟩
    · exact .inl (.inl eq)
    by_cases big : 1 < j
    · exact .inr (.inr ⟨⟨big,adj⟩,rfl,rfl⟩)
    exact .inl (.inl (by omega))
  rcases chord h thin hj hi l (flip adj) with eq|⟨rfl,rfl⟩
  · exact .inr (.inl eq)
  by_cases big : 1 < i
  · exact .inl (.inr ⟨⟨big,flip adj⟩,rfl,rfl⟩)
  exact .inr (.inl (by omega))

theorem parity (d : X → Bool) (h : ∀ a b, Adj g a b → d a ≠ d b)
    (r : Path g S p n) (a : Adj g (p 0) (p n)) : (n+1)%2 = 0 := by
  have alt (i) (le : i ≤ n) : d (p i) = if i%2 = 0 then d (p 0) else !(d (p 0)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ne := h _ _ (r.step i le)
      rw [ih (by omega)] at ne
      by_cases even : i%2 = 0
      · rw [ite_eq_left even] at ne
        rw [ite_eq_right (by omega)]
        exact (Bool.eq_not_of_ne ne.symm)
      rw [ite_eq_right even] at ne
      rw [ite_eq_left (by omega)]
      cases h₁ : d (p 0) <;> cases h₂ : d (p (i+1)) <;> simp_all
  have ne := h _ _ a
  rw [alt n le_rfl] at ne
  split at ne <;> first | contradiction | omega

variable {E : Type} (ends : E → Sym2 V) (L : E → Finset ℕ) (P : E → Prop) (c : E → ℕ)
abbrev Rest (P : E → Prop) := {e // ¬ P e}
def D (e : Rest P) := residual ends L P c e.val

theorem fromTwoTables [Fintype E] (d : Rest P → Bool)
    (color : ∀ a b : Rest P, Adj ends a.val b.val → d a ≠ d b) :
    ∃ (I : Type) (_ : Fintype I) (B : I → Block),
      Nonempty (Layout ends L P c B) ∧
      (∀ i, (B i).ring → ((B i).T.length+1)%2 = 0) ∧
      (∀ i, ∃ x, (B i).A = (D ends L P c x).toList) ∧
      (∀ i, ∀ S ∈ (B i).T, ∃ x, S = (D ends L P c x).toList) := by
  let G := tailEnds ends P
  have ok (a b) (adj : Adj G a b) : d a ≠ d b := color _ _ ((tailAdj ends P a b).mp adj)
  have thin := two d ok
  obtain ⟨F,segs,all,uniq⟩ := cover thin univ (fun _ _ _ _ => mem_univ _)
  let B (i : F) := block G (D ends L P c) i.val.2 i.val.1
  have get (x : Rest P) : ∃ i : F, ∃ j ≤ i.val.1, i.val.2 j = x := by
    obtain ⟨r,mr,u⟩ := all x (mem_univ _)
    obtain ⟨j,mj,e⟩ := inNodes.mp u
    exact ⟨⟨r,mr⟩,j,mj,e⟩
  choose part pos le eq using get
  refine ⟨↥F,inferInstance,B,⟨⟨part,pos,?_,?_,?_⟩⟩,?_⟩
  · intro x
    simpa only [B,block,seq_len] using le x
  · intro x a hit
    change a ∈ atN _ (seq _ _) _ at hit
    have same := seq_at (fun i => (D ends L P c ((part x).val.2 i)).toList)
      _ _ (le x)
    rw [eq x] at same
    exact Finset.mem_toList.mp (same ▸ hit : a ∈ (D ends L P c x).toList)
  · intro x y adj
    have a := (tailAdj ends P x y).mpr adj
    have mem (z) : z ∈ nodes (part z).val.2 (part z).val.1 :=
      inNodes.mpr ⟨pos z,le z,eq z⟩
    have same : part x = part y := Subtype.ext (uniq _ (part x).property _ (part y).property
      _ ((segs _ (part x).property).2 _ (mem x) _ a) (mem y))
    refine ⟨same,?_⟩
    have ly := le y
    have ey := eq y
    rw [← same] at ly ey
    apply sides thin (segs _ (part x).property).1 _ (le x) ly
    rw [eq x,ey]
    exact a
  refine ⟨?_,?_,?_⟩
  · intro i ring
    simp only [B,block,seq_len]
    exact parity d ok (segs _ i.property).1 ring.2


  · exact fun i => ⟨i.val.2 0,rfl⟩
  · have aux (n : ℕ) (p : ℕ → Rest P) :
        ∀ S ∈ seq (fun j => (D ends L P c (p j)).toList) n,
          ∃ x, S = (D ends L P c x).toList := by
      induction n generalizing p with
      | zero => simp [seq]
      | succ n ih =>
        intro S h
        rw [seq,List.mem_cons] at h
        rcases h with h|h
        · exact ⟨p 1,h⟩
        · exact ih (fun j => p (j+1)) S h
    exact fun i => aux i.val.1 i.val.2

theorem fromTwo [Fintype E] (d : Rest P → Bool)
    (color : ∀ a b : Rest P, Adj ends a.val b.val → d a ≠ d b) :
    ∃ (I : Type) (_ : Fintype I) (B : I → Block),
      Nonempty (Layout ends L P c B) ∧
      ∀ i, (B i).ring → ((B i).T.length+1)%2 = 0 := by
  obtain ⟨I,fi,B,l,h,_⟩ := fromTwoTables ends L P c d color
  exact ⟨I,fi,B,l,h⟩

#print axioms fromTwoTables
#print axioms fromTwo

end LECC.TwinLayout
end
