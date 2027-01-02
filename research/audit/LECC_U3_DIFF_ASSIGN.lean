import LECC_U3_DIFF_VETO

/-! Assigning a slot to every row, respecting private vetoes and the dummy column. -/
noncomputable section
namespace U3DiffPrivate.RowCore
open Finset
open scoped Classical

variable {n : ℕ} {P : Finset ℕ} {x : Word n} {z : Col n}
    {F : Row n → Tag P → Slot n} {D R : Finset (Row n)}

def dummy (F : Row n → Tag P → Slot n) := univ.filter (hasDummy F)

@[simp] theorem in_dummy {b : Row n} : b ∈ dummy F ↔ ∃ t, F b t = none := by
  simp [dummy,hasDummy]

theorem SlotBoard.size (f : SlotBoard P x z F) (h : Phase P x z) :
    (dummy F).card = repeats P x := by
  let S (t : Tag P) := univ.filter (fun b => F b t = none)
  have eq : dummy F = univ.biUnion S := by ext b; simp [S]
  have pw : (↑(univ : Finset (Tag P)) : Set (Tag P)).PairwiseDisjoint S := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro j ma mb
    exact ne (f.inj j ((mem_filter.mp ma).2.trans (mem_filter.mp mb).2.symm))
  rw [eq,card_biUnion pw,← dummy_sum h]
  refine sum_congr rfl (fun t _ => ?_)
  refine Eq.trans ?_ (Matrix.Board.freq f t none)
  congr 1
  ext j
  simp [S]

theorem SlotBoard.first (f : SlotBoard P x z F) :
    ∃ q : Row n → Col n, (∀ b, F b none = some (q b)) ∧ Function.Injective q ∧
        (∀ i, i ≠ z → ∃ b, q b = i) := by
  have get (b : Row n) : ∃ i, F b none = some i := by
    have step := Matrix.Board.hit f b none
    cases eq : F b none with
    | none => simp [eq,freq,omitAt] at step
    | some i => exact ⟨i,rfl⟩
  choose q H using get
  have used (i : Col n) (ne : i ≠ z) :
      (univ.filter (fun b => F b none = some i)).card = 1 := by
    rw [show (univ.filter (fun b => F b none = some i)).card = freq x z (none : Tag P) (some i) from by
      refine Eq.trans ?_ (Matrix.Board.freq f none (some i))
      congr 1
      ext j
      simp]
    simp [freq,omitAt,ne]
  refine ⟨q,H,?_,?_⟩
  · intro a b eq
    have ne : q a ≠ z := by
      have pos := Matrix.Board.hit f a none
      intro e
      simp [H,e,freq,omitAt] at pos
    exact card_le_one.mp (used (q a) ne).le a (mem_filter.mpr ⟨mem_univ _,H _⟩)
      b (mem_filter.mpr ⟨mem_univ _,(H _).trans (congrArg some eq.symm)⟩)
  · intro i ne
    obtain ⟨b,mb⟩ := card_pos.mp ((used i ne).symm ▸ Nat.zero_lt_one :
      0 < (univ.filter (fun b => F b none = some i)).card)
    exact ⟨b,Option.some.inj ((H b).symm.trans (mem_filter.mp mb).2)⟩

theorem row_permutation (D R : Finset (Row n)) (cnt : D.card = R.card)
    (good : Row n → Row n → Prop)
    (one : ∀ b ∉ R, ∃ t ∉ D, good b t)
    (two : ∀ b c, b ≠ c → ∀ t, good b t ∨ good c t)
    (all : ∀ b ∈ R, ∀ t, good b t) :
    ∃ g : Equiv.Perm (Row n), (∀ b, g b ∈ D ↔ b ∈ R) ∧ ∀ b, good b (g b) := by
  let J (b : Row n) := if b ∈ R then D else Dᶜ.filter (good b)
  have hall (S : Finset (Row n)) : S.card ≤ (S.biUnion J).card := by
    let X := S ∩ R
    let Y := S \ R
    have lhs : X.card + Y.card = S.card := by
      unfold X Y
      exact card_inter_add_card_sdiff S R
    have inner : X.card ≤ (X.biUnion J).card := by
      rcases X.eq_empty_or_nonempty with eq|⟨b,mb⟩
      · simp [eq]
      have sub : D ⊆ X.biUnion J := by
        intro t mt
        exact mem_biUnion.mpr ⟨b,mb,by simp [J,(mem_inter.mp mb).2,mt]⟩
      exact (card_le_card (inter_subset_right (s₁ := S) (s₂ := R))).trans
        (cnt.ge.trans (card_le_card sub))
    have outer : Y.card ≤ (Y.biUnion J).card := by
      rcases le_or_gt Y.card 1 with small|many
      · rcases Y.eq_empty_or_nonempty with eq|⟨b,mb⟩
        · simp [eq]
        have out := (mem_sdiff.mp mb).2
        obtain ⟨t,mt,ok⟩ := one b out
        exact small.trans (card_pos.mpr ⟨t,mem_biUnion.mpr ⟨b,mb,by simp [J,out,mt,ok]⟩⟩)
      obtain ⟨a,ma,b,mb,ne⟩ := one_lt_card.mp many
      have sub : Dᶜ ⊆ Y.biUnion J := by
        intro t mt
        rcases two a b ne t with ok|ok
        · exact mem_biUnion.mpr ⟨a,ma,by
            unfold J
            rw [ite_eq_right (mem_sdiff.mp ma).2]
            exact mem_filter.mpr ⟨mt,ok⟩⟩
        exact mem_biUnion.mpr ⟨b,mb,by
          unfold J
          rw [ite_eq_right (mem_sdiff.mp mb).2]
          exact mem_filter.mpr ⟨mt,ok⟩⟩
      have size : Y.card ≤ Rᶜ.card :=
        card_le_card (fun _ m => mem_compl.mpr (mem_sdiff.mp m).2)
      rw [card_compl] at size
      exact le_trans (by rw [card_compl,cnt]; exact size) (card_le_card sub)
    have disj : Disjoint (X.biUnion J) (Y.biUnion J) := by
      apply disjoint_left.mpr
      intro t tx ty
      obtain ⟨a,ma,m⟩ := mem_biUnion.mp tx
      obtain ⟨b,mb,w⟩ := mem_biUnion.mp ty
      unfold J at m w
      rw [ite_eq_left (mem_inter.mp ma).2] at m
      rw [ite_eq_right (mem_sdiff.mp mb).2] at w
      exact mem_compl.mp (mem_filter.mp w).1 m
    have sub : (X.biUnion J) ∪ (Y.biUnion J) ⊆ S.biUnion J := by
      intro i mi
      rcases mem_union.mp mi with l|r
      · obtain ⟨a,ma,m⟩ := mem_biUnion.mp l
        exact mem_biUnion.mpr ⟨a,(mem_inter.mp ma).1,m⟩
      obtain ⟨a,ma,m⟩ := mem_biUnion.mp r
      exact mem_biUnion.mpr ⟨a,(mem_sdiff.mp ma).1,m⟩
    have bound := card_le_card sub
    rw [card_union_of_disjoint disj] at bound
    omega
  obtain ⟨g,ig,mg⟩ := (all_card_le_biUnion_card_iff_existsInjective' J).mp hall
  have allg (b : Row n) : (g b ∈ D ↔ b ∈ R) ∧ good b (g b) := by
    have r := mg b
    unfold J at r
    split at r
    next m => exact ⟨iff_of_true r m,all _ m _⟩
    next m => exact ⟨iff_of_false (mem_compl.mp (mem_filter.mp r).1) m,(mem_filter.mp r).2⟩
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨ig,rfl⟩),
    fun b => (allg b).1,fun b => (allg b).2⟩


/-- For any actual column, every real tag can appear there at most once. -/
theorem SlotBoard.apart (f : SlotBoard P x z F) {a b : Row n} {t : Tag P} {i : Col n}
    (ha : F a t = some i) (hb : F b t = some i) : a = b := by
  have sz : (univ.filter (fun b => F b t = some i)).card = freq x z t (some i) := by
    refine Eq.trans ?_ (Matrix.Board.freq f t (some i))
    congr 1
    ext j
    simp
  have one : freq x z t (some i) ≤ 1 := by rw [freq]; split <;> omega
  exact card_le_one.mp (sz.le.trans one) a (mem_filter.mpr ⟨mem_univ _,ha⟩)
    b (mem_filter.mpr ⟨mem_univ _,hb⟩)

theorem SlotBoard.hits (f : SlotBoard P x z F) (t : Tag P) (i : Col n)
    (ok : i ∉ omitAt x z t) : ∃ b, F b t = some i := by
  have sz : (univ.filter (fun b => F b t = some i)).card = freq x z t (some i) := by
    refine Eq.trans ?_ (Matrix.Board.freq f t (some i))
    congr 1
    ext j
    simp
  rw [freq,ite_eq_right ok] at sz
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.zero_lt_one.trans_eq sz.symm)
  exact ⟨b,(mem_filter.mp hb).2⟩

theorem SlotBoard.usable (f : SlotBoard P x z F) {b : Row n} {i : Col n} {t : Tag P}
    (h : F b t = some i) : i ∉ omitAt x z t := by
  intro no
  have step := Matrix.Board.hit f b t
  rw [h,freq,ite_eq_left no] at step
  omega

theorem SlotBoard.rep (f : SlotBoard P x z F) (g : Equiv.Perm (Row n)) :
    SlotBoard P x z (fun b => F (g b)) := by
  refine ⟨fun j => f.inj _,?_⟩
  intro t w
  rw [← Matrix.Board.exact_count f,Matrix.count,Matrix.count]
  exact Equiv.sum_comp g (fun b => @ite ℕ (F b t = w) (Classical.propDecidable _) 1 0)

structure Placed (P : Finset ℕ) (x : Word n) (z : Col n) (R : Finset (Row n))
    (good : Row n → Col n → Prop) (y : Row n → Word n)
    (F : Row n → Tag P → Slot n) : Prop where
  board : SlotBoard P x z F
  rows : ∀ b, b ∈ dummy F ↔ b ∈ R
  first : ∀ b i, F b none = some i → good b i
  last : x z ∈ P → ∃ b ∈ R, (∀ t, F b t ≠ some z) ∧
    ∀ i, F b none = some i → y b i ≠ y b z

variable {good : Row n → Col n → Prop} {y : Row n → Word n}

theorem Phase.outside (h : Phase P x z) (out : x z ∉ P)
    (size : R.card = repeats P x)
    (one : ∀ b c, b ≠ c → ∀ i, good b i ∨ good c i)
    (known : ∀ b i, x i ∈ P → good b i)
    (ok : ∀ b ∈ R, ∀ i, good b i) (y : Row n → Word n) :
    ∃ F, Placed P x z R good y F := by
  obtain ⟨F,f⟩ := h.fit.decompose
  have B : SlotBoard P x z F := f
  obtain ⟨q,mq,_,fill⟩ := B.first
  have cnt := (B.size h).trans size.symm
  obtain ⟨t,nt,goodt⟩ : ∃ t ∉ dummy F, x (q t) ∈ P := by
    by_contra! bad
    have sub : active P x ⊆ (dummy F).image q := by
      intro i mi
      have p := mem_active.mp mi
      have ne : i ≠ z := fun eq => out (eq ▸ p)
      obtain ⟨b,rfl⟩ := fill _ ne
      exact mem_image.mpr ⟨b,Classical.byContradiction fun nb => bad b nb p,rfl⟩
    have hi := (card_le_card sub).trans card_image_le
    rw [B.size h,repeats] at hi
    have := h.le
    have := card_pos.mpr h.nonempty
    omega
  obtain ⟨g,eq,allg⟩ := row_permutation (dummy F) R cnt (fun b t => good b (q t))
    (fun b _ => ⟨t,nt,known b _ goodt⟩) (fun b c ne w => one b c ne (q w))
    (fun b mb w => ok b mb (q w))
  refine ⟨_,B.rep g,?_,?_,fun m => (out m).elim⟩
  · intro b
    simpa only [in_dummy] using eq b
  · intro b i m
    have same := Option.some.inj ((mq _).symm.trans m)
    exact same ▸ allg b

theorem Phase.inside (h : Phase P x z) (mz : x z ∈ P)
    (size : R.card = repeats P x)
    (known : ∀ b i, x i ∈ P → good b i)
    (j v : Col n) (jz : j ≠ z) (vz : v ≠ z) (vj : v ≠ j)
    (t₀ : Tag P) (pt : 0 < freq x z t₀ none) (mv : v ∈ omitAt x z t₀)
    (b : Row n) (mb : b ∈ R) (diff : y b j ≠ y b z) :
    ∃ F, Placed P x z R good y F := by
  obtain ⟨f,ok,hit,miss,sj⟩ := h.special mz j v jz vz vj t₀ pt mv
  obtain ⟨F,B,t,ht,hm,eq⟩ :
      ∃ F, SlotBoard P x z F ∧ ∃ t ∈ dummy F, (∀ u, F t u ≠ some z) ∧ F t none = some j := by
    cases n with
    | zero => exact Fin.elim0 b
    | succ d =>
      obtain ⟨F,w,eq⟩ := ok.decompose h.fit
      exact ⟨F,w,0,in_dummy.mpr (by rw [eq]; exact hit),by rw [eq]; exact miss,by rw [eq]; exact sj⟩
  have cnt := (B.size h).trans size.symm
  have ex : ∃ g : Equiv.Perm (Row n), (∀ r, g r ∈ dummy F ↔ r ∈ R) ∧ g b = t := by
    have any : ∀ r ∉ R, ∃ u ∉ dummy F, True := by
      intro r nr
      have lt := card_pos.mpr (show Rᶜ.Nonempty from ⟨r,mem_compl.mpr nr⟩)
      rw [card_compl,← cnt,← card_compl] at lt
      obtain ⟨u,hu⟩ := card_pos.mp lt
      exact ⟨u,mem_compl.mp hu,trivial⟩
    obtain ⟨g,rule,_⟩ := row_permutation (dummy F) R cnt (fun _ _ => True)
      any (fun _ _ _ _ => Or.inl trivial) (fun _ _ _ => trivial)
    refine ⟨g.trans (Equiv.swap (g b) t),?_,by simp⟩
    intro r
    by_cases rb : r = b
    · subst r; simp [ht,mb]
    by_cases rt : g r = t
    · have m := (rule r).mp
      have mr := m (by rw [rt]; exact ht)
      have p := (rule b).mpr mb
      simp [rt,p,mr]
    rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (fun eq => rb (g.injective eq)) rt]
    exact rule _
  obtain ⟨g,rule,gb⟩ := ex
  refine ⟨_,B.rep g,?_,fun r i _ => known r i (h.last mz i),?_⟩
  · intro r
    simpa only [in_dummy] using rule r
  intro _
  refine ⟨b,mb,?_,?_⟩
  · simpa only [gb] using hm
  · intro i m
    rw [gb,eq] at m
    exact Option.some.inj m ▸ diff


theorem pair_off_repeat (hn : 2 ≤ n) (A : Finset (Col n))
    (many : 1 < A.card) (y : Word n) (var : ∃ i j, y i ≠ y j) :
    ∃ v ∈ A, ∃ j z, j ≠ v ∧ z ≠ v ∧ y j ≠ y z := by
  by_contra! flat
  obtain ⟨u,mu,v,mv,uv⟩ := one_lt_card.mp many
  have more : ({u,v} : Finset (Col n)).card < (univ : Finset (Col n)).card := by
    rw [card_univ,Fintype.card_fin,card_insert_of_notMem (by simp [uv]),card_singleton]
    omega
  obtain ⟨w,_,off⟩ := exists_mem_notMem_of_card_lt_card more
  simp at off
  have const (i : Col n) : y i = y w := by
    by_cases iu : i = u
    · subst i; exact flat v mv _ _ uv off.2
    exact flat u mu _ _ iu off.1
  obtain ⟨i,j,ne⟩ := var
  exact ne ((const i).trans (const j).symm)

theorem place (hn : 2 ≤ n) (occ : ∀ p ∈ P, ∃ i, x i = p)
    (small : P.card ≤ n) (non : P.Nonempty)
    (size : R.card = repeats P x)
    (one : ∀ b c, b ≠ c → ∀ i, good b i ∨ good c i)
    (known : ∀ b i, x i ∈ P → good b i)
    (ok : ∀ b ∈ R, ∀ i, good b i)
    (variation : ∀ b ∈ R, ∃ i j, y b i ≠ y b j) :
    ∃ z F, Placed P x z R good y F := by
  by_cases all : ∀ i, x i ∈ P
  · have full : active P x = univ := by ext i; simp [all]
    have hi : P.card < (univ : Finset (Col n)).card := by
      rw [card_univ,Fintype.card_fin]
      omega
    have pos : 0 < R.card := by rw [size,repeats,full]; exact Nat.sub_pos_of_lt hi
    obtain ⟨b,mb⟩ := card_pos.mp pos
    have twice : ∃ p ∈ P, 1 < (univ.filter (fun i => x i = p)).card := by
      by_contra! no
      have bound := sum_le_sum no
      rw [sum_card_fiberwise_eq_card_filter] at bound
      change (active P x).card ≤ _ at bound
      rw [full] at bound
      simp only [sum_const,smul_eq_mul,mul_one] at bound
      omega
    obtain ⟨p,mp,hp⟩ := twice
    obtain ⟨v,mv,j,z,jv,zv,diff⟩ :=
      pair_off_repeat hn _ hp _ (variation b mb)
    have h : Phase P x z := ⟨occ,small,non,fun _ => all⟩
    let t : Tag P := some ⟨p,mp⟩
    have pt : 0 < freq x z t none := Nat.sub_pos_of_lt hp
    exact ⟨z,h.inside (all z) size known j v (fun e => diff (e ▸ rfl))
      zv.symm jv.symm t pt mv b mb diff⟩
  push Not at all
  obtain ⟨z,mz⟩ := all
  have h : Phase P x z := ⟨occ,small,non,fun m => (mz m).elim⟩
  exact ⟨z,h.outside mz size one known ok y⟩

#print axioms SlotBoard.size
#print axioms SlotBoard.first
#print axioms row_permutation
#print axioms Phase.outside
#print axioms Phase.inside
#print axioms place
end U3DiffPrivate.RowCore
end
