import LECC_U3_DIFF_COMPONENT

/-!
# Rows that can actually conflict, irrespective of the component size
-/
noncomputable section
namespace U3DiffPrivate
open Finset
open scoped Classical
namespace Profile
namespace Neighbor

open Demand

variable {n d : ℕ} {D L : Lists n} {N B S : Finset (Row n)} {b r : Row n}
    {x : Word n} {W R : Row n → Finset ℕ} {a : ℕ} {p : Row n → Paint n}
    {w : Paint n}

def touch (L : Lists n) (b r : Row n) := ∃ i a, a ∈ L (b,i) ∧ a ∈ L (r,i)

def zone (L : Lists n) (N : Finset (Row n)) (b : Row n) :=
  N.filter (fun r => r = b ∨ touch L b r)

def Sparse (L : Lists n) (N : Finset (Row n)) (d : ℕ) :=
  ∀ b ∈ N, (zone L N b).card ≤ d+1

structure Width (n d : ℕ) : Prop where
  two : 2 ≤ d
  wide : 15*d < 2*(n+1)

theorem Width.near (h : Width n d) : 7*d+2 ≤ n+1 := by
  obtain ⟨_,_⟩ := h
  omega

theorem Width.size (h : Width n d) {s : ℕ} (bound : s ≤ d+1) :
    Normalize.wide n s := by
  have := h.near
  unfold Normalize.wide
  omega

theorem self (mb : b ∈ N) : b ∈ zone L N b :=
  mem_filter.mpr ⟨mb,.inl rfl⟩

theorem sub : zone L N b ⊆ N := filter_subset _ _

theorem Sparse.restrict (h : Sparse L N d) (inc : S ⊆ N) : Sparse L S d := by
  intro b mb
  have subset : zone L S b ⊆ zone L N b := by
    intro r mr
    obtain ⟨ms,close⟩ := mem_filter.mp mr
    exact mem_filter.mpr ⟨inc ms,close⟩
  exact (card_le_card subset).trans (h b (inc mb))

theorem Sparse.residue (h : Sparse L N d) (x : Word n) : Sparse (Residue L x) N d := by
  intro b mb
  have subset : zone (Residue L x) N b ⊆ zone L N b := by
    intro r mr
    obtain ⟨mn,eq|⟨i,z,l,r⟩⟩ := mem_filter.mp mr
    · exact mem_filter.mpr ⟨mn,.inl eq⟩
    exact mem_filter.mpr ⟨mn,.inr ⟨i,z,(mem_erase.mp l).2,(mem_erase.mp r).2⟩⟩
  exact (card_le_card subset).trans (h b mb)

def prior (D : Lists n) (N : Finset (Row n)) (b : Row n) := (zone D N b).erase b

theorem prior_inc : prior D N b ⊆ N.erase b := by
  intro r mr
  obtain ⟨no,inside⟩ := mem_erase.mp mr
  exact mem_erase.mpr ⟨no,sub inside⟩

theorem Sparse.count (h : Sparse D N d) (mb : b ∈ N) : (prior D N b).card ≤ d := by
  unfold prior
  rw [card_erase_of_mem (self mb)]
  have := h b mb
  omega

theorem enlarge (fam : Family D (N.erase b) p) (ok : Valid (row D b) w)
    (free : ∀ i ∈ w.dom, w.val i ∉ ban (prior D N b) p i) :
    ∀ i ∈ w.dom, w.val i ∉ ban (N.erase b) p i := by
  intro i mi hit
  obtain ⟨r,mr,fit⟩ := mem_biUnion.mp hit
  obtain ⟨there,eq⟩ := mem_used.mp fit
  have other := (fam.valid r mr).2 i there
  rw [eq] at other
  obtain ⟨ne,inside⟩ := mem_erase.mp mr
  have near : r ∈ zone D N b :=
    mem_filter.mpr ⟨inside,.inr ⟨i,w.val i,ok.2 i mi,other⟩⟩
  exact free i mi (mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨ne,near⟩,fit⟩)

theorem shrink (free : ∀ i ∈ w.dom, w.val i ∉ ban (N.erase b) p i) :
    ∀ i ∈ w.dom, w.val i ∉ ban (prior D N b) p i :=
  fun _ mi hit => free _ mi (biUnion_subset_biUnion_of_subset_left _ prior_inc hit)

#print axioms Sparse.residue
#print axioms enlarge


theorem prepaint (wide : 15*d < 2*(n+1)) (small : Sparse D N d)
    (size : ∀ b ∈ N, large (row D b)) (h : Enough D N) :
    ∃ p, Family D N p ∧ ∀ b ∈ N, Hold (row D b) d (p b) := by
  induction N using Finset.strongInductionOn with
  | _ N ih =>
    by_cases done : ∀ b ∈ N, target (row D b) d ≤ 1
    · exact base h done
    push Not at done
    obtain ⟨r,mr,big⟩ := done
    obtain ⟨b,mb,best⟩ := exists_max_image N (fun b => target (row D b) d) ⟨r,mr⟩
    have pos := big.trans_le (best r mr)
    have cap : gap (row D b) d ≤ 3*d := by
      unfold target at pos
      split at pos
      next ok => exact ok
      omega
    have eq : target (row D b) d = gap (row D b) d := ite_eq_left cap
    rw [eq] at pos
    have less := small.count mb
    have sub := erase_subset b N
    have left : Enough D (N.erase b) := fun B inc => h B (Subset.trans inc sub)
    obtain ⟨p,fam,hold⟩ := ih _ (erase_ssubset mb) (small.restrict sub)
      (fun j mj => size j (sub mj)) left
    have cost := total_ban (p := p) less (t := gap (row D b) d) (by
      intro j mj
      rw [(hold j (prior_inc mj)).2,← eq]
      exact best j (sub (prior_inc mj)))
    obtain ⟨w,ok,count⟩ := reserve wide (size b mb) pos cap cost
    have here : Hold (row D b) d w :=
      ⟨⟨ok.1,fun i mi => (mem_sdiff.mp (ok.2 i mi)).1⟩,count.trans eq.symm⟩
    have next := fam.add (notMem_erase b N) here.valid
      (enlarge fam here.valid (fun i mi => (mem_sdiff.mp (ok.2 i mi)).2))
    rw [insert_erase mb] at next
    refine ⟨_,next,?_⟩
    intro j mj
    by_cases same : j = b
    · subst j
      simpa [update] using here
    simp only [update,ite_eq_right same]
    exact hold j (mem_erase.mpr ⟨same,mj⟩)



theorem complete (wide : 15*d < 2*(n+1)) (positive : 1 ≤ d)
    (small : Sparse D N d) (size : ∀ b ∈ N, large (row D b))
    (S : Finset (Row n)) (inside : S ⊆ N) (fam : Family D N p)
    (hold : ∀ b ∈ S, Hold (row D b) d (p b))
    (full : ∀ b ∈ N, b ∉ S → (p b).dom = univ) :
    ∃ q, Family D N q ∧ ∀ b ∈ N, (q b).dom = univ := by
  induction S using Finset.strongInductionOn generalizing p with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨b,mb⟩
    · exact ⟨p,fam,fun r mr => full r mr (notMem_empty _)⟩
    have m := inside mb
    have rest := fam.restrict (erase_subset b N)
    have cap := small.count m
    obtain ⟨w,ok,done,safe⟩ := fill wide positive (size b m) (light (rest.restrict prior_inc) cap)
      (hold b mb) (shrink (fam.safe m))
    have next := rest.add (notMem_erase _ _) ok (enlarge rest ok safe)
    rw [insert_erase m] at next
    refine ih (S.erase b) (erase_ssubset mb) (Subset.trans (erase_subset b S) inside) next ?_ ?_
    · intro r mr
      obtain ⟨ne,there⟩ := mem_erase.mp mr
      simp only [update,ite_eq_right ne]
      exact hold r there
    intro r mr outside
    by_cases eq : r = b
    · subst r
      simpa [update] using done
    simp only [update,ite_eq_right eq]
    exact full r mr (fun ms => outside (mem_erase.mpr ⟨eq,ms⟩))

#print axioms complete

theorem characterize (wide : 15*d < 2*(n+1)) (positive : 1 ≤ d)
    (small : Sparse D N d) (size : ∀ b ∈ N, large (row D b)) :
    Solved D N ↔ Enough D N := by
  refine ⟨necessary,?_⟩
  intro h
  obtain ⟨q,fam,hold⟩ := prepaint wide small size h
  exact complete wide positive small size N Subset.rfl fam hold
    (fun _ m out => (out m).elim)

theorem raw (size : Normalize.lengths L) (wide : 15*d < 2*(n+1)) (positive : 1 ≤ d)
    (small : Sparse L N d) : Normalize.Raw L N := by
  intro x bad
  have minSize (b) (_ : b ∈ N) : large (row (Residue L x) b) :=
    fun i => erase_lower (size (b,i)) _
  have no : ¬ Enough (Residue L x) N :=
    fun yes => bad (as_accept ((characterize wide positive (small.residue x) minSize).mpr yes))
  unfold Enough at no
  push Not at no
  obtain ⟨B,sub,W,sz,less⟩ := no
  exact ⟨B,sub,card_pos.mp ((Nat.zero_le _).trans_lt less),W,sz,
    lt_of_eq_of_lt (cost_eq L x B W) less⟩

#print axioms prepaint
#print axioms characterize
#print axioms raw


open Normalize

theorem clique (size : lengths L) (h : Thin L N B W) (mb : b ∈ B) :
    B ⊆ zone L N b := by
  have count : B.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have room : (exc L B W).card < (univ : Finset (Col n)).card := by
    rw [card_univ,Fintype.card_fin]
    have := h.short
    omega
  obtain ⟨i,_,live⟩ := exists_mem_notMem_of_card_lt_card room
  have cap : (W b).card < (L (b,i)).card := by rw [size,h.size b mb]; omega
  obtain ⟨z,mz,no⟩ := exists_mem_notMem_of_card_lt_card cap
  have hit : z ∈ sets L B W i := mem_biUnion.mpr ⟨b,mb,mem_sdiff.mpr ⟨mz,no⟩⟩
  intro r mr
  have see : z ∈ L (r,i) \ W r := by rw [(h.single size mr live).1]; exact hit
  exact mem_filter.mpr ⟨h.sub mr,.inr ⟨i,z,mz,(mem_sdiff.mp see).1⟩⟩

theorem local_thin (size : lengths L) (h : Thin L N B W) (mb : b ∈ B) :
    Thin L (zone L N b) B W := ⟨clique size h mb,h.size,h.short⟩

theorem near_var (size : lengths L) (width : Width n d)
    (small : Sparse L N d) (h : varies L N b) :
    ∃ A : Finset ℕ, A.card = n+1 ∧ ∀ B W, Thin L N B W → b ∈ B →
      ∃ a ∈ A, A.erase a = W b ∧ ∀ r ∈ B, errors L W r a ≤ 2*d := by
  obtain ⟨B,W,D,H,one,two,mb,md,diff⟩ := h
  have cap := small b (one.sub mb)
  have loc : varies L (zone L N b) b :=
    ⟨B,W,D,H,local_thin size one mb,local_thin size two md,mb,md,diff⟩
  obtain ⟨A,num,choice⟩ := variable_row size (width.size cap) loc
  refine ⟨A,num,?_⟩
  intro J F t mj
  obtain ⟨a,ma,eq,upper⟩ := choice J F (local_thin size t mj) mj
  refine ⟨a,ma,eq,?_⟩
  intro c mc
  have := upper c mc
  omega

theorem touches (L : Lists n) (R : Row n → Finset ℕ) (b r : Row n) (a : ℕ)
    (near : errors L R b a + errors L R r a < n+1) : touch L b r := by
  let F (u) := univ.filter (fun i => L (u,i) \ R u ≠ {a})
  have cap : (F b ∪ F r).card < (univ : Finset (Col n)).card := by
    rw [card_univ,Fintype.card_fin]
    exact (card_union_le _ _).trans_lt near
  obtain ⟨i,_,clean⟩ := exists_mem_notMem_of_card_lt_card cap
  have found (u) (out : i ∉ F u) : a ∈ L (u,i) := by
    have eq : L (u,i) \ R u = {a} := by
      by_contra miss
      exact out (mem_filter.mpr ⟨mem_univ _,miss⟩)
    exact (mem_sdiff.mp (show a ∈ L (u,i) \ R u by rw [eq]; simp)).1
  exact ⟨i,a,found b (fun hit => clean (mem_union.mpr (.inl hit))),
    found r (fun hit => clean (mem_union.mpr (.inr hit)))⟩

theorem short_gap (size : lengths L) (ref : References L N R)
    (small : Sparse L N d) (edge : joined L N B) (mb : b ∈ B) (mr : r ∈ B) (a : ℕ) :
    errors L R b a ≤ errors L R r a + d := by
  obtain ⟨W,h,fixed⟩ := edge
  rw [errors_equal ((ref b).2 _ _ h mb (fixed b mb)),
    errors_equal ((ref r).2 _ _ h mr (fixed r mr))]
  let F (c) := univ.filter (fun i => L (c,i) \ W c ≠ {a})
  have sub : F b ⊆ F r ∪ exc L B W := by
    intro i mi
    by_cases hit : i ∈ exc L B W
    · exact mem_union.mpr (.inr hit)
    refine mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,?_⟩))
    intro same
    exact (mem_filter.mp mi).2 (((h.single size mb hit).1.trans
      (h.single size mr hit).1.symm).trans same)
  have bound := (card_le_card (clique size h mb)).trans (small b (h.sub mb))
  have ex : (exc L B W).card ≤ d := by have := h.short; omega
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ex _))



theorem reached (size : lengths L) (width : Width n d) (small : Sparse L N d)
    (ref : References L N R) (mb : b ∈ N) (near : errors L R b a ≤ 2*d)
    (travel : Flood.Same (joined L N) b r) :
    errors L R r a + 2*d < n+1 := by
  let S := zone L N b
  let e := fun J => joined L N J ∧ J ⊆ S
  let T := S.filter (Flood.Same e b)
  have inS : b ∈ S := self mb
  have inside (J) (h : e J) : J ⊆ S := h.2
  have cap : S.card ≤ d+1 := small b mb
  have bounded (t) (mt : t ∈ T) : errors L R t a ≤ 4*d+1 := by
    have le := Flood.reach_bound (f := fun z => errors L R z a)
      inS (mem_filter.mp mt).2 inside
      (fun _ ok _ mu _ mv => smooth size ref ok.1 mu mv a)
    change errors L R t a + 1 ≤ errors L R b a + 2*S.card at le
    omega
  have closed : Flood.Stable (joined L N) T := by
    intro J edge u mu know
    have le := bounded u know
    have loc : J ⊆ S := by
      intro y my
      have close := short_gap size ref small edge my mu a
      have within := width.near
      have hit := touches L R b y a (by omega)
      obtain ⟨_,thin,_⟩ := edge
      exact mem_filter.mpr ⟨thin.sub my,.inr hit⟩
    intro y my
    have step : Flood.Same e u y := Flood.edge ⟨edge,loc⟩ mu my
    exact mem_filter.mpr ⟨loc my,(mem_filter.mp know).2.trans step⟩
  have moved := travel T closed (mem_filter.mpr ⟨inS,Flood.refl e b⟩)
  have last := bounded r moved
  have within := width.near
  omega

#print axioms near_var
#print axioms reached

open Flood

theorem fixed (size : lengths L) (width : Width n d) (small : Sparse L N d)
    (ref : References L N R) :
    ∃ v : Row n → ℕ, (∀ b ∈ N, v b ∉ R b) ∧
      (∀ b ∈ N, ∀ a, errors L R b a ≤ 2*d → v b = a) ∧
      ∀ B, joined L N B → ∀ b ∈ B, ∀ c ∈ B, v b = v c := by
  have unique {t : Row n} {a y : ℕ} (one : Claim N (joined L N) (errors L R) (2*d) t a)
      (two : Claim N (joined L N) (errors L R) (2*d) t y) : a = y := by
    obtain ⟨b,mb,bt,near⟩ := one
    obtain ⟨r,_,rt,light⟩ := two
    have le := reached size width small ref mb near (bt.trans rt.symm)
    by_contra diff
    have lower := separate L R r diff
    omega
  have clean {t : Row n} {a : ℕ} (one : Claim N (joined L N) (errors L R) (2*d) t a) :
      a ∉ R t := by
    obtain ⟨b,mb,bt,near⟩ := one
    have le := reached size width small ref mb near bt
    intro hit
    have lower := outsider (L := L) hit
    omega
  let new := (N.biUnion R).sup id + 1
  have no (b) (mb : b ∈ N) : new ∉ R b := by
    intro fit
    have le := le_sup (f := id) (mem_biUnion.mpr ⟨b,mb,fit⟩)
    exact (Nat.not_succ_le_self _) le
  let v (b : Row n) := if ex : ∃ a, Claim N (joined L N) (errors L R) (2*d) b a then ex.choose else new
  have same (b : Row n) (a) (claim : Claim N (joined L N) (errors L R) (2*d) b a) : v b = a := by
    unfold v
    split
    next yes => exact unique yes.choose_spec claim
    next nope => exact (nope ⟨a,claim⟩).elim
  refine ⟨v,?_,?_,?_⟩
  · intro b mb
    unfold v
    split
    next yes => exact clean yes.choose_spec
    exact no b mb
  · intro b mb y near
    exact same b y ⟨b,mb,Flood.refl (joined L N) b,near⟩
  intro B yes b mb c mc
  have bc := edge yes mb mc
  have eqv (u : ℕ) : Claim N (joined L N) (errors L R) (2*d) b u ↔ Claim N (joined L N) (errors L R) (2*d) c u := by
    constructor
    · rintro ⟨r,mr,rb,near⟩
      exact ⟨r,mr,rb.trans bc,near⟩
    rintro ⟨r,mr,rc,near⟩
    exact ⟨r,mr,rc.trans bc.symm,near⟩
  by_cases ex : ∃ a, Claim N (joined L N) (errors L R) (2*d) b a
  · obtain ⟨a,one⟩ := ex
    exact (same _ _ one).trans (same _ _ ((eqv _).mp one)).symm
  have no2 : ¬∃ a, Claim N (joined L N) (errors L R) (2*d) c a :=
    fun ⟨a,one⟩ => ex ⟨a,(eqv _).mpr one⟩
  simp [v,ex,no2]


theorem normalized (size : lengths L) (space : Width n d) (small : Sparse L N d) :
    ∃ P, Compatible L N P := by
  obtain ⟨R,ref⟩ := references L N
  obtain ⟨v,clean,major,joinedEq⟩ := fixed size space small ref
  have pick (b : Row n) :
      ∃ A : Finset ℕ, A.card = n+1 ∧ ∀ B W, Thin L N B W → b ∈ B →
        ∃ a ∈ A, A.erase a = W b ∧ (¬ varies L N b → a = v b) ∧
          (varies L N b → ∀ r ∈ B, errors L W r a ≤ 2*d) := by
    by_cases var : varies L N b
    · obtain ⟨A,num,solve⟩ := near_var size space small var
      refine ⟨A,num,?_⟩
      intro B W thin mb
      obtain ⟨a,ma,eq,lim⟩ := solve B W thin mb
      exact ⟨a,ma,eq,fun no => (no var).elim,fun _ => lim⟩
    by_cases inside : b ∈ N
    · have no := clean b inside
      refine ⟨insert (v b) (R b),by rw [card_insert_of_notMem no,(ref b).1],?_⟩
      intro B W thin mb
      exact ⟨v b,mem_insert_self _ _,(erase_insert no).trans ((ref b).2 B W thin mb var),
        fun _ => rfl,fun bad => (var bad).elim⟩
    exact ⟨range (n+1),card_range _,fun _ _ thin mb => (inside (thin.sub mb)).elim⟩
  choose P num row using pick
  refine ⟨P,num,?_⟩
  intro B W h
  have ne : B.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h.short)
  obtain ⟨b,mb⟩ := ne
  by_cases var : ∃ t ∈ B, varies L N t
  · obtain ⟨t,mt,yes⟩ := var
    obtain ⟨a,_,_,_,close⟩ := row t B W h mt
    have each (r) (mr : r ∈ B) : a ∈ P r ∧ (P r).erase a = W r := by
      obtain ⟨y,my,eq,fixed,spread⟩ := row r B W h mr
      have same : y = a := by
        have near := close yes r mr
        by_cases changed : varies L N r
        · by_contra diff
          have le := separate L W r diff
          have other := spread changed r mr
          have pos := space.near
          omega
        rw [fixed changed]
        apply major r (h.sub mr) a
        rw [errors_equal ((ref r).2 _ _ h mr changed)]
        exact near
      rw [← same]
      exact ⟨my,eq⟩
    exact ⟨a,fun r mr => (each r mr).1,fun r mr => (each r mr).2⟩
  push Not at var
  have allFixed : joined L N B := ⟨W,h,var⟩
  have each (r) (mr : r ∈ B) : v b ∈ P r ∧ (P r).erase (v b) = W r := by
    obtain ⟨y,my,eq,fixed,_⟩ := row r B W h mr
    have same := (fixed (var r mr)).trans (joinedEq B allFixed r mr b mb)
    rw [← same]
    exact ⟨my,eq⟩
  exact ⟨v b,fun r mr => (each r mr).1,fun r mr => (each r mr).2⟩


theorem localRule (size : lengths L) (space : Width n d) (small : Sparse L N d) :
    ∃ E m, Local L N E m := by
  obtain ⟨P,h⟩ := normalized size space small
  have positive : 1 ≤ d := le_trans (by decide) space.two
  exact Tags.localRule (h.balanced size) (h.cert (Neighbor.raw size space.wide positive small))

theorem leaf (size : lengths L) (space : Width n d) (small : Sparse L N d) : Blocks L N := by
  obtain ⟨P,h⟩ := normalized size space small
  have positive : 1 ≤ d := le_trans (by decide) space.two
  exact Tags.leaf (h.balanced size) (h.cert (Neighbor.raw size space.wide positive small))

#print axioms fixed
#print axioms normalized
#print axioms localRule
#print axioms leaf


def degree (L : Lists n) (b : Row n) := (prior L univ b).card

theorem adjacent :
    r ∈ prior L univ b ↔ r ≠ b ∧ ∃ i a, a ∈ L (b,i) ∧ a ∈ L (r,i) := by
  simp [prior,zone,touch]
  grind

theorem bounded (size : lengths L) (k : 16 ≤ n+1) (small : ∀ b, 15*degree L b < 2*(n+1)) :
    Blocks L univ := by
  let d := (2*(n+1)-1)/15
  have width : Width n d := by
    unfold d
    constructor <;> omega
  apply Neighbor.leaf size width
  intro b mb
  have cap := small b
  unfold degree prior at cap
  rw [card_erase_of_mem (self mb)] at cap
  have positive := card_pos.mpr ⟨b,self (L := L) mb⟩
  unfold d
  omega

theorem uniform (size : lengths L) (k : 16 ≤ n+1) (small : ∀ b, 15*degree L b < 2*(n+1)) :
    ∃ (r : ℕ) (F : Col n → Finset ℕ), 1 ≤ r ∧ r ≤ n+1 ∧
      (∀ i, (F i).card + r ≤ n+1) ∧
      ∀ y : Word n, r ≤ (U3DiffOverlap.Rectangle.names F y).card → Extends L y :=
  (bounded size k small).uniform

variable {G V : Type} [Fintype G] {g : G → Sym2 V} {s : G → ℕ}

theorem embedded (size : lengths L) (k : 16 ≤ n+1) (small : ∀ b, 15*degree L b < 2*(n+1))
    (H : U3DiffSDR.Embed.Copy (n+1) g)
    (ord : LECC.General.Proper g s) (bd : ∀ e, s e < n+1)
    (nl : ∀ e, ¬(g e).IsDiag) (smaller : LECC.Ports.Smaller (n+1) (Fintype.card G))
    (A : G → Finset ℕ) (sz : ∀ e, n+1 ≤ (A e).card)
    (inc : ∀ t, L t ⊆ A (H.pick t)) :
    ∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ A e :=
  (bounded size k small).embedded (by omega) H ord bd nl smaller A sz inc

/-- A smallest failure has a row interacting with many distinct other rows,
even if the row intersection graph is connected. -/
theorem large_degree (size : lengths L) (k : 16 ≤ n+1)
    (H : U3DiffSDR.Embed.Copy (n+1) g)
    (ord : LECC.General.Proper g s) (bd : ∀ e, s e < n+1)
    (nl : ∀ e, ¬(g e).IsDiag) (smaller : LECC.Ports.Smaller (n+1) (Fintype.card G))
    (A : G → Finset ℕ) (sz : ∀ e, n+1 ≤ (A e).card)
    (inc : ∀ t, L t ⊆ A (H.pick t))
    (bad : ¬ ∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ A e) :
    ∃ b, 2*(n+1) ≤ 15*degree L b := by
  by_contra! small
  exact bad (embedded size k small H ord bd nl smaller A sz inc)

#print axioms adjacent
#print axioms bounded
#print axioms uniform
#print axioms embedded
#print axioms large_degree

end Neighbor
end Profile
end U3DiffPrivate
end
