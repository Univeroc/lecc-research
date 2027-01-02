import LECC_PORT_TRANSFER
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Two ports of one ordinary colour. The graph can have parallel edges.
The choice of representatives for one exceptional star and the smaller
instance theorem are independent of the stable-matching argument. -/
open Finset LECC.General LECC.Ports LECC.PortTransfer
open scoped Classical
namespace LECC.SwSplice
noncomputable section
variable {k : ℕ} {P Q S T C : Finset ℕ} {a b : ℕ}

def Pass (W : Finset ℕ) (x y : ℕ) := x ∈ W → y ∈ W → x = y

theorem pick (hk : 0 < k) (p : P.card = k) (t : T.card = k) (f : Pass T a b) :
    ∃ z ∈ P, Pass T a z ∧ Pass T b z := by
  by_cases sub : P ⊆ T
  · have eq : P = T := eq_of_subset_of_card_le sub (by omega)
    subst P
    by_cases ha : a ∈ T
    · exact ⟨a,ha,fun _ _ => rfl,fun hb _ => (f ha hb).symm⟩
    by_cases hb : b ∈ T
    · exact ⟨b,hb,fun h => False.elim (ha h),fun _ _ => rfl⟩
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨z,hz,fun h => False.elim (ha h),fun h => False.elim (hb h)⟩
  obtain ⟨z,hz,zn⟩ := not_subset.mp sub
  exact ⟨z,hz,fun _ h => False.elim (zn h),fun _ h => False.elim (zn h)⟩

variable {I : Type} [Fintype I] {A : I → Finset ℕ}

private theorem penalty (U : Finset ℕ) (x : ℕ) :
    U.card ≤ (U.erase x).card + 1 := by
  by_cases h : x ∈ U
  · rw [card_erase_of_mem h]; omega
  rw [erase_eq_of_notMem h]; omega

/-- k-1 arbitrary lists: losing two colours can fail only for identical lists. -/
theorem apart (n : Fintype.card I + 1 ≤ k) (sz : ∀ i, (A i).card = k)
    (bad : ¬ ∃ y : I → ℕ, Function.Injective y ∧
      ∀ i, y i ∈ A i ∧ y i ≠ a ∧ y i ≠ b) :
    Fintype.card I + 1 = k ∧ ∀ i, a ∈ A i ∧ b ∈ A i ∧ a ≠ b ∧ ∀ j, A i = A j := by
  let B (i : I) := ((A i).erase a).erase b
  have fail : ¬ ∀ D : Finset I, D.card ≤ (D.biUnion B).card := by
    intro hall
    obtain ⟨y,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp hall
    apply bad
    refine ⟨y,inj,fun i => ?_⟩
    obtain ⟨ne,h⟩ := mem_erase.mp (mem i)
    exact ⟨(mem_erase.mp h).2,(mem_erase.mp h).1,ne⟩
  obtain ⟨D,bd⟩ := not_forall.mp fail
  have lt := Nat.lt_of_not_ge bd
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt lt)
  have lb (i : I) : k ≤ (B i).card + 2 := by
    have h := penalty (A i) a
    have l := penalty ((A i).erase a) b
    dsimp [B]; rw [← sz i]; omega
  have lo := (card_le_card (subset_biUnion_of_mem B hx))
  have ub := card_le_univ D
  have := lb x
  have all : D = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
  have one (i : I) : a ∈ A i ∧ b ∈ A i ∧ a ≠ b ∧
      A i = insert a (insert b (D.biUnion B)) := by
    have sub := subset_biUnion_of_mem B (show i ∈ D by rw [all]; exact mem_univ _)
    have l := lb i
    have hi := card_le_card sub
    have same := eq_of_subset_of_card_le sub (by omega)
    have cb : (((A i).erase a).erase b).card + 2 = k := by change (B i).card + 2 = k; omega
    have ha : a ∈ A i := by
      by_contra h
      rw [erase_eq_of_notMem h] at cb
      have h' := penalty (A i) b
      rw [sz] at h'; omega
    have hb : b ∈ (A i).erase a := by
      by_contra h
      rw [erase_eq_of_notMem h,card_erase_of_mem ha,sz] at cb; omega
    refine ⟨ha,(mem_erase.mp hb).2,(mem_erase.mp hb).1.symm,?_⟩
    rw [← same]
    dsimp [B]
    rw [insert_erase hb,insert_erase ha]
  exact ⟨by omega,fun i => ⟨(one i).1,(one i).2.1,(one i).2.2.1,
    fun j => (one i).2.2.2.trans (one j).2.2.2.symm⟩⟩

/-- At least two choices of the distinguished edge of the exceptional star.
The other representative colours avoid the first port and the distinguished
colour. They need not avoid the second port. -/
theorem special (hk : 3 ≤ k) (n : Fintype.card I = k)
    (sz : ∀ i, (A i).card = k) (non : ¬ ∀ i j, A i = A j)
    (F : Finset I) (two : 2 ≤ F.card) (t : T.card = k) (f : Pass T a b) :
    ∃ i ∈ F, ∃ z ∈ A i, Pass T a z ∧ Pass T b z ∧
      ∃ y : {j : I // j ≠ i} → ℕ, Function.Injective y ∧
        ∀ j, y j ∈ A j.val ∧ y j ≠ a ∧ y j ≠ z := by
  by_contra no
  have every (i : I) (hi : i ∈ F) : ∀ p q, p ≠ i → q ≠ i → A p = A q := by
    obtain ⟨z,hz,az,bz⟩ := pick (by omega) (sz i) t f
    let B (j : {j : I // j ≠ i}) := A j.val
    have bad : ¬ ∃ y : {j : I // j ≠ i} → ℕ, Function.Injective y ∧
        ∀ j, y j ∈ B j ∧ y j ≠ a ∧ y j ≠ z :=
      fun yy => no ⟨i,hi,z,hz,az,bz,yy⟩
    have small : Fintype.card {j : I // j ≠ i} + 1 ≤ k := by
      rw [Fintype.card_subtype_compl (fun j => j = i)]
      simp [n]; omega
    intro p q hp hq
    exact ((apart small (fun j => sz j.val) bad).2 ⟨p,hp⟩).2.2.2 ⟨q,hq⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (F.erase i).card by rw [card_erase_of_mem hi]; omega)
  have ji := (mem_erase.mp hj).1
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < ((univ.erase i).erase j).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ji,mem_univ _⟩),
      card_erase_of_mem (mem_univ i),card_univ]; omega)
  have li := (mem_erase.mp (mem_erase.mp hl).2).1
  have lj := (mem_erase.mp hl).1
  have same (p : I) : A p = A l := by
    by_cases h : p = i
    · subst p
      exact every j (mem_erase.mp hj).2 i l ji.symm lj
    exact every i hi p l h li
  exact non fun p q => (same p).trans (same q).symm

#print axioms apart
#print axioms special


/-- Assign the homogeneous star so that every shared colour occurs on
the same ordinary row as at the exceptional star. -/
theorem align {z : ℕ} (t : T.card = k) (f : Pass T a b) (az : Pass T a z)
    (bz : Pass T b z) (n : Fintype.card I + 1 ≤ k)
    {y : I → ℕ} (inj : Function.Injective y) :
    ∃ d : I → ℕ, Function.Injective d ∧
     (∀ i, d i ∈ T ∧ d i ≠ a ∧ d i ≠ b ∧ d i ≠ z) ∧
     ∀ i j, d i = y j → i = j := by
  let U := ((T.erase a).erase b).erase z
  have hu : Fintype.card I ≤ U.card := by
    by_cases ha : a ∈ T
    · have h : T.erase a ⊆ U := by
        intro c hc
        obtain ⟨ne,mem⟩ := mem_erase.mp hc
        exact mem_erase.mpr ⟨fun e => ne (e.trans (az ha (e ▸ mem)).symm),
          mem_erase.mpr ⟨fun e => ne (e.trans (f ha (e ▸ mem)).symm),mem_erase.mpr ⟨ne,mem⟩⟩⟩
      have l := card_le_card h
      rw [card_erase_of_mem ha,t] at l; omega
    dsimp [U]; rw [erase_eq_of_notMem ha]
    by_cases hb : b ∈ T
    · have hz : z ∉ T.erase b := fun e =>
        (mem_erase.mp e).1 (bz hb (mem_erase.mp e).2).symm
      rw [erase_eq_of_notMem hz,card_erase_of_mem hb,t]; omega
    rw [erase_eq_of_notMem hb]
    have := penalty T z
    omega
  let M := U \ univ.image y
  let D (i : I) := if y i ∈ U then ({y i} : Finset ℕ) else M
  have hall (R : Finset I) : R.card ≤ (R.biUnion D).card := by
    let K := R.filter fun i => y i ∈ U
    let J := R.filter fun i => y i ∉ U
    have lb : K.image y ⊆ R.biUnion D := by
      intro c hc
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      obtain ⟨hr,h⟩ := mem_filter.mp hi
      exact mem_biUnion.mpr ⟨i,hr,by simp [D,h]⟩
    by_cases h : J.Nonempty
    · obtain ⟨j,hj⟩ := h
      obtain ⟨hr,h⟩ := mem_filter.mp hj
      have ml : M ⊆ R.biUnion D := fun c hc =>
        mem_biUnion.mpr ⟨j,hr,by simpa [D,h] using hc⟩
      have dis : Disjoint (K.image y) M := disjoint_left.mpr fun c hc hm =>
        (mem_sdiff.mp hm).2 (image_mono y (subset_univ K) hc)
      have up := card_le_card (union_subset lb ml)
      rw [card_union_of_disjoint dis,card_image_of_injective _ inj] at up
      have sub : J.image y ⊆ univ.image y := image_mono y (subset_univ J)
      have lower : U ∩ univ.image y ⊆ univ.image y \ J.image y := by
        intro c hc
        refine mem_sdiff.mpr ⟨(mem_inter.mp hc).2,?_⟩
        intro he
        obtain ⟨i,hi,rfl⟩ := mem_image.mp he
        exact (mem_filter.mp hi).2 (mem_inter.mp hc).1
      have bnd := card_le_card lower
      rw [card_sdiff_of_subset sub,card_image_of_injective _ inj,
        card_image_of_injective _ inj,card_univ] at bnd
      have dec := card_sdiff_add_card_inter U (univ.image y)
      have parts : K.card + J.card = R.card := card_filter_add_card_filter_not ..
      change M.card + _ = _ at dec
      have jmax := card_le_univ J
      omega
    · have eq : K = R := filter_true_of_mem fun i hi => by
        by_contra nh
        exact h ⟨i,mem_filter.mpr ⟨hi,nh⟩⟩
      have l := card_le_card lb
      rwa [card_image_of_injective _ inj,eq] at l
  obtain ⟨d,id',hd⟩ := (all_card_le_biUnion_card_iff_existsInjective' D).mp hall
  have aux (i : I) : d i ∈ U ∧ ∀ j, d i = y j → i = j := by
    have h := hd i
    dsimp [D] at h
    split at h
    next mp =>
      rw [mem_singleton] at h
      exact ⟨h.symm ▸ mp,fun j eq => inj (h.symm.trans eq)⟩
    exact ⟨(mem_sdiff.mp h).1,fun j eq => False.elim
      ((mem_sdiff.mp h).2 (mem_image.mpr ⟨j,mem_univ _,eq.symm⟩))⟩
  refine ⟨d,id',?_,fun i => (aux i).2⟩
  intro i
  obtain ⟨nz,h⟩ := mem_erase.mp (aux i).1
  obtain ⟨nb,h⟩ := mem_erase.mp h
  exact ⟨(mem_erase.mp h).2,(mem_erase.mp h).1,nb,nz⟩

#print axioms align


/-- Serial composition, with a new choice of the middle colour allowed. -/
def Route (S C T : Finset ℕ) (x y : ℕ) :=
  ∃ z ∈ C, Pass S x z ∧ Pass T z y

private theorem reserve (p : P.card = k) (s : S.card = k) :
    (S \ P).card = (P \ S).card := by
  have h := card_sdiff_add_card_inter S P
  have j := card_sdiff_add_card_inter P S
  rw [inter_comm] at j; omega

/-- A serial pair of bundles supplies k separate requests.
The left and right sets can overlap. -/
theorem serial (p : P.card = k) (q : Q.card = k) (s : S.card = k)
    (t : T.card = k) (c : C.card = k) :
    ∃ A B D : Finset ℕ, Disjoint A D ∧ Disjoint B D ∧ k ≤ A.card + B.card + D.card ∧
      (∀ x ∈ A, x ∈ P ∧ ∀ y, Route S C T x y) ∧
      (∀ y ∈ B, y ∈ Q ∧ ∀ x, Route S C T x y) ∧
      ∀ z ∈ D, z ∈ P ∧ z ∈ Q ∧ Route S C T z z := by
  by_cases cov : C ⊆ S ∪ T
  swap
  · obtain ⟨z,m,n⟩ := not_subset.mp cov
    refine ⟨P,∅,∅,by simp,by simp,by simp [p],?_,by simp,by simp⟩
    exact fun x h => ⟨h,fun _ => ⟨z,m,fun _ he => False.elim (n (mem_union_left _ he)),
      fun he => False.elim (n (mem_union_right _ he))⟩⟩
  let U := ((C ∩ S) ∩ P) \ T
  let V := ((C ∩ T) ∩ Q) \ S
  let D := (((C ∩ S) ∩ P) ∩ T) ∩ Q
  let A := (P \ S) ∪ U
  let B := (Q \ T) ∪ V
  have left : Disjoint A D := by
    simp only [A,U,D,disjoint_left,mem_union,mem_sdiff,mem_inter]
    grind
  have right : Disjoint B D := by
    simp only [B,V,D,disjoint_left,mem_union,mem_sdiff,mem_inter]
    grind
  refine ⟨A,B,D,left,right,?_,?_,?_,?_⟩
  · have du : Disjoint (P \ S) U := by
      simp only [U,disjoint_left,mem_sdiff,mem_inter]
      grind
    have dv : Disjoint (Q \ T) V := by
      simp only [V,disjoint_left,mem_sdiff,mem_inter]
      grind
    have sub : C ⊆ ((((S \ P) ∪ U) ∪ (T \ Q)) ∪ V) ∪ D := by
      intro z hz
      have eq := mem_union.mp (cov hz)
      simp only [U,V,D,mem_union,mem_sdiff,mem_inter]
      grind
    have h1 := card_le_card sub
    have h2 := card_union_le ((((S \ P) ∪ U) ∪ (T \ Q)) ∪ V) D
    have h3 := card_union_le (((S \ P) ∪ U) ∪ (T \ Q)) V
    have h4 := card_union_le ((S \ P) ∪ U) (T \ Q)
    have h5 := card_union_le (S \ P) U
    dsimp only [A,B]
    rw [card_union_of_disjoint du,card_union_of_disjoint dv]
    have r := reserve p s
    have l := reserve q t
    omega
  · intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨mp,ns⟩ := mem_sdiff.mp h
      refine ⟨mp,fun y => ?_⟩
      obtain ⟨z,mz,pass,_⟩ := pick (by have := card_pos.mpr ⟨x,mp⟩; omega)
        c t (a := y) (b := y) (fun _ _ => rfl)
      exact ⟨z,mz,fun he => False.elim (ns he),fun he hy => (pass hy he).symm⟩
    obtain ⟨h,nt⟩ := mem_sdiff.mp h
    obtain ⟨m,hp⟩ := mem_inter.mp h
    exact ⟨hp,fun _ => ⟨x,(mem_inter.mp m).1,fun _ _ => rfl,
      fun he => False.elim (nt he)⟩⟩
  · intro y hy
    rcases mem_union.mp hy with h|h
    · obtain ⟨mq,nt⟩ := mem_sdiff.mp h
      refine ⟨mq,fun x => ?_⟩
      obtain ⟨z,mz,pass,_⟩ := pick (by have := card_pos.mpr ⟨y,mq⟩; omega)
        c s (a := x) (b := x) (fun _ _ => rfl)
      exact ⟨z,mz,pass,fun _ he => False.elim (nt he)⟩
    obtain ⟨h,ns⟩ := mem_sdiff.mp h
    obtain ⟨m,hq⟩ := mem_inter.mp h
    exact ⟨hq,fun _ => ⟨y,(mem_inter.mp m).1,fun _ he => False.elim (ns he),
      fun _ _ => rfl⟩⟩
  intro z hz
  simp only [D,mem_inter] at hz
  exact ⟨hz.1.1.2,hz.2,z,hz.1.1.1.1,fun _ _ => rfl,fun _ _ => rfl⟩

#print axioms serial


section Transfer
variable {V W E H : Type} {g : E → Sym2 V} {u v : V}
  {s : E → ℕ} {j : ℕ} {L : E → Finset ℕ} {h : H → Sym2 W}
  {w : Bool → W} {J : H → Finset ℕ} [Fintype E]

/-- Rechoose the discarded end of a successful one-end request. -/
theorem spare {c : E → ℕ} (len : ∀ e, s e < k)
    (os : Proper g s) (jk : j < k) (mu : Free g s u j) (p : P.card = k) :
    ∃ x ∈ P, Free g c u x := by
  let R := univ.filter fun e => u ∈ g e
  have bound : R.card ≤ ((range k).erase j).card := by
    apply card_le_card_of_injOn s
    · exact fun e he => mem_erase.mpr ⟨mu _ (mem_filter.mp he).2,mem_range.mpr (len _)⟩
    intro e he f hf eq
    by_contra ne
    exact os e f ⟨ne,u,(mem_filter.mp he).2,(mem_filter.mp hf).2⟩ eq
  rw [card_erase_of_mem (mem_range.mpr jk),card_range] at bound
  have wc : (R.image c).card < P.card := card_image_le.trans_lt (by omega)
  obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card wc
  exact ⟨x,hx,fun e he eq => nx (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,eq⟩)⟩

def ports {α : Type} (x y : α) (i : Bool) : α := if i then y else x

def Allows (h : H → Sym2 W) (w : Bool → W) (J : H → Finset ℕ) (x y : ℕ) :=
  ∃ d, Fits h w (ports x y) d ∧ ∀ i, d i ∈ J i

omit [Fintype E] in
theorem stitch (ne : u ≠ v) {c : E → ℕ} {x y : ℕ}
    (good : Proper g c) (lc : ∀ e, c e ∈ L e)
    (mx : x ∈ P) (my : y ∈ Q) (fx : Free g c u x) (fy : Free g c v y)
    (ok : Allows h w J x y) :
    ∃ d, Proper (join g (ports u v) h w) d ∧
      ∀ i, d i ∈ Sum.elim (Sum.elim L (ports P Q)) J i := by
  obtain ⟨d,fit,listed⟩ := ok
  have safe : Safe g (ports u v) (Sum.elim c (ports x y)) := by
    rintro r (e|i) (f|l) he hf diff
    · exact good e f ⟨fun eq => diff (congrArg Sum.inl eq),r,he,hf⟩
    · change r = ports u v l at hf
      subst r
      cases l
      · exact fx e he
      exact fy e he
    · change r = ports u v i at he
      subst r
      cases i
      · exact Ne.symm (fx f hf)
      exact Ne.symm (fy f hf)
    change r = ports u v i at he
    change r = ports u v l at hf
    cases i <;> cases l <;> simp [ports] at he hf diff <;> grind
  refine ⟨Sum.elim (Sum.elim c (ports x y)) d,properJoin safe fit,?_⟩
  rintro ((e|i)|r)
  · exact lc e
  · cases i
    · exact mx
    exact my
  exact listed r

variable [Fintype H]

/-- Concrete strict reduction, including the exterior and both original
port lists. The replacement uses k+1 edges regardless of the two test
palettes. No arbitrary precolouring assumption is made on the exterior. -/
theorem strictSerial
    (smaller : Smaller k (Fintype.card ((E ⊕ Bool) ⊕ H)))
    (room : k ≤ Fintype.card H)
    (nl : ∀ e, ¬(g e).IsDiag) (os : Proper g s) (len : ∀ e, s e < k)
    (ne : u ≠ v) (jk : j < k) (mu : Free g s u j) (mv : Free g s v j)
    (large : ∀ e, k ≤ (L e).card)
    (p : P.card = k) (q : Q.card = k) (hs : S.card = k)
    (ht : T.card = k) (hc : C.card = k)
    (lift : ∀ x ∈ P, ∀ y ∈ Q, Route S C T x y → Allows h w J x y) :
    ∃ d, Proper (join g (ports u v) h w) d ∧
      ∀ i, d i ∈ Sum.elim (Sum.elim L (ports P Q)) J i := by
  have few : Fintype.card E + k + 1 < Fintype.card ((E ⊕ Bool) ⊕ H) := by
    simp only [Fintype.card_sum,Fintype.card_bool]; omega
  obtain ⟨A,B,D,ad,bd,total,ra,rb,rd⟩ := serial p q hs ht hc
  obtain ⟨A',sa,ca⟩ := exists_subset_card_eq (show min A.card k ≤ A.card from min_le_left ..)
  obtain ⟨B',sb,cb⟩ := exists_subset_card_eq
    (show min B.card (k - A'.card) ≤ B.card from min_le_left ..)
  obtain ⟨D',sd,cd⟩ := exists_subset_card_eq (show k - A'.card - B'.card ≤ D.card by omega)
  have ad' : Disjoint A' D' := Disjoint.mono sa sd ad
  have bd' : Disjoint B' D' := Disjoint.mono sb sd bd
  obtain ⟨c,pc,lc,hit⟩ := requests smaller few nl os len ne jk mu mv large ad' bd' (by omega)
  rcases hit with ⟨x,hx,fx⟩|⟨y,hy,fy⟩|⟨z,hz,fu,fv⟩
  · obtain ⟨px,all⟩ := ra x (sa hx)
    obtain ⟨y,qy,fy⟩ := spare (c := c) len os jk mv q
    exact stitch ne pc lc px qy fx fy (lift x px y qy (all y))
  · obtain ⟨qy,all⟩ := rb y (sb hy)
    obtain ⟨x,px,fx⟩ := spare (c := c) len os jk mu p
    exact stitch ne pc lc px qy fx fy (lift x px y qy (all x))
  obtain ⟨pz,qz,path⟩ := rd z (sd hz)
  exact stitch ne pc lc pz qz fu fv (lift z pz z qz path)

#print axioms strictSerial

/-- When the test is just one bundle we can keep the two original lists. -/
theorem strictOne
    (smaller : Smaller k (Fintype.card ((E ⊕ Bool) ⊕ H)))
    (room : k ≤ Fintype.card H)
    (nl : ∀ e, ¬(g e).IsDiag) (os : Proper g s) (len : ∀ e, s e < k)
    (ne : u ≠ v) (jk : j < k) (mu : Free g s u j) (mv : Free g s v j)
    (large : ∀ e, k ≤ (L e).card)
    (p : P.card = k) (q : Q.card = k) (ht : T.card = k)
    (lift : ∀ x ∈ P, ∀ y ∈ Q, Pass T x y → Allows h w J x y) :
    ∃ d, Proper (join g (ports u v) h w) d ∧
      ∀ i, d i ∈ Sum.elim (Sum.elim L (ports P Q)) J i := by
  have few : Fintype.card E + k + 1 < Fintype.card ((E ⊕ Bool) ⊕ H) := by
    simp only [Fintype.card_sum,Fintype.card_bool]; omega
  obtain ⟨c,x,y,pc,lc,px,qy,fx,fy,f⟩ := oneBundle smaller few nl os len ne jk mu mv large p q ht
  exact stitch ne pc lc px qy fx fy (lift x px y qy f)

#print axioms strictOne
end Transfer
end
end LECC.SwSplice

open Finset
open scoped Classical
namespace LECC.SwSplice
noncomputable section

variable {E X Y : Type} {G : Finset E} {k : ℕ}

/-- A deleted port edge f and another edge e. The neighbours are taken
after deleting both ends of f and deleting e, with parallel edges counted
as separate witnesses. -/
def neighbours (l : E → Y) (r : E → X) (G : Finset E) (f e : E)
    (u : {y : Y // y ≠ l f}) : Finset X :=
  (((G.erase e).filter fun d => l d = u.val).image r).erase (r f)

private theorem volume {Y : Type} (l : E → Y)
    (reg : ∀ y, (G.filter fun d => l d = y).card = k) (R : Finset Y) :
    (G.filter fun d => l d ∈ R).card = R.card * k := by
  rw [← sum_card_fiberwise_eq_card_filter G R l]
  exact sum_const_nat fun y _ => reg y

/-- A compulsory edge with f in a regular bipartite multigraph gives
a genuine two-edge cut, one edge crossing in each direction. -/
theorem forced [Finite Y] {l : E → Y} {r : E → X} {f e : E}
    (le : ∀ y, (G.filter fun d => l d = y).card = k)
    (ri : ∀ x, (G.filter fun d => r d = x).card = k)
    (gf : f ∈ G) (ge : e ∈ G)
    (no : ¬ ∃ m : {y : Y // y ≠ l f} → X, Function.Injective m ∧
       ∀ u, m u ∈ neighbours l r G f e u) :
    ∃ U : Finset Y, ∃ B : Finset X,
      l e ∈ U ∧ r e ∉ B ∧ l f ∉ U ∧ r f ∈ B ∧
      ∀ d ∈ G, d ≠ e → d ≠ f → (l d ∈ U ↔ r d ∈ B) := by
  let N := neighbours l r G f e
  have fail : ¬ ∀ D : Finset {y : Y // y ≠ l f}, D.card ≤ (D.biUnion N).card := by
    intro all
    exact no ((all_card_le_biUnion_card_iff_existsInjective' N).mp all)
  obtain ⟨D,bad⟩ := not_forall.mp fail
  let U := D.image (fun y => y.val)
  let B := insert (r f) (D.biUnion N)
  have ex : l f ∉ U := by
    intro mem
    obtain ⟨y,_,eq⟩ := mem_image.mp mem
    exact y.property eq
  have bx : r f ∈ B := mem_insert_self ..
  have ub : B.card ≤ U.card := by
    have cr : U.card = D.card := card_image_of_injective _ Subtype.val_injective
    have := card_insert_le (r f) (D.biUnion N)
    dsimp only [B]; omega
  let A := G.filter fun d => l d ∈ U
  let Z := G.filter fun d => r d ∈ B
  have cmp : Z.card ≤ A.card := by
    dsimp [A,Z]
    rw [volume l le,volume r ri]
    exact Nat.mul_le_mul_right _ ub
  have nz : f ∉ A := fun h => ex (mem_filter.mp h).2
  have fz : f ∈ Z := mem_filter.mpr ⟨gf,bx⟩
  have sub : A.erase e ⊆ Z.erase f := by
    intro d hd
    obtain ⟨ne,ha⟩ := mem_erase.mp hd
    refine mem_erase.mpr ⟨fun eq => nz (eq ▸ ha),?_⟩
    obtain ⟨gd,ld⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨gd,?_⟩
    by_cases eq : r d = r f
    · exact eq.symm ▸ bx
    obtain ⟨u,hu,du⟩ := mem_image.mp ld
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu,mem_erase.mpr ⟨eq,
      mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,gd⟩,du.symm⟩,rfl⟩⟩⟩)
  have pos := card_pos.mpr ⟨f,fz⟩
  have less := card_le_card sub
  have ea : e ∈ A := by
    by_contra n
    rw [erase_eq_of_notMem n,card_erase_of_mem fz] at less
    omega
  have eq : A.erase e = Z.erase f := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem ea,card_erase_of_mem fz]; omega)
  have ez : r e ∉ B := by
    intro h
    have ef : e ≠ f := fun he => nz (he ▸ ea)
    have he : e ∈ Z.erase f := mem_erase.mpr ⟨ef,mem_filter.mpr ⟨ge,h⟩⟩
    rw [← eq] at he
    exact notMem_erase _ _ he
  refine ⟨U,B,(mem_filter.mp ea).2,ez,ex,bx,?_⟩
  intro d gd de df
  have iff : d ∈ A.erase e ↔ d ∈ Z.erase f := by rw [eq]
  simpa [A,Z,gd,de,df] using iff

#print axioms forced
end
end LECC.SwSplice

namespace LECC.SwSplice
noncomputable section

variable {V W E H : Type} {g : E → Sym2 V} {u v : V}
  {s : E → ℕ} {j k : ℕ} {L : E → Finset ℕ} {h : H → Sym2 W}
  {w : Bool → W} {J : H → Finset ℕ} [Fintype E] [Fintype H]
  {P Q C D : Finset ℕ}

/-- A name at a terminal, including the case that no incident list
has the original colour. -/
def Names (g : E → Sym2 V) (L : E → Finset ℕ) (enc : E → ℕ → ℕ)
    (u : V) (x d : ℕ) :=
  ∀ e, u ∈ g e → x ∈ L e → enc e x = d

/-- The inner relation can exclude any subset of the diagonal on C.
The outer certificate merges disjoint supports of two distinct entries
of C. No particular exterior colouring is supplied. -/
theorem strictMerge
    (smaller : Smaller k (Fintype.card ((E ⊕ Bool) ⊕ H)))
    (room : k ≤ Fintype.card H)
    (nl : ∀ e, ¬(g e).IsDiag) (os : Proper g s) (len : ∀ e, s e < k)
    (ne : u ≠ v) (jk : j < k) (mu : Free g s u j) (mv : Free g s v j)
    (large : ∀ e, k ≤ (L e).card)
    (p : P.card = k) (q : Q.card = k) (cp : C ⊆ P) (cq : C ⊆ Q)
    (lift : ∀ x ∈ P, ∀ y ∈ Q, (x ≠ y ∨ x ∉ C) → Allows h w J x y)
    (enc : E → ℕ → ℕ)
    (inj : ∀ e, Set.InjOn (enc e) ↑(L e))
    (consistent : ∀ e f, Adj g e f → ∀ x ∈ L e, x ∈ L f → enc e x = enc f x)
    (keep : ∀ e, ∀ x ∈ L e, x ∉ C → enc e x = x)
    (dp : Disjoint (P \ C) D) (dq : Disjoint (Q \ C) D)
    (budget : 2 * C.card ≤ k + D.card)
    (pairs : ∀ d ∈ D, ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧
      (Names g L enc u x d ∨ Names g L enc v x d) ∧
      (Names g L enc u y d ∨ Names g L enc v y d)) :
    ∃ c, Proper (join g (ports u v) h w) c ∧
      ∀ i, c i ∈ Sum.elim (Sum.elim L (ports P Q)) J i := by
  have few : Fintype.card E + k + 1 < Fintype.card ((E ⊕ Bool) ⊕ H) := by
    simp only [Fintype.card_sum,Fintype.card_bool]; omega
  let R (e : E) := (L e).image (enc e)
  have size (e : E) : k ≤ (R e).card := by
    dsimp [R]; rw [card_image_of_injOn (inj e)]
    exact large e
  let A := P \ C
  let B := Q \ C
  have total : k ≤ A.card + B.card + D.card := by
    dsimp only [A,B]
    rw [card_sdiff_of_subset cp,card_sdiff_of_subset cq]; omega
  obtain ⟨A',sa,ca⟩ := exists_subset_card_eq (show min A.card k ≤ A.card from min_le_left ..)
  obtain ⟨B',sb,cb⟩ := exists_subset_card_eq
    (show min B.card (k - A'.card) ≤ B.card from min_le_left ..)
  obtain ⟨D',sd,cd⟩ := exists_subset_card_eq (show k - A'.card - B'.card ≤ D.card by omega)
  have ad' : Disjoint A' D' := Disjoint.mono sa sd dp
  have bd' : Disjoint B' D' := Disjoint.mono sb sd dq
  obtain ⟨r,pr,lr,hit⟩ := requests smaller few nl os len ne jk mu mv size ad' bd' (by omega)
  have pre (e : E) : ∃ x ∈ L e, enc e x = r e := mem_image.mp (lr e)
  choose a ma ea using pre
  have pa : Proper g a := by
    intro e f adj eq
    apply pr e f adj
    rw [← ea,← ea,← eq]
    exact consistent e f adj _ (ma e) (eq.symm ▸ ma f)
  by_contra no
  have lock : ∀ x ∈ P, Free g a u x → ∀ y ∈ Q, Free g a v y → x = y ∧ x ∈ C := by
    intro x px fx y qy fy
    by_contra n
    apply no
    apply stitch ne pa ma px qy fx fy
    apply lift x px y qy
    by_cases eq : x = y
    · exact Or.inr fun hc => n ⟨eq,hc⟩
    exact Or.inl eq
  obtain ⟨x,px,fx⟩ := spare (c := a) len os jk mu p
  obtain ⟨y,qy,fy⟩ := spare (c := a) len os jk mv q
  have xy := (lock x px fx y qy fy).1
  have restore {o : V} {b d : ℕ} (name : Names g L enc o b d)
      (free : Free g r o d) : Free g a o b := by
    intro e he eq
    apply free e he
    rw [← ea,eq]
    exact name e he (eq ▸ ma e)
  rcases hit with ⟨b,hb,fr⟩|⟨b,hb,fr⟩|⟨d,hd,fu,fv⟩
  · obtain ⟨bp,bn⟩ := mem_sdiff.mp (sa hb)
    have free := restore (b := b) (fun e _ he => keep e b he bn) fr
    exact bn (lock b bp free y qy fy).2
  · obtain ⟨bq,bn⟩ := mem_sdiff.mp (sb hb)
    have free := restore (b := b) (fun e _ he => keep e b he bn) fr
    obtain ⟨xb,xc⟩ := lock x px fx b bq free
    exact bn (xb ▸ xc)
  obtain ⟨b,bc,l,lc,bl,nb,nl'⟩ := pairs d (sd hd)
  have same (z : ℕ) (zc : z ∈ C) (nz : Names g L enc u z d ∨ Names g L enc v z d) :
      z = x := by
    rcases nz with hu|hv
    · exact (lock z (cp zc) (restore hu fu) y qy fy).1.trans xy.symm
    exact (lock x px fx z (cq zc) (restore hv fv)).1.symm
  exact bl ((same b bc nb).trans (same l lc nl').symm)

#print axioms strictMerge
end
end LECC.SwSplice
