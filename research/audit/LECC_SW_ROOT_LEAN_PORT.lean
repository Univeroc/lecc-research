import LECC_SW_ROOT_LEAN
import PaletteBlocks

/-!
# A real-edge expansion with a deficient vertex in every component

Each edge is replaced independently. Its list is used throughout its
replacement. The ordinary labels alternate on two paths. At every pair
of corresponding stations the k-2 parallel edges force the same two
remaining colours. Only these four unordered pairs are needed for readback.
-/

open LECC.General LECC.Hole Finset
open scoped Classical
namespace LECC.SWRoot.Port
noncomputable section

inductive Station where
  | a | b | c | d
  deriving DecidableEq

inductive Bar where
  | x0 | x1 | x2 | x3 | x4
  | y0 | y1 | y2 | y3 | y4
  deriving DecidableEq

inductive Node where
  | front (i : Station) | back (i : Station) | left | right
  deriving DecidableEq

open Station Bar Node

instance : Fintype Station := ⟨{a,b,c,d},by intro i; cases i <;> simp⟩
instance : Fintype Bar := ⟨{x0,x1,x2,x3,x4,y0,y1,y2,y3,y4},by intro i; cases i <;> simp⟩

abbrev Slot (k : ℕ) := Bar ⊕ (Station × Fin (k-2))
abbrev Edges (E : Type) (k : ℕ) := E × Slot k
abbrev Vertices (V E : Type) := V ⊕ (E × Node)

variable {V E : Type} {k : ℕ} {g : E → Sym2 V} {s : E → ℕ} {e f : E}
  {L : E → Finset ℕ} {i j : Slot k}

def inside (e : E) (t : Node) : Vertices V E := .inr (e,t)

def ends (k : ℕ) (g : E → Sym2 V) : Edges E k → Sym2 (Vertices V E)
  | (e,.inl x0) => s(.inl (g e).out.1, inside e (front a))
  | (e,.inl x1) => s(inside e (front a), inside e (front b))
  | (e,.inl x2) => s(inside e (front b), inside e (front c))
  | (e,.inl x3) => s(inside e (front c), inside e (front d))
  | (e,.inl x4) => s(inside e (front d), .inl (g e).out.2)
  | (e,.inl y0) => s(inside e left, inside e (back b))
  | (e,.inl y1) => s(inside e (back b), inside e (back d))
  | (e,.inl y2) => s(inside e (back d), inside e (back a))
  | (e,.inl y3) => s(inside e (back a), inside e (back c))
  | (e,.inl y4) => s(inside e (back c), inside e right)
  | (e,.inr (r,_)) => s(inside e (front r), inside e (back r))

theorem loopless (k : ℕ) (g : E → Sym2 V) : ∀ i, ¬ (ends k g i).IsDiag := by
  rintro ⟨e,(b|⟨r,z⟩)⟩
  · cases b <;> simp [ends,inside,Sym2.mk_isDiag_iff]
  simp [ends,inside,Sym2.mk_isDiag_iff]

theorem old {v : V} :
    Sum.inl v ∈ ends k g (e,i) ↔
      (i = .inl x0 ∧ v = (g e).out.1) ∨ (i = .inl x4 ∧ v = (g e).out.2) := by
  rcases i with u|⟨r,z⟩
  · cases u <;> simp [ends,inside,Sym2.mem_iff]
  simp [ends,inside,Sym2.mem_iff]

theorem owner {t : Node} (h : inside f t ∈ ends k g (e,i)) : f = e := by
  rcases i with u|⟨r,z⟩
  · cases u <;> simp [ends,inside,Sym2.mem_iff] at h <;> grind
  simp [ends,inside,Sym2.mem_iff] at h
  grind

def rank : Slot k → ℕ
  | .inl x1 | .inl x3 | .inl y1 | .inl y3 => 1
  | .inl _ => 0
  | .inr (_,z) => z.val + 2

def atBar : Node → ℕ → Bar
  | front a, n => if n = 0 then x0 else x1
  | front b, n => if n = 0 then x2 else x1
  | front c, n => if n = 0 then x2 else x3
  | front d, n => if n = 0 then x4 else x3
  | back a, n => if n = 0 then y2 else y3
  | back b, n => if n = 0 then y0 else y1
  | back c, n => if n = 0 then y4 else y3
  | back d, n => if n = 0 then y2 else y1
  | left, _ => y0
  | right, _ => y4

def station : Node → Station
  | front r | back r => r
  | _ => a

theorem at_bar {t : Node} {r : Bar} (h : inside e t ∈ ends k g (e,.inl r)) :
    atBar t (rank (k := k) (.inl r)) = r := by
  cases r <;> simp [ends,inside,Sym2.mem_iff] at h <;>
    first | subst t; rfl | rcases h with rfl | rfl <;> rfl

theorem at_spoke {t : Node} {r : Station} {z : Fin (k-2)}
    (h : inside e t ∈ ends k g (e,.inr (r,z))) : station t = r := by
  simp [ends,inside,Sym2.mem_iff] at h
  rcases h with rfl|rfl <;> rfl

theorem rank_lt (two : 2 ≤ k) (i : Slot k) : rank i < k := by
  rcases i with r|⟨r,z⟩
  · cases r <;> simp only [rank] <;> omega
  simp only [rank]
  omega

theorem rank_unique {t : Node} (hi : inside e t ∈ ends k g (e,i))
    (hj : inside e t ∈ ends k g (e,j)) (eq : rank i = rank j) : i = j := by
  rcases i with r|⟨r,z⟩ <;> rcases j with u|⟨u,w⟩
  · exact congrArg Sum.inl ((at_bar hi).symm.trans
      ((congrArg (atBar t) eq).trans (at_bar hj)))
  · cases r <;> simp only [rank] at eq <;> omega
  · cases u <;> simp only [rank] at eq <;> omega
  have h := (at_spoke hi).symm.trans (at_spoke hj)
  have hw : z = w := by
    simp only [rank] at eq
    exact Fin.ext (Nat.add_right_cancel eq)
  rw [h,hw]

def ordinary (_two : 2 ≤ k) (s : E → ℕ) (e : E) (i : Slot k) : ℕ :=
  Equiv.swap 0 (s e) (rank i)

theorem ordinary_ok (two : 2 ≤ k) (nl : ∀ e, ¬(g e).IsDiag)
    (ok : Proper g s) (bd : ∀ e, s e < k) :
    Proper (ends k g) (fun h => ordinary two s h.1 h.2) ∧
    ∀ h : Edges E k, ordinary two s h.1 h.2 < k := by
  constructor
  · rintro ⟨e,i⟩ ⟨f,j⟩ ⟨ne,(v|⟨h,t⟩),hi,hj⟩ eq
    · have pv (e : E) (i : Slot k) (hv : Sum.inl v ∈ ends k g (e,i)) :
          v ∈ g e ∧ ordinary two s e i = s e := by
        rcases old.mp hv with ⟨rfl,he⟩|⟨rfl,he⟩
        · exact ⟨he.symm ▸ Sym2.out_fst_mem _,by simp [ordinary,rank]⟩
        exact ⟨he.symm ▸ Sym2.out_snd_mem _,by simp [ordinary,rank]⟩
      obtain ⟨ve,se⟩ := pv _ _ hi
      obtain ⟨vf,sf⟩ := pv _ _ hj
      by_cases same : e = f
      · subst f
        have diff : (g e).out.1 ≠ (g e).out.2 := by
          intro h
          exact nl e ((Sym2.mk_fst_out_snd_out (g e)) ▸
            (Sym2.mk_isDiag_iff.mpr h : s((g e).out.1,(g e).out.2).IsDiag))
        have a := old.mp hi
        have b := old.mp hj
        grind
      exact ok _ _ ⟨same,v,ve,vf⟩ (se.symm.trans (eq.trans sf))
    · have he := owner hi
      have hf := owner hj
      subst e
      subst f
      exact ne (congrArg (Prod.mk h) (rank_unique hi hj
        ((Equiv.swap 0 (s h)).injective eq)))
  rintro ⟨e,i⟩
  have hi := rank_lt two i
  have he := bd e
  dsimp only [ordinary]
  by_cases a : rank i = 0
  · simpa [a] using he
  by_cases b : rank i = s e
  · rw [b,Equiv.swap_apply_right]
    omega
  rwa [Equiv.swap_apply_of_ne_of_ne a b]

#print axioms loopless
#print axioms old
#print axioms owner
#print axioms at_bar
#print axioms at_spoke
#print axioms rank_lt
#print axioms rank_unique
#print axioms ordinary_ok

variable {w : Edges E k → ℕ}

def lists (L : E → Finset ℕ) (i : Edges E k) := L i.1

def spare (w : Edges E k → ℕ) (L : E → Finset ℕ) (e : E) (r : Station) :=
  L e \ univ.image (fun z : Fin (k-2) => w (e,.inr (r,z)))

/-- At either end of the bundle the two bars exhaust precisely the same pair. -/
theorem pair_at (pr : Proper (ends k g) w) (fit : ∀ i, w i ∈ lists L i)
    (sz : (L e).card = k) (t : Node) (r : Station) (u v : Bar) (ne : u ≠ v)
    (hu : inside e t ∈ ends k g (e,.inl u)) (hv : inside e t ∈ ends k g (e,.inl v))
    (hs : ∀ z : Fin (k-2), inside e t ∈ ends k g (e,.inr (r,z))) :
    {w (e,.inl u),w (e,.inl v)} = spare w L e r := by
  let m (z : Fin (k-2)) := w (e,.inr (r,z))
  have inj : Function.Injective m := by
    intro i j eq
    by_contra bad
    exact pr _ _ ⟨by simp [bad],_,hs i,hs j⟩ eq
  have sub : univ.image m ⊆ L e := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact fit (e,.inr (r,z))
  have diff : w (e,.inl u) ≠ w (e,.inl v) := pr _ _ ⟨by simp [ne],_,hu,hv⟩
  have bar (b : Bar) (h : inside e t ∈ ends k g (e,.inl b)) :
      w (e,.inl b) ∈ spare w L e r := by
    refine mem_sdiff.mpr ⟨fit _,?_⟩
    intro h'
    obtain ⟨z,_,eq⟩ := mem_image.mp h'
    exact pr _ _ ⟨by simp,_,hs z,h⟩ eq
  apply eq_of_subset_of_card_le
  · intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact bar u hu
    rw [mem_singleton] at h
    exact h.symm ▸ bar v hv
  change (L e \ univ.image m).card ≤ _
  rw [card_sdiff_of_subset sub,sz,card_image_of_injective _ inj,card_univ,
    Fintype.card_fin,card_pair diff]
  omega

theorem unordered {u v r t : ℕ} (h : ({u,v} : Finset ℕ) = {r,t}) (ne : u ≠ v) :
    (u = r ∧ v = t) ∨ (u = t ∧ v = r) := by
  have a : u ∈ ({r,t} : Finset ℕ) := h ▸ mem_insert_self _ _
  have b : v ∈ ({r,t} : Finset ℕ) := h ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at a b
  grind

/-- Four unordered pairs suffice, without a separate parity lemma. -/
theorem transmit (pr : Proper (ends k g) w) (fit : ∀ i, w i ∈ lists L i)
    (sz : (L e).card = k) : w (e,.inl x0) = w (e,.inl x4) := by
  let W (r : Bar) := w (e,.inl r)
  have same (r : Station) (i j u v : Bar) (ne : i ≠ j) (ns : u ≠ v)
      (hi : inside e (front r) ∈ ends k g (e,.inl i))
      (hj : inside e (front r) ∈ ends k g (e,.inl j))
      (hu : inside e (back r) ∈ ends k g (e,.inl u))
      (hv : inside e (back r) ∈ ends k g (e,.inl v)) :
      W i ≠ W j ∧ ((W i = W u ∧ W j = W v) ∨ (W i = W v ∧ W j = W u)) := by
    have h1 := pair_at pr fit sz _ r i j ne hi hj (fun _ => Sym2.mem_mk_left _ _)
    have h2 := pair_at pr fit sz _ r u v ns hu hv (fun _ => Sym2.mem_mk_right _ _)
    have diff : W i ≠ W j := pr _ _ ⟨by simp [ne],_,hi,hj⟩
    exact ⟨diff,unordered (h1.trans h2.symm) diff⟩
  have A := same a x0 x1 y2 y3 (by decide) (by decide) (Sym2.mem_mk_right _ _)
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  have B := same b x1 x2 y0 y1 (by decide) (by decide) (Sym2.mem_mk_right _ _)
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  have C := same c x2 x3 y3 y4 (by decide) (by decide) (Sym2.mem_mk_right _ _)
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  have D := same d x3 x4 y1 y2 (by decide) (by decide) (Sym2.mem_mk_right _ _)
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  change W x0 = W x4
  grind only

theorem readback (sz : ∀ e, (L e).card = k) (sol : Sol (ends k g) (lists L)) :
    Sol g L := by
  obtain ⟨w,pr,fit⟩ := sol
  have pick (e : E) (v : V) (ve : v ∈ g e) :
      ∃ r : Bar, Sum.inl v ∈ ends k g (e,.inl r) ∧ w (e,.inl r) = w (e,.inl x0) := by
    have h := ve
    rw [← Sym2.mk_fst_out_snd_out (g e),Sym2.mem_iff] at h
    rcases h with h | h
    · exact ⟨x0,old.mpr (Or.inl ⟨rfl,h⟩),rfl⟩
    exact ⟨x4,old.mpr (Or.inr ⟨rfl,h⟩),(transmit pr fit (sz e)).symm⟩
  refine ⟨fun e => w (e,.inl x0),?_,fun e => fit (e,.inl x0)⟩
  rintro e f ⟨ne,v,ve,vf⟩ eq
  obtain ⟨i,hi,ei⟩ := pick _ _ ve
  obtain ⟨j,hj,ej⟩ := pick _ _ vf
  exact pr _ _ ⟨by simp [ne],_,hi,hj⟩ (ei.trans (eq.trans ej.symm))

#print axioms pair_at
#print axioms unordered
#print axioms transmit
#print axioms readback

theorem leaf (h : inside e left ∈ ends k g (f,i)) : (f,i) = (e,.inl y0) := by
  have eq := owner h
  subst f
  rcases i with r|⟨r,z⟩
  · cases r <;> simp [ends,inside,Sym2.mem_iff] at h ⊢
  simp [ends,inside,Sym2.mem_iff] at h

/-- If a set had no positive-degree defect it would be closed under
incidence. Propagate absence from the leaf through both paths. -/
theorem every_piece (three : 3 ≤ k) (pr : Proper (ends k g) w) (bd : ∀ i, w i < k) :
    EveryPiece (ends k g) w k := by
  rintro U ⟨⟨e,i⟩,hi⟩
  by_contra no
  let absent (r : Slot k) := (e,r) ∉ U
  have step (t : Node) (r u : Slot k)
      (hr : inside e t ∈ ends k g (e,r)) (hu : inside e t ∈ ends k g (e,u))
      (out : absent r) : absent u := by
    intro insideU
    exact no ⟨inside e t,⟨(e,u),insideU,hu⟩,w (e,r),bd _,fun h hh th =>
      pr _ _ ⟨fun eq => out (eq ▸ hh),_,th,hr⟩⟩
  have l : absent (.inl y0) := by
    intro hy
    have miss : ∃ j < k, w (e,.inl y0) ≠ j := by
      by_cases z : w (e,.inl y0) = 0
      · exact ⟨1,by omega,by omega⟩
      exact ⟨0,by omega,z⟩
    obtain ⟨j,hj,nj⟩ := miss
    refine no ⟨inside e left,⟨(e,.inl y0),hy,Sym2.mem_mk_left _ _⟩,j,hj,?_⟩
    rintro ⟨f,r⟩ _ h
    rw [leaf h]
    exact nj
  have m := step (back b) (.inl y0) (.inl y1) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) l
  have n := step (back d) (.inl y1) (.inl y2) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) m
  have o' := step (back a) (.inl y2) (.inl y3) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) n
  have p' := step (back c) (.inl y3) (.inl y4) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) o'
  have spokes (r : Station) (z : Fin (k-2)) : absent (.inr (r,z)) := by
    have fromBar (u : Bar) (h : inside e (back r) ∈ ends k g (e,.inl u)) :=
      step (back r) (.inl u) (.inr (r,z)) h (Sym2.mem_mk_right _ _)
    cases r
    · exact fromBar y2 (Sym2.mem_mk_right _ _) n
    · exact fromBar y0 (Sym2.mem_mk_right _ _) l
    · exact fromBar y3 (Sym2.mem_mk_right _ _) o'
    · exact fromBar y1 (Sym2.mem_mk_right _ _) m
  let z : Fin (k-2) := ⟨0,by omega⟩
  have frontBar (r : Station) (u : Bar) (h : inside e (front r) ∈ ends k g (e,.inl u)) :=
    step (front r) (.inr (r,z)) (.inl u) (Sym2.mem_mk_left _ _) h (spokes r z)
  have all (r : Slot k) : absent r := by
    rcases r with u|⟨r,j⟩
    · cases u
      · exact frontBar a x0 (Sym2.mem_mk_right _ _)
      · exact frontBar a x1 (Sym2.mem_mk_left _ _)
      · exact frontBar b x2 (Sym2.mem_mk_left _ _)
      · exact frontBar c x3 (Sym2.mem_mk_left _ _)
      · exact frontBar d x4 (Sym2.mem_mk_left _ _)
      · exact l
      · exact m
      · exact n
      · exact o'
      · exact p'
    exact spokes r j
  exact all i hi

theorem edge_count [Fintype E] (three : 3 ≤ k) :
    Fintype.card (Edges E k) = Fintype.card E * (4*k+2) := by
  have sb : Fintype.card Bar = 10 := by decide
  have ss : Fintype.card Station = 4 := by decide
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,sb,ss]
  congr 1
  omega

/-- No connectedness or defect is required of the original graph. -/
theorem from_bad [Fintype E] (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < k)
    (large : ∀ i, k ≤ (L i).card) (no : ¬ Sol g L) :
    HasLeast k (Fintype.card E * (4*k+2)) := by
  choose A sub sz using fun i => exists_subset_card_eq (large i)
  have failure : ¬ Sol g A := by
    rintro ⟨w,pr,fit⟩
    exact no ⟨w,pr,fun i => sub i (fit i)⟩
  by_cases three : 3 ≤ k
  · obtain ⟨pr,lt⟩ := ordinary_ok (show 2 ≤ k by omega) nl ok bd
    rw [← edge_count three]
    exact of_every_piece (L := lists A) (loopless k g) pr lt (every_piece three pr lt)
      (fun i => (sz i.1).ge) (fun sol => failure (readback sz sol))
  exact (failure (LECC.PaletteBlocks.smallDegree k (by omega) V E g nl s ok bd A sz)).elim

/-- The unbounded equivalence uses *connected* positive-degree short roots.
It makes no claim about invoking either direction at the same edge bound. -/
theorem target_iff_below : TargetWithWitness ↔ ∀ k n, Below k n := by
  refine ⟨below_of_target,?_⟩
  rintro h V E inst g nl k ⟨s,ok,bd⟩ L large
  by_contra bad
  obtain ⟨W,D,ft,_,a,p,B,H⟩ := from_bad nl ok bd large bad
  exact H.bad (h k (Fintype.card D + 1) W D (Nat.lt_succ_self _) a p B H.toShort)

theorem target_iff_no_least :
    Target ↔ ∀ k cap, ¬ HasLeast k cap := by
  rw [target_iff_targetWithWitness,target_iff_below]
  constructor
  · rintro h k cap ⟨V,E,ft,_,g,p,L,H⟩
    exact H.bad (h k (Fintype.card E + 1) V E (Nat.lt_succ_self _) g p L H.toShort)
  intro no k n V E ft lt g p L H
  by_contra bad
  exact no k _ (least_of_failure ⟨V,E,ft,rfl,g,p,L,H,bad⟩)

#print axioms leaf
#print axioms every_piece
#print axioms edge_count
#print axioms from_bad
#print axioms target_iff_below
#print axioms target_iff_no_least

end
end LECC.SWRoot.Port
