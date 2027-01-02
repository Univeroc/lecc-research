import LECC_U3_DIFF_OVERLAP
import LECC_U3_DIFF_COLUMNS
import Mathlib.Data.Fintype.Prod

/-!
# A prescribed color at a full-numbered row incidence

The required color is used in its specified row. It need not be used
on the specified edge. Real color 0 is allowed throughout.
-/
noncomputable section
namespace U3DiffPrivate

open Finset U3DiffOverlap
open scoped Classical

variable {E B I : Type} (G : Grid E B I)

def fav (S : Finset E) (e : E) : Finset E := S.filter (fun f => G.Better f e)

def Fits (S : Finset E) (L : E → Finset ℕ) (w : E → ℕ) : Prop :=
  (∀ e ∈ S, w e ∈ L e) ∧
    ∀ e ∈ S, ∀ f ∈ S, G.Meets e f → w e = w f → e = f

def Room (S : Finset E) (L : E → Finset ℕ) : Prop :=
  ∀ e ∈ S, (fav G S e).card < (L e).card

theorem shrink_room (S : Finset E) (L : E → Finset ℕ) (r : Room G S L)
    (θ : ℕ) (M : Finset E)
    (matching : G.Stable (S.filter (fun e => θ ∈ L e)) M) :
    Room G (S \ M) (fun e => (L e).erase θ) := by
  intro e he
  dsimp only
  obtain ⟨hs,out⟩ := mem_sdiff.mp he
  have sub : fav G (S \ M) e ⊆ fav G S e := by
    intro f hf
    obtain ⟨h,m⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨(mem_sdiff.mp h).1,m⟩
  by_cases hit : θ ∈ L e
  · obtain ⟨w,m,b⟩ := matching.covers e (mem_filter.mpr ⟨hs,hit⟩) out
    have strict : fav G (S \ M) e ⊂ fav G S e := by
      refine ⟨sub,?_⟩
      intro rev
      have inside := rev (mem_filter.mpr ⟨(mem_filter.mp (matching.sub m)).1,b⟩)
      exact (mem_sdiff.mp (mem_filter.mp inside).1).2 m
    have step := card_lt_card strict
    have big := r e hs
    rw [card_erase_of_mem hit]
    omega
  rw [erase_eq_of_notMem hit]
  exact (card_le_card sub).trans_lt (r e hs)

theorem request_aux (S : Finset E) (sub : S ⊆ G.edges)
    (L : E → Finset ℕ) (r : Room G S L) (θ : ℕ) (p : E) (hp : p ∈ S)
    (hit : θ ∈ L p) :
    ∃ w, Fits G S L w ∧
      (G.num p = G.q → ∃ f ∈ S, G.row f = G.row p ∧ w f = θ) := by
  induction S using Finset.strongInductionOn generalizing L θ p with
  | _ S ih =>
    let T := S.filter (fun e => θ ∈ L e)
    obtain ⟨M,matchM⟩ := G.stable T ((filter_subset _ _).trans sub)
    have tp : p ∈ T := mem_filter.mpr ⟨hp,hit⟩
    have someM : M.Nonempty := by
      by_cases m : p ∈ M
      · exact ⟨p,m⟩
      obtain ⟨f,mf,_⟩ := matchM.covers p tp m
      exact ⟨f,mf⟩
    have strict : S \ M ⊂ S := by
      obtain ⟨f,mf⟩ := someM
      refine ⟨sdiff_subset,?_⟩
      intro rev
      exact (mem_sdiff.mp (rev (mem_filter.mp (matchM.sub mf)).1)).2 mf
    let D := fun e => (L e).erase θ
    have small : Room G (S \ M) D := shrink_room G S L r θ M matchM
    have smaller : ∃ w, Fits G (S \ M) D w := by
      rcases (S \ M).eq_empty_or_nonempty with empty|⟨e,me⟩
      · exact ⟨0,by simp [empty,Fits]⟩
      obtain ⟨x,mx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (small e me))
      obtain ⟨w,h,_⟩ := ih (S \ M) strict (sdiff_subset.trans sub) D small x e me mx
      exact ⟨w,h⟩
    obtain ⟨w,ok⟩ := smaller
    let f := fun e => if e ∈ M then θ else w e
    have off (e) (hs : e ∈ S) (no : e ∉ M) : w e ≠ θ ∧ w e ∈ L e :=
      mem_erase.mp (ok.1 e (mem_sdiff.mpr ⟨hs,no⟩))
    refine ⟨f,⟨?_,?_⟩,?_⟩
    · intro e he
      unfold f
      split
      next m => exact (mem_filter.mp (matchM.sub m)).2
      next m => exact (off e he m).2
    · intro a ha b hb meet eq
      unfold f at eq
      split at eq <;> split at eq
      · exact matchM.matching a (by assumption) b (by assumption) meet
      · exact ((off b hb (by assumption)).1 eq.symm).elim
      · exact ((off a ha (by assumption)).1 eq).elim
      · exact ok.2 a (mem_sdiff.mpr ⟨ha,by assumption⟩) b
          (mem_sdiff.mpr ⟨hb,by assumption⟩) meet eq
    intro full
    by_cases pm : p ∈ M
    · exact ⟨p,hp,rfl,by simp [f,pm]⟩
    obtain ⟨e,em,h⟩ := matchM.covers p tp pm
    have es := (mem_filter.mp (matchM.sub em)).1
    rcases h with h|h
    · exact ⟨e,es,h.1,by simp [f,em]⟩
    exact (not_lt_of_ge (G.top e (sub es)) (full ▸ h.2)).elim

theorem plain (L : E → Finset ℕ) (r : Room G G.edges L) :
    ∃ w, Fits G G.edges L w := by
  rcases G.edges.eq_empty_or_nonempty with empty|⟨e,me⟩
  · exact ⟨0,by simp [empty,Fits]⟩
  obtain ⟨x,mx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (r e me))
  obtain ⟨w,h,_⟩ := request_aux G G.edges Subset.rfl L r x e me mx
  exact ⟨w,h⟩

theorem better_count (e : E) (he : e ∈ G.edges) (r : ℕ)
    (lo : ∀ y ∈ G.edges, G.row y = G.row e → r ≤ G.num y) :
    (fav G G.edges e).card ≤ G.q-r := by
  have em : G.num e ∈ Icc r G.q := mem_Icc.mpr ⟨lo e he rfl,G.top e he⟩
  have bound : (fav G G.edges e).card ≤ ((Icc r G.q).erase (G.num e)).card := by
    apply card_le_card_of_injOn G.num
    · intro y hy
      obtain ⟨ys,h⟩ := mem_filter.mp hy
      apply mem_erase.mpr
      rcases h with h|h
      · exact ⟨h.2.ne,mem_Icc.mpr ⟨lo y ys h.1,G.top y ys⟩⟩
      · exact ⟨h.2.ne',mem_Icc.mpr ⟨(lo e he rfl).trans h.2.le,G.top y ys⟩⟩
    · intro a ha b hb eq
      obtain ⟨ma,ba⟩ := mem_filter.mp ha
      obtain ⟨mb,bb⟩ := mem_filter.mp hb
      exact Grid.same_slot (G := G) (e := e) (j := G.num b) ⟨ma,ba,eq⟩ ⟨mb,bb,rfl⟩
  rw [card_erase_of_mem em,Nat.card_Icc] at bound
  omega

#print axioms request_aux
#print axioms plain
#print axioms better_count


open U3DiffOverlap.Columns

variable [Fintype B] [Fintype I] [DecidableEq I]
variable {d : ℕ} {P : B → Finset I} {u : B × I → ℕ}

def Domain (P : B → Finset I) : Finset (B × I) :=
  univ.filter (fun e => e.2 ∈ P e.1)

@[simp]
theorem dom {e : B × I} : e ∈ Domain P ↔ e.2 ∈ P e.1 := by simp [Domain]

structure Numbering (P : B → Finset I) (d : ℕ) (u : B × I → ℕ) : Prop where
  lo : ∀ e, e.2 ∈ P e.1 → 1 ≤ u e
  hi : ∀ e, e.2 ∈ P e.1 → u e ≤ d
  apart : ∀ a, a.2 ∈ P a.1 → ∀ b, b.2 ∈ P b.1 →
    (a.1 = b.1 ∨ a.2 = b.2) → u a = u b → a = b

def Numbering.grid (hu : Numbering P d u) : Grid (B × I) B I where
  edges := Domain P
  row := Prod.fst
  col := Prod.snd
  num := u
  q := d
  pos e m := hu.lo e (dom.mp m)
  top e m := hu.hi e (dom.mp m)
  unique a ma b mb := hu.apart a (dom.mp ma) b (dom.mp mb)

omit [Fintype I] in
theorem number (left : ∀ b, (P b).card = d) (right : ∀ i, (occ P i).card ≤ d) :
    ∃ u, Numbering P d u := by
  obtain ⟨A,h⟩ := decompose d P left right
  have find (e : B × I) (m : e.2 ∈ P e.1) : ∃ j, A j e.1 = e.2 := by
    have eq : univ.image (fun j => A j e.1) = P e.1 := by
      apply eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨j,_,rfl⟩ := mem_image.mp hi
        exact h.member j _
      · rw [card_image_of_injective _ (h.col e.1),card_univ,Fintype.card_fin,left]
    rw [← eq] at m
    obtain ⟨j,_,ok⟩ := mem_image.mp m
    exact ⟨j,ok⟩
  let u : B × I → ℕ := fun e => if m : e.2 ∈ P e.1 then (find e m).choose.val+1 else 0
  have access (e : B × I) (m : e.2 ∈ P e.1) :
      ∃ j, A j e.1 = e.2 ∧ u e = j.val+1 :=
    ⟨(find e m).choose,(find e m).choose_spec,by simp [u,m]⟩
  refine ⟨u,⟨?_,?_,?_⟩⟩
  · intro e m
    obtain ⟨_,_,eq⟩ := access e m
    omega
  · intro e m
    obtain ⟨j,_,eq⟩ := access e m
    omega
  intro a ma b mb meet eq
  obtain ⟨i,ai,ia⟩ := access a ma
  obtain ⟨j,bj,jb⟩ := access b mb
  have ij : i = j := Fin.ext (by omega)
  subst j
  rcases meet with r|r
  · exact Prod.ext r (ai.symm.trans ((congrArg (A i) r).trans bj))
  · exact Prod.ext (h.row i (ai.trans (r.trans bj.symm))) r

omit [Fintype I] in
theorem number_top (left : ∀ b, (P b).card = d) (right : ∀ i, (occ P i).card ≤ d)
    (e : B × I) (me : e.2 ∈ P e.1) : ∃ u, Numbering P d u ∧ u e = d := by
  obtain ⟨u,h⟩ := number left right
  let p := Equiv.swap (u e) d
  have ok (a) (m : a.2 ∈ P a.1) : 1 ≤ p (u a) ∧ p (u a) ≤ d := by
    have lo := h.lo a m
    have hi := h.hi a m
    have el := h.lo e me
    have eh := h.hi e me
    by_cases eq : u a = u e
    · rw [eq,show p (u e) = d from Equiv.swap_apply_left _ _]
      omega
    by_cases eq' : u a = d
    · rw [eq',show p d = u e from Equiv.swap_apply_right _ _]
      omega
    rw [show p (u a) = u a from Equiv.swap_apply_of_ne_of_ne eq eq']
    exact ⟨lo,hi⟩
  exact ⟨p ∘ u,⟨fun a m => (ok a m).1,fun a m => (ok a m).2,
    fun a ha b hb meet eq => h.apart a ha b hb meet (p.injective eq)⟩,Equiv.swap_apply_left _ _⟩

#print axioms number
#print axioms number_top


def Painted (P : B → Finset I) (L : B × I → Finset ℕ) (w : B × I → ℕ) : Prop :=
  (∀ e, e.2 ∈ P e.1 → w e ∈ L e) ∧
    ∀ a, a.2 ∈ P a.1 → ∀ b, b.2 ∈ P b.1 →
      (a.1 = b.1 ∨ a.2 = b.2) → w a = w b → a = b

theorem Numbering.convert (hu : Numbering P d u)
    {L : B × I → Finset ℕ} {f : B × I → ℕ}
    (ok : Fits hu.grid hu.grid.edges L f) : Painted P L f := by
  exact ⟨fun e m => ok.1 e (dom.mpr m),
    fun e m y n => ok.2 e (dom.mpr m) y (dom.mpr n)⟩

theorem paint_plain (L : B × I → Finset ℕ)
    (left : ∀ b, (P b).card = d) (right : ∀ i, (occ P i).card ≤ d)
    (big : ∀ e, e.2 ∈ P e.1 → d ≤ (L e).card) : ∃ w, Painted P L w := by
  obtain ⟨v,h⟩ := number left right
  have room : Room h.grid h.grid.edges L := by
    intro e he
    have c := better_count h.grid e he 1 (fun y hy _ => h.grid.pos y hy)
    have lo := h.grid.pos e he
    have hi := h.grid.top e he
    have ge : h.grid.q ≤ (L e).card := big e (dom.mp he)
    omega
  obtain ⟨w,m⟩ := plain h.grid L room
  exact ⟨w,h.convert m⟩

theorem paint_request (L : B × I → Finset ℕ) (hu : Numbering P d u)
    (minRank : B → ℕ) (miss : ∀ e, e.2 ∈ P e.1 → minRank e.1 ≤ u e)
    (len : ∀ e, e.2 ∈ P e.1 → d < (L e).card + minRank e.1)
    (a : B × I) (mem : a.2 ∈ P a.1) (hi : u a = d) (θ : ℕ) (hit : θ ∈ L a) :
    ∃ w, Painted P L w ∧ ∃ f : B × I, f.2 ∈ P f.1 ∧ f.1 = a.1 ∧ w f = θ := by
  have room : Room hu.grid hu.grid.edges L := by
    intro e he
    have c := better_count hu.grid e he (minRank e.1) (by
      intro y hy eq
      change y.1 = e.1 at eq
      rw [← eq]
      exact miss y (dom.mp hy))
    have le : minRank e.1 ≤ hu.grid.q :=
      (miss e (dom.mp he)).trans (hu.hi e (dom.mp he))
    have ge : hu.grid.q < (L e).card + minRank e.1 := len e (dom.mp he)
    omega
  obtain ⟨w,m,k⟩ := request_aux hu.grid hu.grid.edges Subset.rfl L room θ a (dom.mpr mem) hit
  obtain ⟨f,memf,eq,r⟩ := k hi
  exact ⟨w,hu.convert m,f,dom.mp memf,eq,r⟩

#print axioms paint_plain
#print axioms paint_request

end U3DiffPrivate
end
