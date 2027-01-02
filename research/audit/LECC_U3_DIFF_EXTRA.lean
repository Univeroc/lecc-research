import LECC_U3_DIFF_RESERVE

/-!
# Adding the one high edge of the unrestricted row
-/
noncomputable section
namespace U3DiffPrivate

open Finset U3DiffOverlap Reserve
open scoped Classical

theorem skip_count {E B I : Type} (G : Grid E B I) (e : E) (he : e ∈ G.edges)
    (r w : ℕ) (lo : ∀ y ∈ G.edges, G.row y = G.row e → r ≤ G.num y)
    (inrange : w ∈ Icc r G.q) (ne : w ≠ G.num e)
    (skip : ∀ f ∈ G.edges, G.Better f e → G.num f ≠ w) :
    (fav G G.edges e).card + r < G.q := by
  have em : G.num e ∈ Icc r G.q := mem_Icc.mpr ⟨lo e he rfl,G.top e he⟩
  have rm : w ∈ (Icc r G.q).erase (G.num e) := mem_erase.mpr ⟨ne,inrange⟩
  have cap : (fav G G.edges e).card ≤ (((Icc r G.q).erase (G.num e)).erase w).card := by
    apply card_le_card_of_injOn G.num
    · intro y hy
      obtain ⟨ys,h⟩ := mem_filter.mp hy
      apply mem_erase.mpr
      refine ⟨skip y ys h,mem_erase.mpr ?_⟩
      rcases h with h|h
      · exact ⟨h.2.ne,mem_Icc.mpr ⟨lo y ys h.1,G.top y ys⟩⟩
      · exact ⟨h.2.ne',mem_Icc.mpr ⟨(lo e he rfl).trans h.2.le,G.top y ys⟩⟩
    · intro a ha b hb eq
      obtain ⟨ma,ba⟩ := mem_filter.mp ha
      obtain ⟨mb,bb⟩ := mem_filter.mp hb
      exact Grid.same_slot (G := G) (e := e) (j := G.num b) ⟨ma,ba,eq⟩ ⟨mb,bb,rfl⟩
  have pair := card_pos.mpr (show ((Icc r G.q).erase (G.num e)).Nonempty from ⟨w,rm⟩)
  rw [card_erase_of_mem rm,card_erase_of_mem em,Nat.card_Icc] at cap
  rw [card_erase_of_mem em,Nat.card_Icc] at pair
  omega

variable {n : ℕ} {P : Row n → Finset (Col n)} {q : Row n} {c : Col n}
    {u : Cell n → ℕ} {h : Row n → ℕ} {L : Lists n}

def extra (P : Row n → Finset (Col n)) (q : Row n) (c : Col n) (b : Row n) :=
  if b = q then insert c (P b) else P b

@[simp] theorem in_extra {e : Cell n} :
    e.2 ∈ extra P q c e.1 ↔ e = (q,c) ∨ e.2 ∈ P e.1 := by
  rcases e with ⟨b,i⟩
  by_cases eq : b = q <;> simp [extra,eq]

def raise (q : Row n) (c : Col n) (u : Cell n → ℕ) (e : Cell n) :=
  if e = (q,c) then n+1 else u e

structure Plan (P : Row n → Finset (Col n)) (q : Row n) (c : Col n)
    (u : Cell n → ℕ) (h : Row n → ℕ) : Prop where
  gap : c ∉ P q
  num : Numbering P n u
  low : ∀ e, e.2 ∈ P e.1 → h e.1 ≤ u e
  pos : ∀ b, 1 ≤ h b

namespace Plan

theorem old (p : Plan P q c u h) {e : Cell n} (me : e.2 ∈ P e.1) :
    e ≠ (q,c) := by
  rintro rfl
  exact p.gap me

theorem keep (p : Plan P q c u h) {e : Cell n} (me : e.2 ∈ P e.1) :
    raise q c u e = u e := ite_eq_right (p.old me)

theorem raised (p : Plan P q c u h) : Numbering (extra P q c) (n+1) (raise q c u) := by
  refine ⟨?_,?_,?_⟩
  · intro e me
    rcases in_extra.mp me with rfl|m
    · simp [raise]
    rw [p.keep m]
    exact p.num.lo e m
  · intro e me
    rcases in_extra.mp me with rfl|m
    · simp [raise]
    rw [p.keep m]
    exact (p.num.hi e m).trans (Nat.le_succ _)
  intro e me f mf meet eq
  rcases in_extra.mp me with rfl|m <;> rcases in_extra.mp mf with rfl|t
  · rfl
  · rw [p.keep t,raise,ite_eq_left rfl] at eq
    exact absurd eq (Nat.ne_of_gt (Nat.lt_succ_of_le (p.num.hi _ t)))
  · rw [p.keep m,raise,ite_eq_left rfl] at eq
    exact absurd eq (Nat.ne_of_lt (Nat.lt_succ_of_le (p.num.hi _ m)))
  rw [p.keep m,p.keep t] at eq
  exact p.num.apart _ m _ t meet eq

abbrev board (p : Plan P q c u h) := p.raised.grid

theorem base (p : Plan P q c u h) {e : Cell n} :
    e ∈ p.board.edges ↔ e = (q,c) ∨ e.2 ∈ P e.1 := dom.trans in_extra

theorem rank (p : Plan P q c u h) {e : Cell n} (me : e.2 ∈ P e.1) :
    p.board.num e = u e := p.keep me

theorem peak (p : Plan P q c u h) : p.board.num (q,c) = n+1 := by
  change raise q c u (q,c) = _
  simp [raise]

theorem prev (p : Plan P q c u h) {e : Cell n} (me : e.2 ∈ P e.1) :
    ∀ y ∈ p.board.edges, p.board.row y = p.board.row e →
       h e.1 ≤ p.board.num y := by
  intro y my eq
  rcases p.base.mp my with rfl|m
  · rw [p.peak]
    exact (p.low _ me).trans ((p.num.hi _ me).trans (Nat.le_succ _))
  change y.1 = e.1 at eq
  rw [p.rank m,← eq]
  exact p.low _ m


theorem blocked (p : Plan P q c u h)
    (len : ∀ e, e.2 ∈ P e.1 → n < (L e).card + h e.1)
    (bonus : (∀ e, e.2 ∈ P e.1 → e.2 = c → n+1 < (L e).card + h e.1) ∨
      (∀ e, e.2 ∈ P e.1 → e.2 = c → u e < n))
    (e : Cell n) (me : e.2 ∈ P e.1) :
    (fav p.board p.board.edges e).card < (L e).card := by
  have inE : e ∈ p.board.edges := p.base.mpr (.inr me)
  have small := p.num.hi _ me
  have low := p.low _ me
  have out := p.prev me
  have le := len e me
  have top : p.board.q = n+1 := rfl
  by_cases eq : e.2 = c
  · rcases bonus with long|gap
    · have suff := long _ me eq
      have k := better_count p.board e inE (h e.1) out
      rw [top] at k
      omega
    have less := gap _ me eq
    have skip (f) (fm : f ∈ p.board.edges) (better : p.board.Better f e) :
        p.board.num f ≠ n := by
      rcases better with row|col
      · rw [p.rank me] at row
        omega
      rcases p.base.mp fm with rfl|m
      · rw [p.peak]
        omega
      rw [p.rank m]
      exact (gap f m (col.1.trans eq)).ne
    have ne : n ≠ p.board.num e := by rw [p.rank me]; omega
    have range : n ∈ Icc (h e.1) p.board.q :=
      mem_Icc.mpr ⟨low.trans small,Nat.le_succ _⟩
    have k := skip_count p.board e inE _ _ out range ne skip
    rw [top] at k
    omega
  have skip (f) (fm : f ∈ p.board.edges) (better : p.board.Better f e) :
      p.board.num f ≠ n+1 := by
    rcases p.base.mp fm with rfl|m
    · rcases better with row|col
      · rw [p.rank me,p.peak] at row
        omega
      exact (eq col.1.symm).elim
    rw [p.rank m]
    exact (Nat.lt_succ_of_le (p.num.hi _ m)).ne
  have ne : n+1 ≠ p.board.num e := by rw [p.rank me]; omega
  have range : n+1 ∈ Icc (h e.1) p.board.q := mem_Icc.mpr ⟨by omega,le_rfl⟩
  have k := skip_count p.board e inE _ _ out range ne skip
  rw [top] at k
  omega

def Fine (p : Plan P q c u h) (L : Lists n) : Prop :=
  ∀ e : Cell n, e.2 ∈ P e.1 → (fav p.board p.board.edges e).card < (L e).card

theorem duty (p : Plan P q c u h) :
    (fav p.board p.board.edges (q,c)).card ≤ n := by
  have le := better_count p.board (q,c) (p.base.mpr (.inl rfl)) 1
    (fun y my _ => p.board.pos _ my)
  exact le

theorem weak (p : Plan P q c u h) (fit : p.Fine L) (low : n ≤ (L (q,c)).card) :
    Weak p.board p.board.edges L (q,c) := by
  intro e me
  rcases p.base.mp me with rfl|m
  · exact ⟨p.duty.trans low,fun no => (no rfl).elim⟩
  exact ⟨(fit _ m).le,fun _ => fit _ m⟩

theorem room (p : Plan P q c u h) (fit : p.Fine L) (low : n < (L (q,c)).card) :
    Room p.board p.board.edges L := by
  intro e me
  rcases p.base.mp me with rfl|m
  · exact p.duty.trans_lt low
  exact fit _ m

theorem high (p : Plan P q c u h) {a : Cell n} {θ : ℕ}
    (m : a.2 ∈ P a.1) (hi : u a = n) (away : a.2 ≠ c ∨ θ ∉ L (q,c)) :
    Highest p.board p.board.edges L a θ := by
  intro f mf hit eq
  rw [p.rank m,hi]
  rcases p.base.mp mf with rfl|mem
  · exact (away.elim (fun ne => ne eq.symm) (fun no => no hit)).elim
  rw [p.rank mem]
  exact p.num.hi _ mem

theorem guard (p : Plan P q c u h) {z : Col n} {φ : ℕ}
    (m : z ∈ P q) (hi : u (q,z) = n)
    (hit : φ ∈ L (q,z)) (avoid : φ ∉ L (q,c)) :
    Witness p.board p.board.edges L (q,c) (q,z) φ := by
  refine ⟨p.base.mpr (.inr m),hit,avoid,p.high m hi (.inr avoid),rfl,?_⟩
  rw [p.rank m,p.peak,hi]
  omega


theorem ordinary (p : Plan P q c u h) (fit : p.Fine L) (low : n < (L (q,c)).card) :
    ∃ w, Painted (extra P q c) L w := by
  obtain ⟨w,ok⟩ := plain p.board L (p.room fit low)
  exact ⟨w,p.raised.convert ok⟩

theorem defend (p : Plan P q c u h) {z : Col n} {φ : ℕ}
    (fit : p.Fine L) (low : n ≤ (L (q,c)).card)
    (m : z ∈ P q) (hi : u (q,z) = n)
    (hit : φ ∈ L (q,z)) (avoid : φ ∉ L (q,c)) :
    ∃ w, Painted (extra P q c) L w := by
  obtain ⟨w,ok,_⟩ := Reserve.one p.board Subset.rfl (p.weak fit low) (p.guard m hi hit avoid)
  exact ⟨w,p.raised.convert ok⟩

theorem demand (p : Plan P q c u h) {a : Cell n} {θ : ℕ}
    (fit : p.Fine L) (low : n < (L (q,c)).card)
    (m : a.2 ∈ P a.1) (hi : u a = n)
    (hit : θ ∈ L a) (away : a.2 ≠ c ∨ θ ∉ L (q,c)) :
    ∃ w, Painted (extra P q c) L w ∧
      ∃ f : Cell n, f.2 ∈ extra P q c f.1 ∧ f.1 = a.1 ∧ w f = θ := by
  obtain ⟨w,ok,f,mem,row,col⟩ := Reserve.ask p.board Subset.rfl (p.room fit low)
    (p.base.mpr (.inr m)) hit (p.high m hi away)
  exact ⟨w,p.raised.convert ok,f,dom.mp mem,row,col⟩

def omitOne (L : Lists n) (d : Cell n) (θ : ℕ) (e : Cell n) :=
  if e = d then (L e).erase θ else L e

theorem defend_demand (p : Plan P q c u h) {a : Cell n} {θ φ : ℕ} {z : Col n}
    (fit : p.Fine L) (low : n < (L (q,c)).card)
    (m : a.2 ∈ P a.1) (hi : u a = n) (hit : θ ∈ L a)
    (mz : z ∈ P q) (hz : u (q,z) = n)
    (hzφ : φ ∈ L (q,z)) (away : φ ∉ (L (q,c)).erase θ) :
    ∃ w, Painted (extra P q c) L w ∧
      ∃ f : Cell n, f.2 ∈ extra P q c f.1 ∧ f.1 = a.1 ∧ w f = θ := by
  let D := omitOne L (q,c) θ
  have old (e : Cell n) (mem : e.2 ∈ P e.1) : D e = L e := ite_eq_right (p.old mem)
  have new : D (q,c) = (L (q,c)).erase θ := ite_eq_left rfl
  have safe : p.Fine D := by
    intro e me
    rw [old e me]
    exact fit _ me
  have size : n ≤ (D (q,c)).card := by
    rw [new]
    by_cases inL : θ ∈ L (q,c)
    · rw [card_erase_of_mem inL]
      omega
    rw [erase_eq_of_notMem inL]
    omega
  have out : θ ∉ D (q,c) := by rw [new]; exact notMem_erase _ _
  have inside : θ ∈ D a := by rw [old a m]; exact hit
  have whereφ : φ ∈ D (q,z) := by rw [old (q,z) mz]; exact hzφ
  have outφ : φ ∉ D (q,c) := by rw [new]; exact away
  obtain ⟨w,ok,f,mem,row,col⟩ := Reserve.two p.board Subset.rfl (p.weak safe size)
    (p.base.mpr (.inr m)) inside (p.high m hi (.inr out)) out (p.guard mz hz whereφ outφ)
  have done := p.raised.convert ok
  refine ⟨w,⟨?_,done.2⟩,f,dom.mp mem,row,col⟩
  intro e me
  have inD := done.1 _ me
  rcases in_extra.mp me with rfl|mi
  · rw [new] at inD
    exact (mem_erase.mp inD).2
  rw [old _ mi] at inD
  exact inD

#print axioms blocked
#print axioms ordinary
#print axioms defend
#print axioms demand
#print axioms defend_demand
end Plan
end U3DiffPrivate
end
