import LECC_U3_DIFF_CORES

/-! From a solution on encoded row palettes to the original lists. -/
noncomputable section
namespace U3DiffPrivate.RowCore
open Finset U3DiffOverlap Profile
open scoped Classical

variable {n : ℕ} {P : Finset ℕ} {x : Word n} {L : Lists n}
    {b d : Row n} {i j : Col n} {a : ℕ}
    {A : Row n → Finset (Col n)} {w : Cell n → ℕ}

def code (P : Finset ℕ) (a : ℕ) :=
  if a ∈ P then Rectangle.code P a + 1 else P.card + 2 + 2*a

def token (P : Finset ℕ) (t : ℕ) :=
  if t = 0 then 1 else P.card + 3 + 2*t

def tokens (P : Finset ℕ) (r : ℕ) := (range r).image (token P)

def synth (L : Lists n) (P : Finset ℕ) (b : Row n) :=
  (base L b).image (code P) ∪ tokens P (gap L b)

theorem code.small (m : a ∈ P) : code P a ≤ P.card+1 := by
  rw [code,ite_eq_left m]
  exact rankTag.cap (P := P) (some ⟨a,m⟩)

theorem code.high (P : Finset ℕ) (a : ℕ) : 1 < code P a := by
  unfold code
  have := Rectangle.positive P a
  split <;> omega

theorem code.injective (P : Finset ℕ) : Function.Injective (code P) := by
  intro a b e
  by_cases ma : a ∈ P <;> by_cases mb : b ∈ P
  · rw [code,ite_eq_left ma,code,ite_eq_left mb] at e
    exact Rectangle.injective P (Nat.succ.inj e)
  · have := code.small ma
    rw [show code P b = P.card+2+2*b from ite_eq_right mb] at e
    omega
  · have := code.small mb
    rw [show code P a = P.card+2+2*a from ite_eq_right ma] at e
    omega
  rw [code,ite_eq_right ma,code,ite_eq_right mb] at e
  omega

theorem token.injective (P : Finset ℕ) : Function.Injective (token P) := by
  intro a b e
  unfold token at e
  split at e <;> split at e <;> omega

theorem code.out (P : Finset ℕ) (a t : ℕ) : code P a ≠ token P t := by
  unfold token
  have := code.high P a
  split
  · omega
  by_cases m : a ∈ P
  · have := code.small m
    omega
  rw [code,ite_eq_right m]
  omega

theorem token_size (P : Finset ℕ) (r : ℕ) : (tokens P r).card = r := by
  rw [tokens,card_image_of_injective _ (token.injective P),card_range]

theorem token_one {r : ℕ} (pos : 0 < r) : 1 ∈ tokens P r :=
  mem_image.mpr ⟨0,mem_range.mpr pos,by simp [token]⟩

theorem names_size (sz : Normalize.lengths L) (P : Finset ℕ) (b : Row n) :
    (synth L P b).card = n+1 := by
  have dis : Disjoint ((base L b).image (code P)) (tokens P (gap L b)) := by
    apply disjoint_left.mpr
    intro t mt nt
    obtain ⟨a,_,rfl⟩ := mem_image.mp mt
    obtain ⟨v,_,e⟩ := mem_image.mp nt
    exact code.out P a v e.symm
  rw [synth,card_union_of_disjoint dis,token_size,
    card_image_of_injective _ (code.injective P),sizes sz]

theorem positive (c : ℕ) (mc : c ∈ synth L P b) : 1 ≤ c := by
  rcases mem_union.mp mc with hit|tmp
  · obtain ⟨a,_,rfl⟩ := mem_image.mp hit
    exact (code.high P a).le
  obtain ⟨t,_,rfl⟩ := mem_image.mp tmp
  unfold token
  split <;> omega

theorem token_missing (m : w (b,i) ∈ tokens P (gap L b)) (a : ℕ) :
    w (b,i) ≠ code P a := by
  obtain ⟨t,_,eq⟩ := mem_image.mp m
  rw [← eq]
  exact (code.out _ _ _).symm

def blank (L : Lists n) (P : Finset ℕ) (A : Row n → Finset (Col n))
    (w : Cell n → ℕ) (b : Row n) :=
  univ.filter (fun i => i ∉ A b ∨ w (b,i) ∈ tokens P (gap L b))

@[simp] theorem mem_blank :
    i ∈ blank L P A w b ↔ i ∉ A b ∨ w (b,i) ∈ tokens P (gap L b) := by
  simp only [blank,mem_filter,mem_univ,true_and]

structure Provisional (L : Lists n) (x : Word n) (P : Finset ℕ)
    (A : Row n → Finset (Col n)) (w : Cell n → ℕ) : Prop where
  incl : ∀ b i, i ∈ A b → w (b,i) ∈ synth L P b
  avoid : ∀ b i, i ∈ A b → x i ∈ base L b → w (b,i) ≠ code P (x i)
  prop : ∀ a, a.2 ∈ A a.1 → ∀ c, c.2 ∈ A c.1 →
    (a.1 = c.1 ∨ a.2 = c.2) → w a = w c → a = c

theorem Provisional.count (h : Provisional L x P A w) (b : Row n)
    (D : Finset ℕ) (enough : ∀ i ∈ A b, w (b,i) ∈ tokens P (gap L b) → w (b,i) ∈ D) :
    (blank L P A w b).card ≤ D.card + (A b)ᶜ.card := by
  let J := blank L P A w b
  let f := fun i => w (b,i)
  have cap : (J ∩ A b).image f ⊆ D := by
    intro a ma
    obtain ⟨i,mi,rfl⟩ := mem_image.mp ma
    obtain ⟨bl,m⟩ := mem_inter.mp mi
    exact enough _ m ((mem_blank.mp bl).resolve_left (not_not.mpr m))
  have inj : Set.InjOn f ↑(J ∩ A b) := by
    intro v mv s ms eq
    exact congrArg Prod.snd (h.prop (b,v) (mem_inter.mp mv).2 (b,s) (mem_inter.mp ms).2
      (Or.inl rfl) eq)
  have le := card_le_card cap
  rw [card_image_of_injOn inj] at le
  have sub : J \ A b ⊆ (A b)ᶜ := fun _ m => mem_compl.mpr (mem_sdiff.mp m).2
  have cut := card_inter_add_card_sdiff J (A b)
  change J.card ≤ _
  have := card_le_card sub
  omega

theorem Provisional.recover (h : Provisional L x P A w) (m : i ∉ blank L P A w b) :
    ∃ c ∈ base L b, w (b,i) = code P c ∧ c ≠ x i := by
  have sub : i ∈ A b := Classical.byContradiction fun mi => m (mem_blank.mpr (Or.inl mi))
  have real := (mem_union.mp (h.incl b i sub)).resolve_right
    (fun tmp => m (mem_blank.mpr (Or.inr tmp)))
  obtain ⟨c,mc,eq⟩ := mem_image.mp real
  exact ⟨c,mc,eq.symm,by rintro rfl; exact h.avoid _ _ sub mc eq.symm⟩

theorem Provisional.actual (h : Provisional L x P A w) (fixed : Fixed L univ)
    (hall : ∀ b, Room L x b (blank L P A w b)) : Extends L x := by
  choose f inj privs using fun b => Demand.sdr _ _ (hall b)
  have pick (b : Row n) (i : Col n) :
      ∃ c, c ∈ Residue L x (b,i) ∧
        (i ∈ blank L P A w b → c = f b i ∧ c ∈ avail L b i) ∧
        (i ∉ blank L P A w b → i ∈ A b ∧ c ∈ base L b ∧ w (b,i) = code P c) := by
    by_cases m : i ∈ blank L P A w b
    · obtain ⟨ne,av⟩ := mem_priv.mp (privs b i m)
      exact ⟨f b i,mem_erase.mpr ⟨ne,(mem_avail.mp av).1⟩,fun _ => ⟨rfl,av⟩,
        fun out => (out m).elim⟩
    obtain ⟨c,mc,eq,ne⟩ := h.recover m
    exact ⟨c,mem_erase.mpr ⟨ne,mem_base.mp mc _⟩,fun bad => (m bad).elim,
      fun _ => ⟨Classical.byContradiction fun off => m (mem_blank.mpr (Or.inl off)),mc,eq⟩⟩
  choose g allowed using pick
  refine ⟨fun e => g e.1 e.2,fun e => (allowed e.1 e.2).1,?_⟩
  rintro ⟨b,i⟩ ⟨d,j⟩ meet eq
  change b = d ∨ i = j at meet
  change g b i = g d j at eq
  have real (r : Row n) (s : Col n) : g r s ∈ L (r,s) :=
    (mem_erase.mp (allowed r s).1).2
  have outside (r : Row n) (s : Col n) (m : s ∈ blank L P A w r)
      (t : Row n) (v : Col n) (a : r = t ∨ s = v) (val : g r s = g t v) :
      (r,s) = (t,v) := by
    obtain ⟨er,mr⟩ := (allowed r s).2.1 m
    by_cases rt : r = t
    · subst t
      by_cases bl : v ∈ blank L P A w r
      · exact Prod.ext rfl (inj r m bl ((er.symm.trans val).trans
          ((allowed r v).2.1 bl).1))
      have ms := ((allowed r v).2.2 bl).2.1
      rw [← val] at ms
      exact ((mem_avail.mp mr).2 ms).elim
    have sv := a.resolve_left rt
    subst v
    have mt := real t s
    rw [← val] at mt
    exact (fixed.apart rt mr mt).elim
  by_cases mi : i ∈ blank L P A w b
  · exact outside b i mi d j meet eq
  by_cases mj : j ∈ blank L P A w d
  · exact (outside d j mj b i (meet.imp Eq.symm Eq.symm) eq.symm).symm
  obtain ⟨bi,_,ei⟩ := (allowed b i).2.2 mi
  obtain ⟨dj,_,ej⟩ := (allowed d j).2.2 mj
  exact h.prop _ bi _ dj meet (ei.trans ((congrArg _ eq).trans ej.symm))

#print axioms names_size
#print axioms Provisional.count
#print axioms Provisional.actual
end U3DiffPrivate.RowCore
end
