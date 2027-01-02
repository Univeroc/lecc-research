import DIRECT_FINISH_TWO
namespace LECC.TwinLayout
open General TwinJoin
open scoped Classical
variable {V E : Type} (g : E → Sym2 V) (L : E → Finset ℕ)
theorem pushOK {P : E → Prop} {c : E → ℕ} (hp : PrefixOK g L P c)
    {e : E} {a : ℕ} (un : ¬ P e) (only : residual g L P c e = {a}) :
    PrefixOK g L (fun f => P f ∨ f = e) (fun f => if f = e then a else c f) := by
  have hm : a ∈ residual g L P c e := by simp [only]
  obtain ⟨fit,avoid⟩ := Finset.mem_filter.mp hm
  have ne : ∀ f, P f → f ≠ e := fun f p eq => un (eq ▸ p)
  constructor
  · rintro f (p|rfl)
    · simpa [ne f p] using hp.1 f p
    · simpa using fit
  · intro f t h j adj
    rcases h with p|rfl <;> rcases j with q|rfl
    · simpa [ne f p,ne t q] using hp.2 f t p q adj
    · obtain ⟨z,v,u,w⟩ := adj
      simpa [ne f p] using Ne.symm (avoid f p ⟨Ne.symm z,v,w,u⟩)
    · simpa [ne t q] using avoid t q adj
    · exact (adj.1 rfl).elim

theorem normalize (S : Finset E) (P : E → Prop) (c : E → ℕ)
    (hp : PrefixOK g L P c) (all : ∀ e, ¬ P e → e ∈ S) :
    ∃ Q b, Forced g L P c Q b ∧ PrefixOK g L Q b ∧
      (∀ e, P e → Q e) ∧ ∀ x : Rest Q, (D g L Q b x).card ≠ 1 := by
  induction S using Finset.strongInductionOn generalizing P c with
  | _ S ih =>
    by_cases stop : ∀ x : Rest P, (D g L P c x).card ≠ 1
    · exact ⟨P,c,.stop P c,hp,fun _ h => h,stop⟩
    push Not at stop
    obtain ⟨⟨e,un⟩,he⟩ := stop
    obtain ⟨a,only⟩ := Finset.card_eq_one.mp he
    have small := Finset.erase_ssubset (all e un)
    obtain ⟨Q,b,h,ok,inc,done⟩ := ih _ small _ _ (pushOK g L hp un only)
      (fun f hf => Finset.mem_erase.mpr ⟨fun eq => hf (.inr eq),all f (fun p => hf (.inl p))⟩)
    exact ⟨Q,b,.push un only h,ok,fun f p => inc f (.inl p),done⟩
#print axioms normalize
end LECC.TwinLayout
namespace LECC.TwinLayout
open General TwinJoin
theorem exactObstruction {V E : Type} [Fintype E] (g : E → Sym2 V) (L : E → Finset ℕ)
    (P : E → Prop) (c : E → ℕ) (hp : PrefixOK g L P c)
    (d : Rest P → Bool) (color : ∀ x y : Rest P, Adj g x.val y.val → d x ≠ d y) :
    (∃ w, Extends g L P c w) ↔
      ∀ Q b, Forced g L P c Q b → ∀ x : Rest Q, (D g L Q b x).Nonempty := by
  constructor
  · rintro ⟨w,hw⟩ Q b h x
    obtain ⟨_,u,hu⟩ := (exactExtension g L Q b).mp ⟨w,(chainEq g L h w).mp hw⟩
    exact ⟨u x,hu.2 x⟩
  · intro good
    obtain ⟨Q,b,h,ok,inc,stop⟩ := normalize g L Finset.univ P c hp
      (fun e _ => Finset.mem_univ e)
    let back : Rest Q → Rest P := fun x => ⟨x.val,fun p => x.property (inc _ p)⟩
    exact (terminalExact g L h ok (fun x => d (back x))
      (fun x y => color (back x) (back y)) stop).mpr (good Q b h)
#print axioms pushOK
#print axioms exactObstruction
end LECC.TwinLayout
