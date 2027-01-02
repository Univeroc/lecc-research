import LECC_SIGNED_MASK

/-!
# Positivity after selecting private arms

Every allowed contribution is +1. The proof uses only the permutation of
vertices along the two oriented ordinary rows, an alternating bit on these
vertices, and the endpoint equations on edges of the third row.
-/

open LECC.General LECC.Signed LECC.SignedStars Finset
open scoped Classical
namespace LECC.PrivateRows
noncomputable section
variable {V E : Type}

def powO : Fin 6 → ℕ := six 2 0 1 2 1 0
def powM : Fin 6 → ℕ := six 1 2 0 0 2 1
def powI : Fin 6 → ℕ := six 0 1 2 1 0 2

def bitSign (z : Fin 6) (b : Bool) : ℤ :=
  (if powI z = 0 then -1 else 1) * (if z = 5 ∧ b = true then -1 else 1)

private theorem bit_sq : ∀ (z : Fin 6) (b : Bool), bitSign z b * bitSign z b = 1 := by
  decide

private theorem bit_formula : ∀ (p : Slot) (z w : Fin 6) (b d : Bool), Keep p z →
    powO z + powI w = 2 → (z = 5 ↔ w = 5) → d = !b →
    weight p z = bitSign z b * bitSign w d := by
  intro p
  cases p <;> decide

private theorem mark_forward : ∀ (p q : Slot) (z w : Fin 6), Keep p z → Keep q w →
    powO z + powI w = 2 → z = 5 → p = .M ∧ q = .M := by
  intro p q
  cases p <;> cases q <;> decide

private theorem flip_next : ∀ (z w t : Fin 6), Keep .M w → Keep .M t →
    powO z + powI w = 2 → powM w + powM t = 2 → z = 5 → w = 5 := by
  decide

/-- One orientation condition suffices. In particular, it is enough to select
the middle row at both ends whenever it is selected at either end. -/
def SuccessorRule (next : Equiv.Perm V) (mate : V → V) (p : V → Slot) : Prop :=
  ∀ v, p v = .M → p (next v) = .M → p (mate (next v)) = .M

private theorem forward_iff [Fintype V] (next : Equiv.Perm V) (P : V → Prop)
    (closed : ∀ v, P v → P (next v)) : ∀ v, P v ↔ P (next v) := by
  let g (v : {w // P w}) : {w // P w} := ⟨next v.val,closed v.val v.property⟩
  have inj : Function.Injective g := by
    intro x y h
    exact Subtype.ext (next.injective (congrArg Subtype.val h))
  intro v
  refine ⟨closed v,fun hv => ?_⟩
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective inj ⟨next v,hv⟩
  have h : y.val = v := next.injective (congrArg Subtype.val hy)
  exact h ▸ y.property

theorem sameSign [Fintype V] (next : Equiv.Perm V) (mate : V → V) (b : V → Bool)
    (alt : ∀ v, b (next v) = !(b v)) (p : V → Slot) (rule : SuccessorRule next mate p)
    (z : V → Fin 6) (hk : ∀ v, Keep (p v) (z v))
    (hf : ∀ v, powO (z v) + powI (z (next v)) = 2)
    (hm : ∀ v, powM (z v) + powM (z (mate v)) = 2) :
    ∏ v, weight (p v) (z v) = 1 := by
  have fwd (v : V) (hv : z v = 5) : z (next v) = 5 := by
    obtain ⟨h1,h2⟩ := mark_forward _ _ _ _ (hk v) (hk (next v)) (hf v) hv
    have h3 := rule v h1 h2
    exact flip_next _ _ _ (h2 ▸ hk (next v)) (h3 ▸ hk (mate (next v))) (hf v) (hm (next v)) hv
  have flip := forward_iff next (fun v => z v = 5) fwd
  let a (v : V) := bitSign (z v) (b v)
  calc
    ∏ v, weight (p v) (z v) = ∏ v, a v * a (next v) :=
      prod_congr rfl fun v _ => bit_formula _ _ _ _ _ (hk v) (hf v) (flip v) (alt v)
    _ = ∏ v, a v * a v := by rw [prod_mul_distrib,Equiv.prod_comp next a,prod_mul_distrib]
    _ = 1 := prod_eq_one fun v _ => bit_sq _ _

structure Around (g : E → Sym2 V) (v : V) (s : Cell E) : Prop where
  om : s.o ≠ s.m
  oi : s.o ≠ s.i
  mi : s.m ≠ s.i
  covers : ∀ e, v ∈ g e ↔ e = s.o ∨ e = s.m ∨ e = s.i

structure Frame (g : E → Sym2 V) where
  s : V → Cell E
  around : ∀ v, Around g v (s v)
  next : Equiv.Perm V
  mate : V → V
  bit : V → Bool
  alt : ∀ v, bit (next v) = !(bit v)
  link : ∀ v, (s v).o = (s (next v)).i
  mid : ∀ v, (s v).m = (s (mate v)).m
  pair : ∀ v, g (s v).o = s(v,next v)
  across : ∀ v, g (s v).m = s(v,mate v)

variable {g : E → Sym2 V}

private theorem exps {v : V} {s : Cell E} (h : Around g v s) (j : Fin 6) :
    s.full.exp j s.o = powO j ∧ s.full.exp j s.m = powM j ∧ s.full.exp j s.i = powI j := by
  have H : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by revert j; decide
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Cell.full,Star.exp,six,D,powO,powM,powI,h.om,h.oi,h.mi,
      h.om.symm,h.oi.symm,h.mi.symm]

private theorem absent {v : V} {s : Cell E} (h : Around g v s) (j : Fin 6)
    {e : E} (he : v ∉ g e) : s.full.exp j e = 0 := by
  rw [h.covers, not_or, not_or] at he
  have H : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by revert j; decide
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Cell.full,Star.exp,six,D,Ne.symm he.1,Ne.symm he.2.1,Ne.symm he.2.2]

variable [Fintype V]

def Frame.total (F : Frame g) (z : V → Fin 6) := ∑ v, (F.s v).full.exp (z v)

private theorem twoEnds (F : Frame g) (z : V → Fin 6) (u v : V) (e : E)
    (h : g e = s(u,v)) (ne : u ≠ v) :
    F.total z e = (F.s u).full.exp (z u) e + (F.s v).full.exp (z v) e := by
  rw [Frame.total,Finsupp.finsetSum_apply]
  have eq : (univ.filter (fun w => w ∈ g e)) = {u,v} := by
    ext w
    simp [h,Sym2.mem_iff]
  have ex (w : V) (_ : w ∈ univ) (hw : (F.s w).full.exp (z w) e ≠ 0) : w ∈ g e :=
    Classical.byContradiction fun h' => hw (absent (F.around w) _ h')
  rw [← sum_filter_of_ne ex,eq,sum_pair ne]

theorem eqO (F : Frame g) (nl : ∀ e, ¬ (g e).IsDiag) (z : V → Fin 6) (v : V) :
    F.total z (F.s v).o = powO (z v) + powI (z (F.next v)) := by
  have ne : v ≠ F.next v := by
    intro h
    apply nl (F.s v).o
    rw [F.pair,← h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  rw [twoEnds F z v (F.next v) _ (F.pair v) ne,(exps (F.around v) _).1,F.link v,
    (exps (F.around (F.next v)) _).2.2]

theorem eqM (F : Frame g) (nl : ∀ e, ¬ (g e).IsDiag) (z : V → Fin 6) (v : V) :
    F.total z (F.s v).m = powM (z v) + powM (z (F.mate v)) := by
  have ne : v ≠ F.mate v := by
    intro h
    apply nl (F.s v).m
    rw [F.across,← h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  rw [twoEnds F z v (F.mate v) _ (F.across v) ne,(exps (F.around v) _).2.1,F.mid v,
    (exps (F.around (F.mate v)) _).2.1]


variable [Fintype E]

theorem reference (F : Frame g) (nl : ∀ e, ¬ (g e).IsDiag) :
    F.total (fun _ => 0) = target := by
  ext e
  change F.total (fun _ => 0) e = 2
  let v := (g e).out.1
  have hv : v ∈ g e := Sym2.out_fst_mem _
  rcases ((F.around v).covers e).mp hv with h | h | h
  · rw [h,eqO F nl]
    rfl
  · rw [h,eqM F nl]
    rfl
  · have h' := F.link (F.next.symm v)
    rw [Equiv.apply_symm_apply] at h'
    rw [h,← h',eqO F nl]
    rfl

theorem totalCount (F : Frame g) (nl : ∀ e, ¬ (g e).IsDiag) :
    Fintype.card V * 3 = Fintype.card E * 2 := by
  have h := congrArg Finsupp.degree (reference F nl)
  rw [Frame.total,map_sum] at h
  have hd (v : V) : ((F.s v).full.exp 0).degree = 3 := by
    change (D (F.s v).o (F.s v).m).degree = 3
    rw [D,map_add,Finsupp.degree_single,Finsupp.degree_single]
  have ht : (target : E →₀ ℕ).degree = Fintype.card E * 2 := by
    rw [Finsupp.degree_eq_sum]
    change (∑ _e : E, 2) = Fintype.card E * 2
    simp
  simpa only [hd,ht,sum_const,card_univ,smul_eq_mul] using h

theorem positiveScore (F : Frame g) (nl : ∀ e, ¬ (g e).IsDiag)
    (p : V → Slot) (rule : SuccessorRule F.next F.mate p) :
    0 < scoreOf F.s p := by
  unfold scoreOf score
  apply sum_pos'
  · intro z _
    split
    · rename_i h
      change F.total z = target at h
      by_cases hk : ∀ v, Keep (p v) (z v)
      · have hf (v : V) : powO (z v) + powI (z (F.next v)) = 2 := by
          rw [← eqO F nl,h]
          rfl
        have hm (v : V) : powM (z v) + powM (z (F.mate v)) = 2 := by
          rw [← eqM F nl,h]
          rfl
        rw [sameSign F.next F.mate F.bit F.alt p rule z hk hf hm]
        decide
      obtain ⟨v,hv⟩ := not_forall.mp hk
      have hw : weight (p v) (z v) = 0 := ite_eq_right hv
      rw [prod_eq_zero (mem_univ v) hw]
    · exact le_rfl
  · refine ⟨fun _ => 0,mem_univ _,?_⟩
    change 0 < if F.total (fun _ => 0) = target then ∏ v, weight (p v) 0 else 0
    rw [ite_eq_left (reference F nl)]
    have hp (v : V) : weight (p v) 0 = 1 := by cases p v <;> decide
    rw [prod_eq_one fun v _ => hp v]
    decide

theorem colourFrame (F : Frame g) (nl : ∀ e, ¬ (g e).IsDiag)
    (L : E → Finset ℕ) (size : ∀ e, (L e).card = 3)
    (p : V → Slot) (rule : SuccessorRule F.next F.mate p)
    (fresh : ∀ v, Special L ((F.s v).rotate (p v))) :
    ∃ f, Proper g f ∧ ∀ e, f e ∈ L e := by
  obtain ⟨f,hf,hgood⟩ := colourCells F.s p L size fresh (totalCount F nl)
    (positiveScore F nl p rule).ne'
  refine ⟨f,?_,hf⟩
  rintro e d ⟨ne,v,he,hd⟩
  obtain ⟨hom,hmi,hoi⟩ := hgood v
  rw [(F.around v).covers] at he hd
  rcases he with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;>
    first | assumption | exact Ne.symm (by assumption) | exact (ne rfl).elim

#print axioms sameSign
#print axioms positiveScore
#print axioms colourFrame

end
end LECC.PrivateRows
