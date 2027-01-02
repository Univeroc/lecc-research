import LECC_HOLE_MONO

/-! # The exposed vertices of a bipartite region are all on the larger side -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {P Q : V → Prop}

variable {B : V → Prop}

def Bipartition (g : E → Sym2 V) (T : Finset E) (B : V → Prop) : Prop :=
  ∀ ⦃i⦄, i ∈ T → ∃ u v, g i = s(u,v) ∧ B u ∧ ¬ B v

omit [Fintype E] in
theorem Bipartition.swap (cut : Bipartition g T B) :
    Bipartition g T (fun u => ¬ B u) := by
  intro i hi
  obtain ⟨u,v,ends,bu,bv⟩ := cut hi
  exact ⟨v,u,ends.trans Sym2.eq_swap,bv,not_not.mpr bu⟩

omit [Fintype E] in
theorem Bipartition.restrict (cut : Bipartition g T B) (sub : X ⊆ T) :
    Bipartition g X B :=
  fun _ hx => cut (sub hx)

omit [Fintype E] in
theorem Bipartition.unique (cut : Bipartition g T B) (hi : i ∈ T) (ui : u ∈ g i)
    (vi : v ∈ g i) (bu : B u) (bv : B v) : u = v := by
  obtain ⟨x,y,ends,bx,byy⟩ := cut hi
  rw [ends,Sym2.mem_iff] at ui vi
  exact (ui.resolve_right fun h => byy (h ▸ bu)).trans
    (vi.resolve_right fun h => byy (h ▸ bv)).symm

def bank (g : E → Sym2 V) (T : Finset E) (B : V → Prop) := (verticesOf g T).filter B

omit [Fintype E] in
theorem Bipartition.count (cut : Bipartition g T B) (M : Matching g T) :
    (bank g T B).card = T.card := by
  have one : ∀ i ∈ T, ∃ v, v ∈ g i ∧ B v := by
    intro i hi
    obtain ⟨v,u,ends,bv,_⟩ := cut hi
    exact ⟨v,by simp [ends],bv⟩
  choose f hf bf using one
  symm
  apply card_bij f
  · exact fun i hi => mem_filter.mpr ⟨atVertex.mpr ⟨i,hi,hf i hi⟩,bf i hi⟩
  · intro i hi j hj eq
    by_contra ne
    exact M hi hj ⟨ne,f i hi,hf i hi,eq.symm ▸ hf j hj⟩
  intro v hv
  obtain ⟨vt,bv⟩ := mem_filter.mp hv
  obtain ⟨i,hi,vi⟩ := atVertex.mp vt
  exact ⟨i,hi,cut.unique hi (hf i hi) vi (bf i hi) bv⟩

def Larger (g : E → Sym2 V) (T : Finset E) (B : V → Prop) : Prop :=
  (bank g T B).card = (bank g T (fun v => ¬ B v)).card + 1

theorem Shortage.larger (A : Shortage g L k e c a P) (cut : Bipartition g (region g L e c) B)
    (tr : Travel g L e c i d) (ui : u ∈ g i) (miss : ¬ Hit g (region g L e c) i d a u)
    (bu : B u) : Larger g (region g L e c) B := by
  let M := mono (region g L e c) i d a
  have mat : Matching g M := Near.matching (tr.near A.base)
  have sub : M ⊆ region g L e c := fun _ h => (inMono.mp h).1
  have no : u ∉ verticesOf g M := mt hitMono.mp miss
  have no' : u ∉ (verticesOf g M).filter B := fun h => no (mem_filter.mp h).1
  have b₁ : bank g (region g L e c) B = insert u (bank g M B) := by
    ext x
    simp only [bank,mem_filter,A.vertices tr ui miss,mem_insert]
    by_cases h : x = u <;> simp [h,M,bu]
  have b₂ : bank g (region g L e c) (fun v => ¬ B v) = bank g M (fun v => ¬ B v) := by
    ext x
    simp only [bank,mem_filter,A.vertices tr ui miss,mem_insert]
    by_cases h : x = u <;> simp [h,M,bu]
  unfold Larger
  rw [b₁,b₂,card_insert_of_notMem (show u ∉ bank g M B from no'),
    (cut.restrict sub).count mat,(cut.swap.restrict sub).count mat]

omit [Fintype E] in
theorem Larger.notSwap (h : Larger g T B) : ¬ Larger g T (fun v => ¬ B v) := by
  intro h'
  have le : (bank g T (fun v => ¬ ¬ B v)).card ≥
      (bank g T B).card := by
    rw [show (fun v => ¬ ¬ B v) = B from funext fun v => propext not_not]
  have lt : (bank g T B).card < (bank g T B).card :=
    lt_of_le_of_lt le <| lt_of_lt_of_le (Nat.lt_succ_self _) <| h'.symm.le.trans
      (Nat.le_succ _ |>.trans h.symm.le)
  exact lt_irrefl _ lt

theorem Shortage.which (A : Shortage g L k e c a P) (cut : Bipartition g (region g L e c) B)
    (big : Larger g (region g L e c) B) (tr : Travel g L e c i d)
    (ui : u ∈ g i) (bu : B u) : P u ∧ ¬ Hit g (region g L e c) i d a u := by
  obtain ⟨x,xi,px,nx⟩ := A.lacks tr
  have bx : B x := not_not.mp fun n => big.notSwap (A.larger cut.swap tr xi nx n)
  exact cut.unique tr.here xi ui bx bu ▸ And.intro px nx

#print axioms Bipartition.count
#print axioms Shortage.larger
#print axioms Shortage.which

end
end LECC.Hole
