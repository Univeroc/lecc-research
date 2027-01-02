import LECC_PIN_PORT
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic

/-!
# One short star and the full target

The two directions are deliberately bounded by numbers of edges.
A statement requiring a short star on fewer than n edges is stronger
than the full-list statement up to n. The converse below uses k copies
and may use k*n edges.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Ports
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {p : V} {k n : ℕ}

theorem mapProper {W : Type} {i : V → W} (hi : Function.Injective i)
    {c : E → ℕ} : Proper (fun e => (g e).map i) c ↔ Proper g c := by
  constructor
  · rintro h e f ⟨ne,v,he,hf⟩
    exact h e f ⟨ne,i v,Sym2.mem_map.mpr ⟨v,he,rfl⟩,Sym2.mem_map.mpr ⟨v,hf,rfl⟩⟩
  rintro h e f ⟨ne,w,he,hf⟩
  obtain ⟨v,ve,rfl⟩ := Sym2.mem_map.mp he
  obtain ⟨u,uf,eq⟩ := Sym2.mem_map.mp hf
  exact h e f ⟨ne,v,ve,hi eq ▸ uf⟩

theorem Shorter.full (sm : Shorter k n) : Smaller k n := by
  intro V E inst less g nl s hr bd L size
  by_cases pos : 0 < k
  · let g' := fun e => (g e).map some
    have nl' (e) : ¬(g' e).IsDiag := fun h => nl e
      ((Sym2.isDiag_map (Option.some_injective V)).mp h)
    have non (e) : none ∉ g' e := by simp [g',Sym2.mem_map]
    have leg : Proper g' s := (mapProper (Option.some_injective V)).mpr hr
    obtain ⟨c,ok,mem⟩ := sm _ _ less g' nl' s leg bd none
      ⟨0,pos,fun e he => (non e he).elim⟩ L (fun e he => (non e he).elim) (fun e _ => size e)
    exact ⟨c,(mapProper (Option.some_injective V)).mp ok,mem⟩
  exact ⟨s,hr,fun e => (pos (Nat.zero_lt_of_lt (bd e))).elim⟩

def copies (g : E → Sym2 V) : Fin k × E → Sym2 (Fin k × V) :=
  fun a => (g a.2).map (Prod.mk a.1)

theorem copyMem {i j : Fin k} {v : V} {e : E} :
    (i,v) ∈ copies g (j,e) ↔ j = i ∧ v ∈ g e := by
  simp [copies,Sym2.mem_map,and_comm]

theorem copyFree (nl : ∀ e, ¬(g e).IsDiag) :
    ∀ a : Fin k × E, ¬(copies g a).IsDiag := by
  rintro ⟨i,e⟩ h
  exact nl e ((Sym2.isDiag_map (show Function.Injective (Prod.mk i : V → _) from
    fun _ _ eq => (Prod.mk.inj eq).2)).mp h)

def fan (g : E → Sym2 V) (p : V) :=
  star (copies (k := k) g) (fun i => (i,p))

theorem fanOrdinary {s : E → ℕ} (hr : Proper g s) (bd : ∀ e, s e < k)
    (miss : ∃ j < k, ∀ e, p ∈ g e → s e ≠ j) :
    ∃ t, Proper (fan (k := k) g p) t ∧ ∀ a, t a < k := by
  obtain ⟨j,hj,free⟩ := miss
  let u := (⟨j,hj⟩ : Fin k)
  let val (i : Fin k) (e : E) := Equiv.swap u i (⟨s e,bd e⟩ : Fin k)
  let t : (Fin k × E) ⊕ Fin k → ℕ := Sum.elim (fun a => (val a.1 a.2).val) Fin.val
  have avail (i : Fin k) (e : E) (he : p ∈ g e) : (val i e).val ≠ i.val := by
    intro eq
    have eq' : val i e = Equiv.swap u i u := by simpa using (Fin.ext eq : val i e = i)
    exact free e he (congrArg Fin.val ((Equiv.swap u i).injective eq'))
  refine ⟨t,properStar.mpr ⟨?_,fun _ _ eq => Fin.ext eq⟩,?_⟩
  · rintro ⟨i,v⟩ (⟨j,e⟩|j) (⟨l,f⟩|l) he hf ne
    · change (i,v) ∈ copies g (j,e) at he
      change (i,v) ∈ copies g (l,f) at hf
      obtain ⟨rfl,ve⟩ := copyMem.mp he
      obtain ⟨rfl,vf⟩ := copyMem.mp hf
      intro eq
      exact hr e f ⟨fun h => ne (by rw [h]),v,ve,vf⟩
        (congrArg Fin.val ((Equiv.swap u _).injective (Fin.ext eq)))
    · change (i,v) = (l,p) at hf
      cases hf
      obtain ⟨rfl,ve⟩ := copyMem.mp he
      exact avail _ _ ve
    · change (i,v) = (j,p) at he
      cases he
      obtain ⟨rfl,vf⟩ := copyMem.mp hf
      exact Ne.symm (avail _ _ vf)
    exact fun eq => ne (congrArg Sum.inr (Fin.ext eq))
  rintro (⟨i,e⟩|i)
  · exact (val i e).isLt
  exact i.isLt

#print axioms Shorter.full
#print axioms fanOrdinary

theorem fanRead {L : E → Finset ℕ} {P : Finset ℕ} {x : ℕ}
    (cp : P.card = k) (hx : x ∈ P)
    {c : (Fin k × E) ⊕ Fin k → ℕ} (hc : Proper (fan g p) c)
    (mem : ∀ a, c a ∈ Sum.elim
      (fun t : Fin k × E => if p ∈ g t.2 then insert x (L t.2) else L t.2)
      (fun _ => P) a) :
    ∃ a, Proper g a ∧ ∀ e, a e ∈ L e := by
  obtain ⟨safe,inj⟩ := properStar.mp hc
  let r (i : Fin k) := c (.inr i)
  have sub : univ.image r ⊆ P := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact mem (.inr i)
  have eq : univ.image r = P := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,cp])
  obtain ⟨i,_,hi⟩ := mem_image.mp (show x ∈ univ.image r by rwa [eq])
  refine ⟨fun e => c (.inl (i,e)),?_,?_⟩
  · rintro e f ⟨ne,v,ve,vf⟩
    exact safe (i,v) _ _ (copyMem.mpr ⟨rfl,ve⟩) (copyMem.mpr ⟨rfl,vf⟩)
      (fun he => ne (Prod.mk.inj (Sum.inl.inj he)).2)
  intro e
  have m : c (.inl (i,e)) ∈ if p ∈ g e then insert x (L e) else L e :=
    mem (.inl (i,e))
  by_cases he : p ∈ g e
  · rw [ite_eq_left he] at m
    exact (mem_insert.mp m).resolve_left (fun bad => safe (i,p) (.inl (i,e)) (.inr i)
      (copyMem.mpr ⟨rfl,he⟩) rfl (by simp) (bad.trans hi.symm))
  rwa [ite_eq_right he] at m

theorem shortOfFull (sm : Smaller k (k * n + 1)) : Shorter k n := by
  intro V E inst less g nl s hr bd p miss L sh lo
  have kp : 0 < k := by obtain ⟨j,hj,_⟩ := miss; omega
  obtain ⟨t,ht,bt⟩ := fanOrdinary hr bd miss
  obtain ⟨F,hF,free⟩ := fillers (fun a : Option E => a.elim (range (k-1)) L) 1
  obtain ⟨x,ex⟩ := card_eq_one.mp hF
  have out : x ∉ range (k-1) := fun h =>
    disjoint_left.mp (free none) h (ex.symm ▸ mem_singleton_self x)
  let P := insert x (range (k-1))
  have cp : P.card = k := by
    dsimp only [P]
    rw [card_insert_of_notMem out,card_range]
    omega
  let T : (Fin k × E) ⊕ Fin k → Finset ℕ := Sum.elim
    (fun a => if p ∈ g a.2 then insert x (L a.2) else L a.2) (fun _ => P)
  have large : ∀ a, k ≤ (T a).card := by
    rintro (⟨i,e⟩|i)
    · change k ≤ (if p ∈ g e then insert x (L e) else L e).card
      by_cases he : p ∈ g e
      · have hx : x ∉ L e := fun h => disjoint_left.mp (free (some e)) h
          (ex.symm ▸ mem_singleton_self x)
        rw [ite_eq_left he,card_insert_of_notMem hx]
        have := sh e he
        omega
      rw [ite_eq_right he]
      exact lo e he
    exact cp.ge
  have fewer : Fintype.card ((Fin k × E) ⊕ Fin k) < k * n + 1 := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,← Nat.mul_succ]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left k less)
  obtain ⟨a,ok,ha⟩ := sm _ _ fewer _ (loopFree _ (copyFree nl)) t ht bt T large
  exact fanRead (L := L) cp (mem_insert_self x _) ok ha

theorem target_iff_short : TargetWithWitness ↔ ∀ k n, Shorter k n := by
  constructor
  · intro h k n
    apply shortOfFull
    exact fun V E _ _ g nl s hr bd L sz => h V E g nl k ⟨s,hr,bd⟩ L sz
  rintro h V E inst g nl k ⟨s,hr,bd⟩ L sz
  exact (h k (Fintype.card E + 1)).full V E (Nat.lt_succ_self _) g nl s hr bd L sz

#print axioms fanRead
#print axioms shortOfFull
#print axioms target_iff_short

end
end LECC.Ports
