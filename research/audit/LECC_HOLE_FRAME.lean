import LECC_HOLE_PROFILE

/-!
# Holding the original neighbours of the outstanding violations fixed

The witnesses after minimizing the defects and the use of the colour
are taken on the same graph and with the same external colour name.
No extremality on alternative lists is needed.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

variable {c d p : E → ℕ} {e f z : E} {X : Finset ℕ} {T A R F : Finset E}
  {r : ℕ}

def faults (L : E → Finset ℕ) (c : E → ℕ) :=
  univ.filter fun i => c i ∉ L i

@[simp] theorem memFaults : i ∈ faults L c ↔ c i ∉ L i := by simp [faults]
@[simp] theorem memActual : i ∈ actual c a ↔ c i = a := by simp [actual]

structure Kept (g : E → Sym2 V) (L : E → Finset ℕ) (a : ℕ)
    (p : E → ℕ) (T : Finset E) (c : E → ℕ) : Prop where
  ok : Proper g c
  sub : T ⊆ faults L p
  mark : ∀ i ∈ T, c i = a
  fit : ∀ i, i ∉ T → c i ∈ L i
  save : ∀ e ∈ T, ∀ i, Adj g e i → c i = p i

structure Best (g : E → Sym2 V) (L : E → Finset ℕ) (a : ℕ)
    (p : E → ℕ) (T : Finset E) (c : E → ℕ) : Prop extends Kept g L a p T c where
  first : ∀ R d, Kept g L a p R d → T.card ≤ R.card
  second : ∀ R d, Kept g L a p R d → R.card ≤ T.card →
    (actual c a).card ≤ (actual d a).card

theorem Kept.best (K : Kept g L a p S d) :
    ∃ T c, Best g L a p T c := by
  have x : ∃ n, ∃ R c, Kept g L a p R c ∧ R.card = n := ⟨_,S,d,K,rfl⟩
  obtain ⟨R,q,hq,rq⟩ := Nat.find_spec x
  have l (U u) (h : Kept g L a p U u) : Nat.find x ≤ U.card :=
    Nat.find_min' x ⟨U,u,h,rfl⟩
  have z : ∃ m, ∃ T c, Kept g L a p T c ∧ T.card = Nat.find x ∧
      (actual c a).card = m := ⟨_,R,q,hq,rq,rfl⟩
  obtain ⟨T,c,h,t,sz⟩ := Nat.find_spec z
  refine ⟨T,c,h,?_,?_⟩
  · intro U u s
    rw [t]
    exact l U u s
  intro U u s le
  rw [sz]
  exact Nat.find_min' z ⟨U,u,s,le_antisymm (le.trans_eq t) (l U u s),rfl⟩

theorem chooseBest (ok : Proper g p) (marked : ∀ i ∈ faults L p, p i = a) :
    ∃ T c, Best g L a p T c := by
  have h : Kept g L a p (faults L p) p :=
    ⟨ok,Subset.rfl,marked,fun i hi => by simpa using hi,fun _ _ _ _ => rfl⟩
  exact h.best

theorem Kept.nonempty (K : Kept g L a p T c) (bad : ¬Sol g L) : T.Nonempty := by
  by_contra h
  exact bad ⟨c,K.ok,fun i => K.fit i (fun t => h ⟨i,t⟩)⟩

theorem Shifted.root (H : Shifted g L a b S p) (t : i ∈ faults L p) :
    i ∈ S ∧ p i = a := by
  have h := H.fit i
  have m := memFaults.mp t
  by_cases hi : i ∈ S
  · rw [shiftIn hi] at h
    exact ⟨hi,(mem_insert.mp h).resolve_right fun z => m (mem_erase.mp z).2⟩
  rw [shiftOut hi] at h
  exact False.elim (m h)

theorem Shifted.eligible (H : Shifted g L a b S p) (K : Kept g L a p T c)
    (he : e ∈ T) : Eligible g L c e a b := by
  intro i ei ci
  have pi : p i = b := (K.save e he i ei).symm.trans ci
  exact (H.double (H.root (K.sub he)) ei pi).2.1

theorem Shifted.best (H : Shifted g L a b S p) :
    ∃ T c, Best g L a p T c :=
  chooseBest H.ok (fun _ h => (H.root h).2)

theorem fromRow (low : AtDegree (k-1)) (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < k) (sz : ∀ i, (L i).card = k)
    (hr : r < k) (a : ℕ) :
    ∃ p T c, Proper g p ∧ (∀ i ∈ faults L p, s i = r ∧ p i = a) ∧ Best g L a p T c := by
  obtain ⟨p,hp,h⟩ := rowExtra low nl ok bd sz hr a
  have init (i) (t : i ∈ faults L p) : s i = r ∧ p i = a := by
    obtain ⟨hi,ha⟩ := (extraMem.mp (h i)).resolve_right (memFaults.mp t)
    exact ⟨(mem_filter.mp hi).2,ha⟩
  obtain ⟨T,c,H⟩ := chooseBest hp (fun i t => (init i t).2)
  exact ⟨p,T,c,hp,init,H⟩

#print axioms chooseBest
#print axioms Shifted.eligible
#print axioms fromRow

end
end LECC.Hole.Junction
