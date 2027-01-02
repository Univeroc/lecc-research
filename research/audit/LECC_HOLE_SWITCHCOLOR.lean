import LECC_HOLE_REQUEST

/-! # All changes of list on an orbit must carry the same unserved colour -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {P Q : V → Prop}

theorem Request.fullRim (R : Request g L e c a P) (H : Instance g L k)
    (base : Near g L e c) (tr : Travel g L e c i d)
    (ui : u ∈ g i) (pu : P u) (miss : ¬ Hit g (region g L e c) i d a u) :
    L i = insert a (rim g i d u) := by
  apply eq_of_subset_of_card_le
  · intro t ht
    by_cases hr : t ∈ rim g i d u
    · exact mem_insert_of_mem hr
    exact mem_insert.mpr (.inl (R.onlyGap H base tr ui pu miss ht hr))
  obtain ⟨z,pr,bd⟩ := H.rows
  rw [H.size]
  exact (card_insert_le ..).trans (rimLt pr bd ui d)

omit [Fintype E] in
theorem noHitSlide (miss : ¬ Hit g T i d a u) (ne : d j ≠ a) :
    ¬ Hit g T j (Function.update d i (d j)) a u := by
  rintro ⟨f,hf,_,uf,eq⟩
  by_cases fi : f = i
  · exact ne (by simpa [fi] using eq)
  rw [Function.update_of_ne fi] at eq
  exact miss ⟨f,hf,fi,uf,eq⟩

theorem Request.crossHit (R : Request g L e c a P) (H : Instance g L k)
    (base : Near g L e c) (tr : Travel g L e c i d)
    (adj : Adj g i j) (mv : d j ∈ moves g L i d) (diff : L i ≠ L j)
    (ne : a ≠ d j) (pu : P u) :
    Hit g (region g L e c) i d a u := by
  by_contra miss
  have ui : u ∈ g i := not_not.mp fun n => miss (R tr pu n)
  have uj : u ∈ g j := not_not.mp fun n => ne (R.force tr pu miss adj mv n).symm
  apply diff
  rw [R.fullRim H base tr ui pu miss,R.fullRim H base (tr.step adj mv) uj pu
    (noHitSlide miss ne.symm),rimSlide ui uj adj.1]

theorem Shortage.keep (A : Shortage g L k e c a P) (tr : Travel g L e c i d)
    (adj : Adj g i j) (mv : d j ∈ moves g L i d) (ne : d j ≠ a) :
    L i = L j := by
  by_contra diff
  exact A.fails ⟨i,d,tr,fun _ => A.req.crossHit A.ins A.base tr adj mv diff ne.symm⟩

theorem Shortage.cross (A : Shortage g L k e c a P) (tr : Travel g L e c i d)
    (adj : Adj g i j) (mv : d j ∈ moves g L i d) (diff : L i ≠ L j) : d j = a :=
  Classical.byContradiction fun n => diff (A.keep tr adj mv n)

theorem Shortage.unique (A : Shortage g L k e c a P) (B : Shortage g L k e c t Q)
    (mix : MixedZone g L e c) : a = t := by
  by_contra ne
  have const (f) (hf : f ∈ region g L e c) : L e = L f := by
    obtain ⟨d,tr⟩ := regionMem.mp hf
    clear hf
    induction tr with
    | start => rfl
    | step prev adj mv ih =>
      apply ih.trans
      by_contra diff
      exact ne ((A.cross prev adj mv diff).symm.trans (B.cross prev adj mv diff))
  obtain ⟨i,hi,j,hj,diff⟩ := mix
  exact diff ((const i hi).symm.trans (const j hj))

theorem Instance.serveExcept (H : Instance g L k) (base : Near g L e c)
    (tr : Travel g L e c i d) (adj : Adj g i j) (mv : d j ∈ moves g L i d)
    (diff : L i ≠ L j) (ne : a ≠ d j) (req : Request g L e c a P) :
    Served g L e c a P :=
  ⟨i,d,tr,fun _ => req.crossHit H base tr adj mv diff ne⟩

theorem Junction.Transfer.serveExcept {B : Finset ℕ} (T : Junction.Transfer g L u B c i j)
    (H : Instance g L k) (ne : a ≠ c j) (req : Request g L i c a P) :
    Served g L i c a P :=
  H.serveExcept T.near .start T.adj T.direct T.different ne req

#print axioms Request.crossHit
#print axioms Shortage.keep
#print axioms Shortage.unique
#print axioms Instance.serveExcept
#print axioms Junction.Transfer.serveExcept

end
end LECC.Hole
