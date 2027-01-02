import LECC_HOLE_STRIPCOUNT

/-! # Free one right end while preserving another carrying the same colour -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {B : V → Prop} {D Z : Finset V}

namespace Stripe

variable {P : V → Prop}

def Avoid (g : E → Sym2 V) (T : Finset E) (d : E → ℕ) (t : ℕ) (v : V) : Prop :=
  ∀ i ∈ T, v ∈ g i → d i ≠ t

omit [Fintype E] in
theorem avoidOfSingle (single : (arms g T v).card ≤ 1)
    (hi : i ∈ T) (vi : v ∈ g i) (ne : d i ≠ t) : Avoid g T d t v := by
  intro j hj vj
  rw [thin single hj vj hi vi]
  exact ne

omit [Fintype E] in
theorem Peel.straight (A : Peel g N B T c u v i t)
    (ch : c h = t) (hi : h ≠ i)
    (ht : a ∈ N i) (ne : a ≠ t)
    (safe : ∀ j ∈ T, u ∈ g j → i ≠ j → a ≠ c j) :
    ∃ s, Valid g T N s ∧ s h = t ∧ Avoid g T s t v := by
  refine ⟨Function.update c i a,?_,by rw [Function.update_of_ne hi,ch],
    avoidOfSingle A.single A.here A.atV (by simpa using ne)⟩
  apply (shrink A.data.good (erase_subset i T)).add ht
  intro j hj
  obtain ⟨jt,ij,x,xi,xj⟩ := nbrMem.mp hj
  rw [A.edge,Sym2.mem_iff] at xi
  rcases xi with rfl|rfl
  · exact safe j jt xj ij
  exact (ij (thin A.single A.here A.atV jt xj)).elim

omit [Fintype E] in
theorem Double.straight (A : Double g N B T c u v w i j t)
    (ch : c h = t) (hi : h ≠ i)
    (ht : a ∈ N i) (ne : a ≠ t) (nc : a ≠ c j) :
    ∃ s, Valid g T N s ∧ s h = t ∧ Avoid g T s t v := by
  apply A.toPeel.straight ch hi ht ne
  intro f ft uf fi
  have fj := (armChoice (A.data.two u) A.here A.atU A.nextEdge A.uj A.diff ft uf).resolve_left fi.symm
  exact fj.symm ▸ nc

omit [Fintype E] in
theorem PathData.guard (H : PathData g N B T c) (hh : h ∈ T) (yh : y ∈ g h) (ch : c h = t)
    (byy : ¬ B y) (ys : (arms g T y).card ≤ 1) (bv : ¬ B v)
    (vs : (arms g T v).card ≤ 1) (vy : v ≠ y)
    (ok : Valid g T N d) (free : Avoid g T d t v) :
    ∃ s, Valid g T N s ∧ s h = t ∧ Avoid g T s t v := by
  induction T using Finset.strongInductionOn generalizing v d with
  | _ T ih =>
    by_cases hit : ∃ i ∈ T, v ∈ g i ∧ c i = t
    · obtain ⟨i,hi,vi,ci⟩ := hit
      obtain ⟨u,x,ends,bu,bx⟩ := H.cut hi
      have xv := H.cut.swap.unique hi (by simp [ends]) vi bx bv
      have A : Peel g N B T c u v i t := ⟨H,bv,vs,hi,xv ▸ ends,bu,ci⟩
      have ni : h ≠ i := by
        intro eq
        exact vy (H.cut.swap.unique hi vi (eq ▸ yh) bv byy)
      have nh : u ∉ g h := fun uh =>
        H.good.2 h hh i hi ⟨ni,u,uh,A.atU⟩ (ch.trans ci.symm)
      have hr := restMem.mpr ⟨hh,nh⟩
      have di := free i hi vi
      rcases A.split with one | ⟨w,j,D₀⟩
      · exact A.straight ch ni (ok.1 i hi) di
          (fun _ hj uj ij => (ij (thin one hi A.atU hj uj)).elim)
      by_cases n : d i = c j
      · by_cases dj : d j = t
        · have wy : w ≠ y := by
            intro eq
            have jh := thin ys D₀.nextEdge (eq ▸ D₀.wj) hh yh
            exact D₀.ne (jh.symm ▸ ch)
          have next : Avoid g (rest g T u) d t w := by
            intro z hz wz eq
            have jz : j ≠ z := fun he => (restMem.mp hz).2 (he ▸ D₀.uj)
            exact ok.2 j D₀.nextEdge z (restMem.mp hz).1 ⟨jz,w,D₀.wj,wz⟩ (dj.trans eq.symm)
          have ss : rest g T u ⊂ T := (ssubset_iff_of_subset restSub).mpr
            ⟨i,hi,fun hh => (restMem.mp hh).2 A.atU⟩
          have ws := decArm (k := 1) (H.two w) D₀.nextEdge D₀.wj restSub
            (fun hz => (restMem.mp hz).2 D₀.uj)
          obtain ⟨r,good,rh,avoid⟩ := ih _ ss (H.restrict restSub) hr
            ((card_le_card (armsSub _ restSub)).trans ys) D₀.rightW ws wy
            (shrink ok restSub) next
          obtain ⟨s,gs,si,same⟩ := D₀.put D₀.pair.1 D₀.pair.2.1 D₀.ne good
            (fun z hz wz => (avoid z hz wz).symm)
          exact ⟨s,gs,(same _ hr).trans rh,avoidOfSingle vs hi vi (fun eq => D₀.ne (si.symm.trans eq))⟩
        have djmem : d j ∈ N i := by
          rw [H.same hi D₀.nextEdge bu A.atU D₀.uj]
          exact ok.1 _ D₀.nextEdge
        exact D₀.straight ch ni djmem dj (fun h =>
          ok.2 i hi j D₀.nextEdge ⟨D₀.diff,u,A.atU,D₀.uj⟩ (n.trans h.symm))
      exact D₀.straight ch ni (ok.1 i hi) di n
    exact ⟨c,H.good,ch,fun z hz vz eq => hit ⟨z,hz,vz,eq⟩⟩

#print axioms PathData.guard

end Stripe

end
end LECC.Hole
