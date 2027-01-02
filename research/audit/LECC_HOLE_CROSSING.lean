import LECC_HOLE_RETURN

/-! # One of the two ends of a through path must have a two-element residual list -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

def Narrow (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ) (i : E) : Prop :=
  (room g L e c i).card = 2

theorem Span.wideMove (A : Span g L k e c) (tr : Travel g L e c i d)
    (port : Port g e u i) (wide : ¬ Narrow g L e c i)
    (hj : j ∈ region g L e c) (adj : Adj g i j) : d j ∈ moves g L i d := by
  obtain ⟨x,ox,eq⟩ := port.far
  by_contra no
  have hi := mem_erase.mpr ⟨port.adj.1.symm,tr.here⟩
  have two := A.nonmove tr hi hj adj no
  rw [A.roomEq tr (show x ∈ g i by simp [eq]) ox] at two
  exact wide (le_antisymm two (A.ins.roomSize A.base tr.here))

theorem Span.lone (A : Span g L k e c) (tr : Travel g L e c i d)
    (thin : Narrow g L e c i) (ij : i ≠ j) (ui : u ∈ g i) (uj : u ∈ g j)
    (mv : d j ∈ moves g L i d) (ip : i ≠ p) (up : u ∈ g p) (jp : j ≠ p) :
    d p ∉ room g L e c i := by
  obtain ⟨v,eq,_⟩ := A.ends ui
  obtain ⟨t,_,ti,vt,nt,tm,_⟩ := A.direct tr (eq.trans Sym2.eq_swap)
  have diff : d j ≠ d p := tr.ne A.base ij.symm ip.symm ⟨jp,u,uj,up⟩
  have jn : d j ≠ d t := by
    intro he
    have hit : t ∈ blockers g i d (d j) :=
      blockerMem.mpr ⟨⟨ti,v,by simp [eq],vt⟩,he.symm⟩
    rw [oneBlock mv (blockerMem.mpr ⟨⟨ij,u,ui,uj⟩,rfl⟩),mem_singleton] at hit
    exact nt (hit.symm ▸ uj)
  intro pin
  have ph := (A.tight tr thin).symm ▸ pin
  have pt : d p ≠ d t := by
    intro he
    have hit : t ∈ blockers g i d (d p) :=
      blockerMem.mpr ⟨⟨ti,v,by simp [eq],vt⟩,he.symm⟩
    rw [oneBlock ph (blockerMem.mpr ⟨⟨ip,u,ui,up⟩,rfl⟩),mem_singleton] at hit
    exact nt (hit.symm ▸ up)
  have sub : ({d j,d p,d t} : Finset ℕ) ⊆ room g L e c i :=
    insert_subset (tr.stays mv) (insert_subset pin (singleton_subset_iff.mpr (tr.stays tm)))
  have le := card_le_card sub
  change (room g L e c i).card = 2 at thin
  rw [card_insert_of_notMem (by simp [diff,jn]),card_pair pt,thin] at le
  omega

theorem Span.excludeAt (A : Span g L k e c) (tr : Travel g L e c e d)
    (port : Port g e u f) (mv : d f ∈ moves g L e d) (wide : ¬ Narrow g L e c f)
    (hp : p ∈ lanes g L e c) (up : u ∈ g p) (thin : Narrow g L e c p) :
    d f ∉ room g L e c p := by
  have fp : f ≠ p := fun he => wide (he.symm ▸ thin)
  have go := tr.step port.adj mv
  have adj : Adj g f p := ⟨fp,u,port.atF,up⟩
  have mp := A.wideMove go port wide (laneIn hp) adj
  have stop := go.step adj mp
  have back := slideBack (go.near A.base) adj
  let b := Function.update d e (d f)
  have rev : Function.update b f (b p) f ∈ moves g L p (Function.update b f (b p)) := by
    rw [Function.update_self]
    exact back
  have ht := A.lone stop thin fp.symm up port.atF rev (laneNe hp) port.atE port.adj.1.symm
  rw [Function.update_of_ne port.adj.1,Function.update_self] at ht
  exact ht

theorem Return.crossNarrow (R : Return g L e c d u f v h X b)
    (A : Span g L k e c) (ends : g e = s(u,v)) :
    Narrow g L e c f ∨ Narrow g L e c h := by
  by_contra! no
  obtain ⟨p,hp,adj,thin,has⟩ := A.ins.thinAt A.base A.rows (R.start.stays R.openAt)
  have lp : p ∈ lanes g L e c := mem_erase.mpr ⟨adj.1.symm,hp⟩
  obtain ⟨_,x,xe,xp⟩ := adj
  rw [ends,Sym2.mem_iff] at xe
  rcases xe with rfl|rfl
  · exact A.excludeAt R.start R.source R.openAt no.1 lp xp thin has
  exact A.excludeAt R.done R.target R.reverseAt no.2 lp xp thin (R.took.symm ▸ has)

#print axioms Span.lone
#print axioms Span.excludeAt
#print axioms Return.crossNarrow

end
end LECC.Hole
