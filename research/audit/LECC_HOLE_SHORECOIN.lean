import LECC_HOLE_SHORE

/-! # A fixed non-special colour at each degree-two tip -/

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

def Coin (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ)
    (a : ℕ) (u : V) (t : ℕ) : Prop :=
  t ≠ a ∧ ∃ i d, Travel g L e c i d ∧ Hit g (region g L e c) i d t u

theorem Coin.other (h : Coin g L e c a u t) (base : Near g L e c)
    (ext : j ∉ region g L e c) (uj : u ∈ g j) : t ≠ c j := by
  obtain ⟨_,i,d,tr,hf⟩ := h
  obtain ⟨f,ft,fi,uf,eq⟩ := hf
  have ji : j ≠ i := fun hj => ext (hj.symm ▸ tr.here)
  have fj : f ≠ j := fun hj => ext (hj ▸ ft)
  exact fun same => tr.ne base fi ji ⟨fj,u,uf,uj⟩ ((eq.trans same).trans (tr.away ext).symm)

theorem Shore.coinHere (A : Shore g L e c a P B) (bu : B u)
    (coin : Coin g L e c a u t) (tr : Travel g L e c i d) :
    Hit g (region g L e c) i d t u := by
  have mem : t ∈ rim g i d u := by
    obtain ⟨ta,f,b,r,j,_,jf,uj,eq⟩ := coin
    have got : t ∈ insert a (rim g f b u) :=
      mem_insert_of_mem (rimMem.mpr ⟨j,jf,uj,eq⟩)
    rw [A.loses.preserved A.cut A.big bu r,← A.loses.preserved A.cut A.big bu tr] at got
    exact (mem_insert.mp got).resolve_left ta
  obtain ⟨j,ji,uj,eq⟩ := rimMem.mp mem
  have hj : j ∈ region g L e c := by
    by_contra no
    exact coin.other A.loses.base no uj (eq.symm.trans (tr.away no))
  exact ⟨j,hj,ji,uj,eq⟩

theorem Shore.coinUnique (A : Shore g L e c a P B) {t' : ℕ}
    (hu : u ∈ tips g (region g L e c) B) (h₁ : Coin g L e c a u t)
    (h₂ : Coin g L e c a u t') : t = t' := by
  obtain ⟨ub,sz⟩ := tipMem.mp hu
  obtain ⟨⟨i,hi,ui⟩,bu⟩ := bankMem.mp ub
  obtain ⟨d,tr⟩ := regionMem.mp hi
  obtain ⟨j,hj,ji,uj,jt⟩ := A.coinHere bu h₁ tr
  obtain ⟨f,hf,fi,uf,ft⟩ := A.coinHere bu h₂ tr
  have fj := (armChoice sz.le tr.here ui hj uj ji.symm hf uf).resolve_left fi
  exact jt.symm.trans ((congrArg d fj).symm.trans ft)

structure Start (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ)
    (a : ℕ) (P B : V → Prop) (u v w : V) (i f j : E) (d : E → ℕ) : Prop where
  shore : Shore g L e c a P B
  tip : u ∈ tips g (region g L e c) B
  ext : j ∉ region g L e c
  uj : u ∈ g j
  tr : Travel g L e c i d
  ei : g i = s(u,v)
  ef : g f = s(u,w)
  other : i ≠ f
  nf : v ∉ g f
  bv : ¬ B v
  bw : ¬ B w
  mv : d f ∈ moves g L i d

theorem Shore.start (A : Shore g L e c a P B) (hu : u ∈ tips g (region g L e c) B)
    (out : j ∉ region g L e c) (uj : u ∈ g j) :
    ∃ v w i f d, Start g L e c a P B u v w i f j d := by
  obtain ⟨⟨h,hh,uh⟩,bu⟩ := bankMem.mp (tipMem.mp hu).1
  obtain ⟨d,tr⟩ := regionMem.mp hh
  obtain ⟨x,v,ends,bx,bv⟩ := A.cut tr.here
  have xu := A.cut.unique tr.here (by simp [ends]) uh bx bu
  have ei : g h = s(u,v) := xu ▸ ends
  obtain ⟨t,ht,nt⟩ := A.loses.ins.gap (e := h) (u := v) (by simp [ei]) d
  obtain ⟨mv,rim⟩ := missing A.loses.ins.bad (tr.near A.loses.base)
    (ei.trans Sym2.eq_swap) ht nt
  obtain ⟨f,fi,uf,rfl⟩ := rimMem.mp rim
  have nf : v ∉ g f := fun vf => nt (rimMem.mpr ⟨f,fi,vf,rfl⟩)
  have hf := tr.there ⟨fi.symm,u,uh,uf⟩ mv
  obtain ⟨y,w,ef,byy,bw⟩ := A.cut hf
  have yu := A.cut.unique hf (by simp [ef]) uf byy bu
  exact ⟨v,w,h,f,d,A,hu,out,uj,tr,ei,yu ▸ ef,fi.symm,nf,bv,bw,mv⟩

#print axioms Shore.coinUnique
#print axioms Shore.start

end Stripe

end
end LECC.Hole
