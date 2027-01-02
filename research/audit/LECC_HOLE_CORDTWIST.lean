import LECC_HOLE_CORDTHREE

/-! # Actual paths carrying the exceptional triangle -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c d : E → ℕ} {x y a b t : ℕ}
variable {A B : Finset E} {u v w s z : ℕ}
variable {p q : ℕ}


/-- The left-left and right-right incidences are numbered by the individual
edges. No statement here identifies parallel edges. -/
structure Diagram (l : E → U) (r : E → V) (T : Finset E) (P : E → Finset ℕ)
    (A B : Finset E) (p q s : ℕ) where
  i : E
  j : E
  k : E
  m : E
  n : E
  e : E
  S : Finset E
  D : Finset E
  H : Finset E
  abc : Trio A i k n
  def' : Trio B j m e
  line : Part l r T (A ∪ B) S i j
  arm : Part l r T (A ∪ B) D k m
  leg : Part l r T (A ∪ B) H n e
  sep : Sep p q s
  main : ∀ f ∈ S, P f = {p,q}
  aux : ∀ f ∈ D, s ∈ P f
  aux' : ∀ f ∈ H, s ∈ P f
  first : P k = {p,s}
  last : P m = {q,s}
  first' : P n = {q,s}
  last' : P e = {p,s}

theorem Diagram.ofTwist (t : Trio A i k n) (u : Trio B j m e)
    (a : Part l r T (A ∪ B) S i j) (b : Part l r T (A ∪ B) D k m)
    (c : Part l r T (A ∪ B) H n e) (w : Labels l T P)
    (bad : Twist (a.link w) (b.link w) (c.link w)) :
    ∃ p q s, Nonempty (Diagram l r T P A B p q s) := by
  obtain ⟨p,q,s,hh⟩ := bad
  have all (f) (hf : f ∈ S) : P f = {p,q} := by
    have m : ({p,q} : Finset ℕ) ⊆ P f := by
      rw [← hh.mx]
      exact fun _ ht => (passes.mp ht).2 _ hf
    exact (eq_of_subset_of_card_le m (by rw [w.two (a.sub hf),card_pair hh.sep.1])).symm
  exact ⟨p,q,s,⟨i,j,k,m,n,e,S,D,H,t,u,a,b,c,hh.sep,all,(passes.mp hh.my).2,
    (passes.mp hh.mz).2,hh.ay,hh.by',hh.az,hh.bz⟩⟩

theorem Stuck.pattern (bad : Stuck l r T P A B) :
    ∃ p q s, Nonempty (Diagram l r T P A B p q s) := by
  obtain ⟨i,j,k,m,n,e,S,D,H,t,u,a,b,c,h⟩ := bad.three
  rcases h.triangle with tw|tw|tw
  · exact Diagram.ofTwist t u a b c bad.lab tw
  · exact Diagram.ofTwist t.rot u.rot b c a bad.lab tw
  exact Diagram.ofTwist t.rot.rot u.rot.rot c a b bad.lab tw

namespace Diagram

variable (z : Diagram l r T P A B p q s)

def swap : Diagram l r T P A B q p s :=
  ⟨z.i,z.j,z.n,z.e,z.k,z.m,z.S,z.H,z.D,z.abc.rev,z.def'.rev,z.line,z.leg,z.arm,
    ⟨z.sep.1.symm,z.sep.2.2,z.sep.2.1⟩,fun f hf => (z.main f hf).trans (pair_comm ..),
    z.aux',z.aux,z.first',z.last',z.first,z.last⟩

theorem left : P z.i = {p,q} := z.main z.i z.line.line.ends.1

theorem right : P z.j = {p,q} := z.main z.j z.line.line.ends.2.1

end Diagram

#print axioms Stuck.pattern

end
end LECC.Splice

