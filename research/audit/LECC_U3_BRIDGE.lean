import LECC_U3_REFUSAL
import LECC_U3_PATH

/-!
# A split at a bridge after removing the root and its degree-two neighbour

The presentation is a pair of bijections preserving endpoints. The input
uses only the two actual pieces, their connectedness, the original bad
rooted instance and the bound for connected instances with fewer edges.
-/
open LECC.General LECC.Twin Finset
namespace LECC.Series

variable {V W E D U F : Type} {g : E → Sym2 V} {h : D → Sym2 W}
  {G : F → Sym2 U} {N : F → Finset ℕ}
  {a b : V} {u v : W} {n : ℕ}
  [Fintype V] [Fintype W] [Fintype E] [Fintype D] [Fintype F]

theorem bridge (d : Twin.Path.Presentation g a b h u v G)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (sm : Small 3 n) (bad : Centers.BadAt 3 n G (d.vert (.inl false)) N) :
    d.first N = d.second N ∧ d.first N ⊆ d.last N ∧
    (∀ i j, Rows g a b 3 i j → i = j) ∧ (∀ i j, Rows h u v 3 i j → i = j) ∧
    ∃ T, Centers.BadAt 3 n (Centers.net g a b h u v) (.inl false) T ∧
      Centers.FullNeighbors (Centers.net g a b h u v) (.inl false) := by
  obtain ⟨ng,nh⟩ := Twin.Path.splitLoopFree (d.loopFree bad.loopless)
  obtain ⟨s,ok,bd,_⟩ := bad.rows
  obtain ⟨i,j,w,rg,rh⟩ := d.rows ok bd
  obtain ⟨lg,lh,sa,sb,sq,sp⟩ := d.sizes bad.sizes
  have budget : Fintype.card E + Fintype.card D + 4 ≤ n :=
    (d.count.symm.trans bad.count).le
  have fail : Refuses (Realizes g a b (d.left N)) (Realizes h u v (d.right N))
      (d.first N) (d.second N) (d.bridge N) (d.last N) := by
    intro x hx y hy m hm z hz diff ne X Y
    exact bad.fail (d.solution.mpr ⟨x,hx,y,hy,m,hm,z,hz,diff,ne,X,Y⟩)
  have p := fromRefusal sm budget ng nh cg ch rg rh lg lh sa sb sq sp fail
  refine ⟨p.1,p.2.1,?_,?_,p.2.2.2.2.2⟩
  · intro r t rr
    exact (fromRefusal sm budget ng nh cg ch rr rh lg lh sa sb sq sp fail).2.2.1
  · intro r t rr
    exact (fromRefusal sm budget ng nh cg ch rg rr lg lh sa sb sq sp fail).2.2.2.1

#print axioms bridge
end LECC.Series