import LECC_HOLE_SHOREREAD
import LECC_HOLE_SHOREINSTALL

/-! # No bipartite orbit with an unserved colour and saturated smaller shore in a least counterexample -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {l r : E → V} {Z : Finset V}
namespace Stripe

open Splice.Tree (Edge net spoke)

theorem Shore.excluded (A : Shore g L e c a P B)
    (nl : ∀ i, ¬ (g i).IsDiag)
    (small : LECC.Ports.Smaller 3 (Fintype.card E)) : False := by
  obtain ⟨l,r,D⟩ := getEnds A.cut ⟨e,startMem⟩
  obtain ⟨s,pr,bd⟩ := A.loses.ins.rows
  obtain ⟨J,M,diff⟩ := D.ports A pr bd
  obtain ⟨F,same,three⟩ := D.list A
  have shape := D.shape A
  obtain ⟨u,hu,paint⟩ := shape.boundary
  obtain ⟨z,out,allowed,y,sig⟩ := M.solve nl shape.three A.many small A.loses.ins
    pr bd diff F (F u) (fun i => (three i.val (Splice.tipMem.mp i.property).1).2)
    (three u hu).2
  obtain ⟨d,inside⟩ := paint F a three (fun i => z (M.edge i)) y sig
  exact A.loses.ins.bad (D.install A M same out allowed inside)

theorem servedIfFull (H : Instance g L 3)
    (nl : ∀ i, ¬ (g i).IsDiag)
    (small : LECC.Ports.Smaller 3 (Fintype.card E))
    (base : Near g L e c)
    (cut : Bipartition g (region g L e c) B)
    (big : Larger g (region g L e c) B)
    (full : ∀ v ∈ bank g (region g L e c) (fun x => ¬ B x),
      (arms g (region g L e c) v).card = 3)
    (req : Request g L e c a P) : Served g L e c a P := by
  by_contra no
  exact Shore.excluded ⟨⟨H,base,req,no⟩,cut,big,full⟩ nl small

#print axioms Shore.excluded
#print axioms servedIfFull

end Stripe

end
end LECC.Hole
