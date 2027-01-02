import LECC_HOLE_SHORENET
import LECC_HOLE_SHOREPORTS

/-! # All incidences between the tree and the unchanged exterior -/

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

def outside (g : E → Sym2 V) (T : Finset E) (h : Ex T) := g h.val

variable {J : Z → E}

def PortsAt.edge (M : PortsAt g T Z J) (x : Z) : Ex T := ⟨J x,M.ext x⟩

omit [Fintype E] in
theorem PortsAt.cross (M : PortsAt g T Z J) (h : Ex T) (p : Edge (↥Z)) :
    Adj (replace g T Z) (.inl h) (.inr p) ↔
    ∃ x : Z, h = M.edge x ∧ spoke (↥Z) x ∈ net (↥Z) p := by
  constructor
  · rintro ⟨_,v,hv,pv⟩
    obtain ⟨w,hw,rfl⟩ := Sym2.mem_map.mp hv
    obtain ⟨x,eq,hx⟩ := (liftOld Z w p).mp pv
    exact ⟨x,Subtype.ext (M.only x h.val h.property (eq.symm ▸ hw)),hx⟩
  rintro ⟨x,rfl,hx⟩
  exact ⟨by simp,Sum.inl x.val,Sym2.mem_map.mpr ⟨x.val,M.atTip x,rfl⟩,
    (liftOld Z x.val p).mpr ⟨x,rfl,hx⟩⟩

omit [Fintype E] in
theorem PortsAt.merge (M : PortsAt g T Z J) {d : Ex T → ℕ} {b : Edge (↥Z) → ℕ}
    (ok : Proper (outside g T) d)
    (fit : LECC.Ports.Fits (net (↥Z)) (spoke (↥Z)) (fun i => d (M.edge i)) b) :
    Proper (replace g T Z) (Sum.elim d b) := by
  have mix ⦃h p⦄ (adj : Adj (replace g T Z) (.inl h) (.inr p)) : d h ≠ b p := by
    obtain ⟨x,rfl,hx⟩ := (M.cross h p).mp adj
    exact fit.2.2 x p hx
  rintro (h|p) (j|q) adj
  · obtain ⟨ne,v,vh,vj⟩ := adj
    obtain ⟨x,xh,rfl⟩ := Sym2.mem_map.mp vh
    obtain ⟨y,yj,eq⟩ := Sym2.mem_map.mp vj
    exact ok h j ⟨fun e => ne (congrArg Sum.inl e),x,xh,Sum.inl.inj eq ▸ yj⟩
  · exact mix adj
  · exact (mix (flip adj)).symm
  obtain ⟨ne,v,vp,vq⟩ := adj
  obtain ⟨x,xp,rfl⟩ := Sym2.mem_map.mp vp
  obtain ⟨y,yq,eq⟩ := Sym2.mem_map.mp vq
  exact fit.1 p q ⟨fun e => ne (congrArg Sum.inr e),x,xp,liftInject Z eq ▸ yq⟩

omit [Fintype E] in
theorem PortsAt.split (M : PortsAt g T Z J) {d : Ex T ⊕ Edge (↥Z) → ℕ}
    (ok : Proper (replace g T Z) d) :
    Proper (outside g T) (fun h => d (.inl h)) ∧
    LECC.Ports.Fits (net (↥Z)) (spoke (↥Z)) (fun i => d (.inl (M.edge i)))
      (fun p => d (.inr p)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro i j ⟨ne,v,vi,vj⟩
    exact ok _ _ ⟨fun h => ne (Sum.inl.inj h),.inl v,Sym2.mem_map.mpr ⟨v,vi,rfl⟩,
      Sym2.mem_map.mpr ⟨v,vj,rfl⟩⟩
  · rintro p q ⟨ne,x,xp,xq⟩
    exact ok _ _ ⟨fun h => ne (Sum.inr.inj h),liftTip Z x,Sym2.mem_map.mpr ⟨x,xp,rfl⟩,
      Sym2.mem_map.mpr ⟨x,xq,rfl⟩⟩
  · intro i j ne eq
    exact (ne (Option.some.inj (Sum.inl.inj eq))).elim
  exact fun i p ip => ok _ _ ((M.cross _ _).mpr ⟨i,rfl,ip⟩)

#print axioms PortsAt.merge
#print axioms PortsAt.split

end Stripe

end
end LECC.Hole
