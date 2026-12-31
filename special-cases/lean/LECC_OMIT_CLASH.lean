import LECC_OMIT_FLEX

/-! # Obstructions with two specified incoming terminals form a matching -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

variable {R₁ R₂ M₁ N₁ M₂ N₂ : Finset V} {P₁ P₂ : Finset E} {v₁ v₂ v₃ v₄ : V}

variable [Fintype V]

structure Clash (g : E → Sym2 V) (D : Finset E) (J O : Finset V) (v u : V) : Prop where
  left : v ∈ O
  right : u ∈ O
  ne : v ≠ u
  bad : ¬Answer g D J O {v,u}

theorem Clash.rev (c : Clash g D J O v u) : Clash g D J O u v :=
  ⟨c.right,c.left,c.ne.symm,by rw [pair_comm]; exact c.bad⟩

theorem Clash.joined (c : Clash g D J O v u) (z : Pack g D A B C)
    (one : lack g A J = {w}) (wo : w ∈ O) (n : w ≠ v) (m : w ≠ u) :
    area g (B ∪ C) v = area g (B ∪ C) u := by
  by_contra ne
  apply c.bad
  refine ⟨_,_,_,z,?_,?_⟩
  · rw [one]
    exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨wo,by simp [n,m]⟩)
  intro x hx y hy eq
  rw [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rfl
  · exact False.elim (ne eq)
  · exact False.elim (ne eq.symm)
  rfl

theorem Anchor.rest (a : Anchor g D J O w) (b : Board g D)
    (h : Clash g D J O v u) (nv : w ≠ v) (nu : w ≠ u)
    (wx : v₁ ∈ O) (xv : v₁ ≠ v) (xu : v₁ ≠ u) (xw : v₁ ≠ w)
    (small : O.card ≤ 4) : Alone g D J v₁ := by
  obtain ⟨A,B,C,z,one,eq⟩ := a
  have wo : w ∈ O := eq ▸ (show w ∈ duo g A B J from mem_union_left _
    (by rw [one]; exact mem_singleton_self _))
  have vs (t) (to' : t ∈ O) (nw : t ≠ w) : t ∈ lack g B J := by
    have q : t ∈ duo g A B J := eq.symm ▸ to'
    exact (mem_union.mp q).resolve_left (by rw [one,mem_singleton]; exact nw)
  have join := h.joined z one wo nv nu
  obtain ⟨X,Y,zz,out⟩ := b.cutPair z.rot (vs v h.left nv.symm)
    (vs u h.right nu.symm) h.ne join
  refine ⟨_,_,_,zz,?_⟩
  rw [out]
  have fin : ({v₁,v,u} : Finset V) = lack g B J := by
    have cnt := b.duoSum z J
    rw [eq,one,card_singleton] at cnt
    apply eq_of_subset_of_card_le
    · exact insert_subset (vs v₁ wx xw) (insert_subset (vs v h.left nv.symm)
        (singleton_subset_iff.mpr (vs u h.right nu.symm)))
    rw [card_insert_of_notMem (by simp [xv,xu]),card_pair h.ne]
    omega
  rw [← fin]
  ext t
  simp only [mem_insert,mem_singleton,mem_sdiff]
  by_cases e : t = v₁
  · subst t; simp [xv,xu]
  tauto

theorem Board.noTwo (b : Board g D) (sub : O ⊆ J ∩ tips g D)
    (h : Clash g D J O v u) (k : Clash g D J O v w)
    (ax : Alone g D J v₁) (xo : v₁ ∈ O) (xv : v₁ ≠ v) (xu : v₁ ≠ u) (xw : v₁ ≠ w) :
    u = w := by
  obtain ⟨A,B,C,z,one⟩ := ax
  have lo (t) (to' : t ∈ O) (nx : v₁ ≠ t) : t ∈ duo g B C J := by
    obtain ⟨tj,td⟩ := mem_inter.mp (sub to')
    apply b.someGap z tj td
    by_contra no
    have q : t ∈ lack g A J := mem_sdiff.mpr ⟨tj,no⟩
    rw [one,mem_singleton] at q
    exact nx q.symm
  have p := b.lockPair z.rot (lo v h.left xv) (lo u h.right xu) h.ne
    (h.joined z one xo xv xu)
  have q := b.lockPair z.rot (lo v k.left xv) (lo w k.right xw) k.ne
    (k.joined z one xo xv xw)
  have mem : u ∈ ({v,w} : Finset V) := (p.symm.trans q) ▸
    (show u ∈ ({v,u} : Finset V) from by simp)
  exact mem_singleton.mp ((mem_insert.mp mem).resolve_left h.ne.symm)

#print axioms Anchor.rest
#print axioms Board.noTwo

end
end LECC.OmitRows
