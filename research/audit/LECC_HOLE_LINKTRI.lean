import LECC_HOLE_LINKREQUEST

/-! # The three-path obstruction without finite search -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {A B C D : Finset ℕ} {p q s t u v x y z a b c d e f : ℕ}
variable {X Y Z : Link}

def Jam (X Y Z : Link) (a d : ℕ) :=
  ∃ t ∈ Y.M, t ∉ X.M ∧ Z.A = {a,t} ∧ Z.B = {d,t}

theorem unavailable (ht : t ∈ Y.M) (ha : a ∈ X.A) (hy : Y.thin)
    (l : ¬Offers X Y Z a) (at' : a ≠ t) : Z.A = {a,t} := by
  by_contra neq
  obtain ⟨c,hc,ac,tc⟩ := escape Z.ca neq
  exact l ⟨t,c,⟨ha,Y.ma ht,hc,at',ac,tc⟩,fun _ _ hm => .inl (card_le_one.mp hy _ hm _ ht)⟩

theorem Block.jam (h : Block X Y Z) (hx : ¬X.thin)
    (ex : X.M = {a,d}) (ad : a ≠ d)
    (l : ¬Offers X Y Z a) (r : ¬Offers X.flip Y.flip Z.flip d) : Jam X Y Z a d := by
  obtain ⟨ha,hd,_⟩ := X.force a d ex
  have someY : Y.M.Nonempty := by
    by_contra no
    obtain ⟨b,c,lc⟩ := h.clear.pick Y.ca Z.ca ha
    exact l ⟨b,c,lc,fun _ t ht => (no ⟨t,ht⟩).elim⟩
  obtain ⟨t,ht⟩ := someY
  have ua := unavailable ht ha (h.restThin hx) l
  have ud : d ≠ t → Z.B = {d,t} :=
    unavailable (X := X.flip) (Y := Y.flip) (Z := Z.flip) ht hd (h.restThin hx) r
  have nt : t ∉ X.M := by
    intro xt
    by_cases at' : a = t
    · have eq := ud (fun dt => ad (at'.trans dt.symm))
      exact h.flip.clear (X.mb xt) (Y.mb ht) (by change t ∈ Z.B; simp [eq])
    exact h.clear (X.ma xt) (Y.ma ht) (by simp [ua at'])
  exact ⟨t,ht,nt,ua (fun eq => nt (by simp [ex,eq])),ud (fun eq => nt (by simp [ex,eq]))⟩

theorem Block.oneSide (h : Block X Y Z) (hx : ¬X.thin)
    (ex : X.M = {a,d}) (ad : a ≠ d) : Jam X Y Z a d ∨ Jam X Z Y a d := by
  obtain ⟨ha,hd,sa⟩ := X.force a d ex
  rcases h.lost ha hd sa with ⟨l,r⟩|⟨l,r⟩
  · exact .inl (h.jam hx ex ad l r)
  exact .inr (h.rev.jam hx ex ad l r)

/-- Route X has the constant pair. Y and Z exchange the other two pairs. -/
structure Triangle (X Y Z : Link) (p q s : ℕ) : Prop where
  sep : Sep p q s
  ax : X.A = {p,q}
  bx : X.B = {p,q}
  mx : X.M = {p,q}
  ay : Y.A = {p,s}
  by' : Y.B = {q,s}
  az : Z.A = {q,s}
  bz : Z.B = {p,s}
  my : s ∈ Y.M
  mz : s ∈ Z.M

def Twist (X Y Z : Link) := ∃ p q s, Triangle X Y Z p q s

theorem Block.tri (h : Block X Y Z) (hx : ¬X.thin) (ex : X.M = {a,d})
    (ad : a ≠ d) (st : Jam X Z Y a d) : Twist X Y Z := by
  obtain ⟨s,hs,ns,ya,yb⟩ := st
  have as' : a ≠ s := fun eq => ns (by simp [ex,eq])
  have ds : d ≠ s := fun eq => ns (by simp [ex,eq])
  rcases h.oneSide hx (ex.trans (pair_comm ..)) ad.symm with jt|jt
  · obtain ⟨t,ht,_,za,zb⟩ := jt
    have eq : s = t := by
      have m := Z.ma hs
      rw [za,mem_insert,mem_singleton] at m
      exact m.resolve_left ds.symm
    subst t
    exact ⟨a,d,s,⟨ad,as',ds⟩,(Link.full hx).1.trans ex,(Link.full hx).2.trans ex,
      ex,ya,yb,za,zb,ht,hs⟩
  obtain ⟨t,_,_,ya',_⟩ := jt
  have hm : d ∈ Y.A := by simp [ya']
  simp [ya,ad.symm,ds] at hm

theorem Block.unique (h : Block X Y Z) (hx : ¬X.thin) : Twist X Y Z := by
  have cx : X.M.card = 2 := (Link.full hx).1 ▸ X.ca
  obtain ⟨a,d,ad,ex⟩ := card_eq_two.mp cx
  rcases h.oneSide hx ex ad with jam|jam
  · obtain ⟨p,q,s,h'⟩ := h.rev.tri hx ex ad jam
    exact ⟨q,p,s,⟨h'.sep.1.symm,h'.sep.2.2,h'.sep.2.1⟩,h'.ax.trans (pair_comm ..),
      h'.bx.trans (pair_comm ..),h'.mx.trans (pair_comm ..),h'.az,h'.bz,h'.ay,h'.by',h'.mz,h'.my⟩
  exact h.tri hx ex ad jam

theorem Block.triangle (h : Block X Y Z) : Twist X Y Z ∨ Twist Y Z X ∨ Twist Z X Y := by
  rcases h.thick with nx|ny|nz
  · exact .inl (h.unique nx)
  · exact .inr (.inl (h.rot.unique ny))
  exact .inr (.inr (h.rot.rot.unique nz))

#print axioms Block.triangle

end
end LECC.Splice

