import Std

/-!
# Forbidden pairs at two ports

All relations in this file record impossibility. True colour names belong
to a common arbitrary type. The two operations are local and abstract.
-/

namespace LECC.DiffPort

variable {α : Type}

abbrev Rel (α : Type) := α → α → Prop
abbrev Pal (α : Type) := α → Prop

def Diag (D : Rel α) : Prop := ∀ x y, D x y → x = y
def Row (D : Rel α) (r : α) : Prop := ∀ x y, D x y → x = r
def Col (D : Rel α) (s : α) : Prop := ∀ x y, D x y → y = s

def Shape (D : Rel α) : Prop := Diag D ∨ (∃ r, Row D r) ∨ (∃ s, Col D s)

def F (D : Rel α) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ D b a ∧ D a c

def C (D : Rel α) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ D b b ∧ D a c

def X (D : Rel α) : Prop :=
  ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ D b c ∧ D a d

def R (D : Rel α) : Prop :=
  ∃ a b, a ≠ b ∧ D a b ∧ D b a

def T (D : Rel α) : Prop :=
  ∃ a b, a ≠ b ∧ D a a ∧ D a b ∧ D b b

def Bad (D : Rel α) : Prop := F D ∨ C D ∨ X D ∨ R D ∨ T D

variable {D : Rel α} {x y u v : α}

theorem meet (h : ¬Bad D) (d : D x y) (ne : x ≠ y) (q : D u v) :
    x = u ∨ y = v := by
  by_cases hx : x = u
  · exact .inl hx
  by_cases hy : y = v
  · exact .inr hy
  exfalso
  apply h
  by_cases hu : u = v
  · subst v
    exact .inr (.inl ⟨x,u,y,hx,ne,Ne.symm hy,q,d⟩)
  by_cases h1 : y = u
  · subst u
    by_cases h2 : x = v
    · subst v
      exact .inr (.inr (.inr (.inl ⟨x,y,ne,d,q⟩)))
    exact .inl ⟨y,x,v,Ne.symm ne,hy,h2,d,q⟩
  by_cases h2 : x = v
  · subst v
    exact .inl ⟨x,u,y,hx,ne,Ne.symm h1,q,d⟩
  exact .inr (.inr (.inl ⟨u,x,y,v,Ne.symm hx,Ne.symm h1,hu,ne,h2,hy,d,q⟩))

theorem shape_of_no_bad (h : ¬Bad D) : Shape D := by
  by_cases hd : Diag D
  · exact .inl hd
  unfold Diag at hd
  obtain ⟨x,hx⟩ := Classical.not_forall.mp hd
  obtain ⟨y,hy⟩ := Classical.not_forall.mp hx
  obtain ⟨d,ne⟩ := Classical.not_imp.mp hy
  by_cases hr : Row D x
  · exact .inr (.inl ⟨x,hr⟩)
  unfold Row at hr
  obtain ⟨u,hu⟩ := Classical.not_forall.mp hr
  obtain ⟨v,hv⟩ := Classical.not_forall.mp hu
  obtain ⟨q,ux⟩ := Classical.not_imp.mp hv
  have yv := (meet h d ne q).resolve_left (Ne.symm ux)
  subst v
  refine .inr (.inr ⟨y,?_⟩)
  intro r s p
  by_cases sy : s = y
  · exact sy
  have xr := (meet h d ne p).resolve_right (Ne.symm sy)
  subst r
  have uy : u = y := by
    apply Classical.byContradiction
    intro ht
    exact False.elim ((meet h q ht p).elim ux (Ne.symm sy))
  have xs : x = s := by
    apply Classical.byContradiction
    intro ht
    exact False.elim ((meet h p ht q).elim (Ne.symm ux) sy)
  subst u
  subst s
  exact False.elim (h (.inr (.inr (.inr (.inr ⟨x,y,ne,p,d,q⟩)))))

private theorem no_pair (h : Shape D) (d : D x y) (ne : x ≠ y) (q : D u v)
    (xu : x ≠ u) (yv : y ≠ v) : False := by
  rcases h with hd | ⟨a,ha⟩ | ⟨b,hb⟩
  · exact ne (hd x y d)
  · exact xu ((ha x y d).trans (ha u v q).symm)
  · exact yv ((hb x y d).trans (hb u v q).symm)

theorem shape_iff (D : Rel α) : Shape D ↔ ¬Bad D := by
  refine ⟨?_,shape_of_no_bad⟩
  intro h b
  rcases b with f | c | q | r | t
  · obtain ⟨_,_,_,ab,ac,_,d,p⟩ := f
    exact no_pair h d (Ne.symm ab) p (Ne.symm ab) ac
  · obtain ⟨_,_,_,ab,ac,bc,d,p⟩ := c
    exact no_pair h p ac d ab (Ne.symm bc)
  · obtain ⟨_,_,_,_,ab,_,_,bc,_,cd,d,p⟩ := q
    exact no_pair h d bc p (Ne.symm ab) cd
  · obtain ⟨_,_,ab,d,p⟩ := r
    exact no_pair h d ab p ab (Ne.symm ab)
  · obtain ⟨a,b,ab,d,p,q⟩ := t
    rcases h with hd | ⟨_,hr⟩ | ⟨_,hc⟩
    · exact ab (hd a b p)
    · exact ab ((hr a a d).trans (hr b b q).symm)
    · exact ab ((hc a a d).trans (hc b b q).symm)

def Trio (A : Pal α) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ z, A z ↔ z = a ∨ z = b ∨ z = c

variable {A B P Q : Pal α} {r : α}

theorem spare (a : Trio A) (x y : α) : ∃ z, A z ∧ z ≠ x ∧ z ≠ y := by
  obtain ⟨i,j,k,ij,ik,jk,h⟩ := a
  have hi := (h i).mpr (.inl rfl)
  have hj := (h j).mpr (.inr (.inl rfl))
  have hk := (h k).mpr (.inr (.inr rfl))
  by_cases ci : i ≠ x ∧ i ≠ y
  · exact ⟨i,hi,ci⟩
  by_cases cj : j ≠ x ∧ j ≠ y
  · exact ⟨j,hj,cj⟩
  exact ⟨k,hk,by grind⟩

theorem forced (a : Trio A) (f : ∀ i, A i → i ≠ x → i ≠ y → i = r) :
    x ≠ y ∧ x ≠ r ∧ y ≠ r ∧ ∀ z, A z ↔ z = x ∨ z = y ∨ z = r := by
  obtain ⟨i,hi,ir,iy⟩ := spare a r y
  obtain ⟨j,hj,jr,jx⟩ := spare a r x
  obtain ⟨k,hk,kx,ky⟩ := spare a x y
  have ix : i = x := Classical.byContradiction fun h => ir (f i hi h iy)
  have jy : j = y := Classical.byContradiction fun h => jr (f j hj jx h)
  have kr := f k hk kx ky
  subst i
  subst j
  subst k
  refine ⟨iy,ir,jr,?_⟩
  intro z
  constructor
  · intro hz
    by_cases zx : z = x
    · exact .inl zx
    by_cases zy : z = y
    · exact .inr (.inl zy)
    exact .inr (.inr (f z hz zx zy))
  · rintro (rfl | rfl | rfl)
    · exact hi
    · exact hj
    · exact hk

/-! ## Adjacent distinct bases with one residual arm each -/

def Join (D : Rel α) (A B P : Pal α) (x y : α) : Prop :=
  ∀ z, P z → z ≠ x → z ≠ y →
    ∀ i, A i → i ≠ x → i ≠ z →
    ∀ j, B j → j ≠ y → j ≠ z → D i j

private theorem join_diag (a : Trio A) (b : Trio B) (p : Trio P) (d : Diag D)
    (h : Join D A B P x y) : ∀ w, (A w ∧ ¬B w) ↔ (w = x ∧ x ≠ y) := by
  obtain ⟨z,hz,zx,zy⟩ := spare p x y
  obtain ⟨i,hi,ix,iz⟩ := spare a x z
  obtain ⟨j,hj,jy,jz⟩ := spare b y z
  have e := d i j (h z hz zx zy i hi ix iz j hj jy jz)
  subst j
  obtain ⟨_,_,_,ha⟩ := forced a (x:=x) (y:=z) (r:=i)
    (fun k hk kx kz => d k i (h z hz zx zy k hk kx kz i hj jy jz))
  obtain ⟨_,_,_,hb⟩ := forced b (x:=y) (y:=z) (r:=i)
    (fun k hk ky kz => (d i k (h z hz zx zy i hi ix iz k hk ky kz)).symm)
  intro w
  rw [ha,hb]
  grind

private theorem join_row (a : Trio A) (b : Trio B) (p : Trio P) (d : Row D r)
    (h : Join D A B P x y) : ∀ w, (P w ∧ ¬(A w ∧ w ≠ r)) ↔ w = y := by
  obtain ⟨z,hz,zx,zy⟩ := spare p x y
  have eq (t : α) (ht : P t) (tx : t ≠ x) (ty : t ≠ y) :
      x ≠ t ∧ x ≠ r ∧ t ≠ r ∧ ∀ w, A w ↔ w = x ∨ w = t ∨ w = r := by
    obtain ⟨j,hj,jy,jt⟩ := spare b y t
    apply forced a
    exact fun i hi ix it => d i j (h t ht tx ty i hi ix it j hj jy jt)
  obtain ⟨_,xr,zr,ha⟩ := eq z hz zx zy
  have force (t : α) (ht : P t) (tx : t ≠ x) (ty : t ≠ y) : t = z := by
    obtain ⟨_,_,tr,ht'⟩ := eq t ht tx ty
    have hta := (ht' t).mpr (.inr (.inl rfl))
    exact ((ha t).mp hta).resolve_left tx |>.resolve_right tr
  obtain ⟨xy,_,_,hp⟩ := forced p force
  intro w
  rw [hp,ha]
  grind

theorem join_shape (a : Trio A) (b : Trio B) (p : Trio P) (d : Shape D) :
    Shape (Join D A B P) := by
  by_cases hd : Diag (Join D A B P)
  · exact .inl hd
  unfold Diag at hd
  obtain ⟨x,hx⟩ := Classical.not_forall.mp hd
  obtain ⟨y,hy⟩ := Classical.not_forall.mp hx
  obtain ⟨h,ne⟩ := Classical.not_imp.mp hy
  rcases d with hd | ⟨r,hr⟩ | ⟨r,hr⟩
  · have hx' := (join_diag a b p hd h x).mpr ⟨rfl,ne⟩
    refine .inr (.inl ⟨x,?_⟩)
    intro u v g
    exact ((join_diag a b p hd g x).mp hx').1.symm
  · have hy' := (join_row a b p hr h y).mpr rfl
    refine .inr (.inr ⟨y,?_⟩)
    intro u v g
    exact ((join_row a b p hr g y).mp hy').symm
  · have flip {s t} (g : Join D A B P s t) :
        Join (fun i j => D j i) B A P t s :=
      fun z hz zt zs j hj jt jz i hi is' iz => g z hz zs zt i hi is' iz j hj jt jz
    have hrow : Row (fun i j => D j i) r := fun i j => hr j i
    have hx' := (join_row b a p hrow (flip h) x).mpr rfl
    refine .inr (.inl ⟨x,?_⟩)
    intro u v g
    exact ((join_row b a p hrow (flip g) x).mp hx').symm

/-! ## A double edge at one base

A supplies the connecting arm. P and Q supply the two parallel edges.
-/

def PairOK (P Q : Pal α) (y z : α) : Prop :=
  ∃ i j, P i ∧ Q j ∧ i ≠ y ∧ i ≠ z ∧ j ≠ y ∧ j ≠ z ∧ i ≠ j

private theorem blocked (p : Trio P) (q : Trio Q) (h : ¬PairOK P Q y x) :
    P y ∧ P x ∧ y ≠ x := by
  obtain ⟨j,hj,jy,jx⟩ := spare q y x
  have f : ∀ i, P i → i ≠ y → i ≠ x → i = j := by
    intro i hi iy ix
    apply Classical.byContradiction
    intro ij
    exact h ⟨i,j,hi,hj,iy,ix,jy,jx,ij⟩
  obtain ⟨yx,_,_,hp⟩ := forced p f
  exact ⟨(hp y).mpr (.inl rfl),(hp x).mpr (.inr (.inl rfl)),yx⟩

private theorem exhausted (a : Trio A) (ax : A x) (ay : A y) (ar : A r)
    (xy : x ≠ y) (xr : x ≠ r) (yr : y ≠ r) (u : α) (au : A u) :
    u = x ∨ u = y ∨ u = r := by
  obtain ⟨i,j,k,_,_,_,ha⟩ := a
  rw [ha] at ax ay ar au
  clear ha
  grind

theorem active (a : Trio A) (p : Trio P) (q : Trio Q) (y : α) :
    ∃ z, A z ∧ PairOK P Q y z := by
  apply Classical.byContradiction
  intro fail
  have dead (z : α) (hz : A z) : P y ∧ P z ∧ y ≠ z :=
    blocked p q (fun ok => fail ⟨z,hz,ok⟩)
  obtain ⟨i,j,k,ij,ik,jk,ha⟩ := a
  obtain ⟨hy,hi,yi⟩ := dead i ((ha i).mpr (.inl rfl))
  obtain ⟨_,hj,yj⟩ := dead j ((ha j).mpr (.inr (.inl rfl)))
  obtain ⟨_,hk,yk⟩ := dead k ((ha k).mpr (.inr (.inr rfl)))
  exact (exhausted p hi hj hk ij ik jk y hy).elim yi (fun e => e.elim yj yk)

theorem rigid (a : Trio A) (p : Trio P) (q : Trio Q) (yv : y ≠ v)
    (f : ∀ z, A z → PairOK P Q y z → z = x)
    (g : ∀ z, A z → PairOK P Q v z → z = u) : x = y := by
  obtain ⟨t,ht,ok⟩ := active a p q y
  have tx := f t ht ok
  subst t
  obtain ⟨i,hi,ix,_⟩ := spare a x x
  obtain ⟨j,hj,jx,ji⟩ := spare a x i
  obtain ⟨py,pi',yi⟩ := blocked p q (y:=y) (x:=i) (fun e => ix (f i hi e))
  obtain ⟨_,pj,yj⟩ := blocked p q (y:=y) (x:=j) (fun e => jx (f j hj e))
  have hp := exhausted p py pi' pj yi yj (Ne.symm ji)
  by_cases px : P x
  · exact (hp x px).resolve_right (fun e => e.elim (Ne.symm ix) (Ne.symm jx))
  have vx : PairOK P Q v x := Classical.byContradiction fun h => px (blocked p q h).2.1
  have xu := g x ht vx
  subst u
  obtain ⟨pv,_,vi⟩ := blocked p q (y:=v) (x:=i) (fun e => ix (g i hi e))
  obtain ⟨_,_,vj⟩ := blocked p q (y:=v) (x:=j) (fun e => jx (g j hj e))
  exact False.elim ((hp v pv).elim (Ne.symm yv) (fun e => e.elim vi vj))

def Double (D : Rel α) (A P Q : Pal α) (x y : α) : Prop :=
  ∀ z, A z → PairOK P Q y z → D x z

theorem double_shape (a : Trio A) (p : Trio P) (q : Trio Q) (d : Shape D) :
    Shape (Double D A P Q) := by
  by_cases hd : Diag (Double D A P Q)
  · exact .inl hd
  unfold Diag at hd
  obtain ⟨x,hx⟩ := Classical.not_forall.mp hd
  obtain ⟨y,hy⟩ := Classical.not_forall.mp hx
  obtain ⟨h,ne⟩ := Classical.not_imp.mp hy
  rcases d with hd | ⟨r,hr⟩ | ⟨r,hc⟩
  · refine .inr (.inr ⟨y,?_⟩)
    intro u v g
    apply Classical.byContradiction
    intro vy
    exact ne (rigid a p q (Ne.symm vy) (u:=u)
      (fun z hz e => (hd x z (h z hz e)).symm) (fun z hz e => (hd u z (g z hz e)).symm))
  · refine .inr (.inl ⟨r,?_⟩)
    intro u v g
    obtain ⟨z,hz,e⟩ := active a p q v
    exact hr u z (g z hz e)
  · refine .inr (.inr ⟨y,?_⟩)
    intro u v g
    apply Classical.byContradiction
    intro vy
    have f := fun z hz e => hc x z (h z hz e)
    have w := fun z hz e => hc u z (g z hz e)
    exact vy ((rigid a p q vy w f).symm.trans (rigid a p q (Ne.symm vy) f w))

private theorem other (x y : α) (xy : x ≠ y) (r : α) :
    ∃ z, (z = x ∨ z = y) ∧ z ≠ r := by
  by_cases xr : x = r
  · exact ⟨y,.inr rfl,fun yr => xy (xr.trans yr.symm)⟩
  exact ⟨x,.inl rfl,xr⟩

/-- On two binary short lists there is a distinct pair outside any
forbidden relation having the asserted shape. -/
theorem binary_extension (d : Shape D) (x y u v : α) (xy : x ≠ y) (uv : u ≠ v) :
    ∃ a b, (a = x ∨ a = y) ∧ (b = u ∨ b = v) ∧ a ≠ b ∧ ¬D a b := by
  rcases d with hd | ⟨r,hr⟩ | ⟨r,hc⟩
  · obtain ⟨b,hb,bx⟩ := other u v uv x
    exact ⟨x,b,.inl rfl,hb,Ne.symm bx,fun h => bx (hd x b h).symm⟩
  · obtain ⟨a,ha,ar⟩ := other x y xy r
    obtain ⟨b,hb,ba⟩ := other u v uv a
    exact ⟨a,b,ha,hb,Ne.symm ba,fun h => ar (hr a b h)⟩
  · obtain ⟨b,hb,br⟩ := other u v uv r
    obtain ⟨a,ha,ab⟩ := other x y xy b
    exact ⟨a,b,ha,hb,ab,fun h => br (hc a b h)⟩

#print axioms meet
#print axioms shape_of_no_bad
#print axioms no_pair
#print axioms shape_iff
#print axioms spare
#print axioms forced
#print axioms join_diag
#print axioms join_row
#print axioms join_shape
#print axioms blocked
#print axioms exhausted
#print axioms active
#print axioms rigid
#print axioms double_shape

#print axioms other
#print axioms binary_extension

end LECC.DiffPort
