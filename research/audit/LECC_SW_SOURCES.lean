import Std

/-!
  Two distinct singleton outputs in an ordered interval.
  All predicates use the same type of actual colour names.
  No assumption of a perfect matching, surjectivity or injectivity of
  singleton rows. No graph-level encoding of the reduction.
-/

namespace LECC.SWSources

variable {C : Type} {A B P T : C → Prop} {R S : C → C → Prop}
  {x z y u m n a b : C}

/-- The two elementary counting facts about a three-element list. -/
structure Three (L : C → Prop) : Prop where
  pick : ∀ i j : C, ∃ t, L t ∧ t ≠ i ∧ t ≠ j
  cap : ∀ {i j k t}, L i → L j → L k → L t → i ≠ j → i ≠ k → j ≠ k →
    t = i ∨ t = j ∨ t = k

theorem Three.same (hA : Three A) (hB : Three B)
    (s : ∀ t, A t → B t) {i : C} (hi : B i) : A i := by
  obtain ⟨j,hj,hji,_⟩ := hA.pick i i
  obtain ⟨k,hk,hki,hkj⟩ := hA.pick i j
  obtain ⟨l,hl,hlj,hlk⟩ := hA.pick j k
  rcases hB.cap hi (s j hj) (s k hk) (s l hl) hji.symm hki.symm hkj.symm with e|e|e
  · exact e ▸ hl
  · exact False.elim (hlj e)
  · exact False.elim (hlk e)

def Only (R : C → C → Prop) (x y : C) := ∀ b, R x b → b = y

structure Safe (A : C → Prop) (R : C → C → Prop) : Prop where
  total : ∀ x, A x → ∃ b, R x b
  faithful : ∀ {x z y u}, A x → A z → x ≠ z → y ≠ u →
    Only R x y → Only R z u → y = x

def ProdRel (R S : C → C → Prop) (x y : C) := ∃ b, R x b ∧ S b y

theorem Safe.comp (r : Safe A R) (s : Safe B S) (fit : ∀ x b, A x → R x b → B b) :
    Safe A (ProdRel R S) := by
  constructor
  · intro x hx
    obtain ⟨a,ha⟩ := r.total x hx
    obtain ⟨b,hb⟩ := s.total a (fit x a hx ha)
    exact ⟨b,a,ha,hb⟩
  · intro x z y u hx hz xz yu h g
    have step : ∀ a b, R x a → R z b → y = a ∧ u = b := by
      intro a b ha hb
      have aa := fit x a hx ha
      have bb := fit z b hz hb
      have l : Only S a y := fun d hd => h d ⟨a,ha,hd⟩
      have k : Only S b u := fun d hd => g d ⟨b,hb,hd⟩
      have ab : a ≠ b := by
        rintro rfl
        obtain ⟨d,hd⟩ := s.total a aa
        exact yu ((l d hd).symm.trans (k d hd))
      exact ⟨s.faithful aa bb ab yu l k, s.faithful bb aa ab.symm yu.symm k l⟩
    obtain ⟨a,ha⟩ := r.total x hx
    obtain ⟨b,hb⟩ := r.total z hz
    exact r.faithful hx hz xz yu (fun c hc => (step c b hc hb).1.symm)
      (fun c hc => (step a c ha hc).2.symm)

def Ask (B : C → Prop) (q x b : C) := B b ∧ x ≠ b ∧ (x = q ∨ b = q)

theorem askSafe (A : C → Prop) (hB : Three B) (hq : B y) :
    Safe A (Ask B y) := by
  constructor
  · intro x _
    by_cases h : x = y
    · obtain ⟨b,hb,bx,_⟩ := hB.pick x x
      exact ⟨b,hb,bx.symm,.inl h⟩
    exact ⟨y,hq,h,.inr rfl⟩
  · intro x z i j _ _ _ ij l g
    have one : ∀ v w, Only (Ask B y) v w → y = w := by
      intro v w h
      by_cases vy : v = y
      · obtain ⟨b,hb,bv,bw⟩ := hB.pick v w
        exact False.elim (bw (h b ⟨hb,bv.symm,.inl vy⟩))
      exact h y ⟨hq,vy,.inr rfl⟩
    exact False.elim (ij ((one x i l).symm.trans (one z j g)))

def Hit (A P : C → Prop) (R : C → C → Prop) (x m b : C) :=
  P m ∧ m ≠ x ∧ b ≠ m ∧ ∃ a, A a ∧ a ≠ x ∧ a ≠ m ∧ R a b

def Wrap (A P T : C → Prop) (R : C → C → Prop) (x y : C) :=
  ∃ m b, Hit A P R x m b ∧ T y ∧ y ≠ m ∧ y ≠ b

def Dead (A P : C → Prop) (R : C → C → Prop) (x m : C) :=
  P m ∧ m ≠ x ∧ ∀ b, ¬Hit A P R x m b

theorem Dead.only (d : Dead A P R x m) (ha : A a) (ax : a ≠ x) (am : a ≠ m) :
    Only R a m := by
  intro b hb
  exact Classical.byContradiction fun bm => d.2.2 b ⟨d.1,d.2.1,bm,a,ha,ax,am,hb⟩

theorem noTwo (r : Safe A R) (hA : Three A)
    (d : Dead A P R x m) (e : Dead A P R z n) (mn : m ≠ n) : False := by
  obtain ⟨a,ha,ax,am⟩ := hA.pick x m
  obtain ⟨b,hb,bz,bn⟩ := hA.pick z n
  have l := d.only ha ax am
  have g := e.only hb bz bn
  by_cases ab : a = b
  · subst b
    obtain ⟨t,ht⟩ := r.total a ha
    exact mn ((l t ht).symm.trans (g t ht))
  exact am (r.faithful ha hb ab mn l g).symm

theorem wrapTotal (r : Safe A R) (hA : Three A) (hP : Three P) (hT : Three T)
    (x : C) : ∃ y, Wrap A P T R x y := by
  apply Classical.byContradiction
  intro bad
  have dead : ∀ m, P m → m ≠ x → Dead A P R x m := by
    intro m hm mx
    refine ⟨hm,mx,?_⟩
    intro b hb
    obtain ⟨y,hy,ym,yb⟩ := hT.pick m b
    exact bad ⟨y,m,b,hb,hy,ym,yb⟩
  obtain ⟨m,hm,mx,_⟩ := hP.pick x x
  obtain ⟨n,hn,nx,nm⟩ := hP.pick x m
  exact noTwo r hA (dead n hn nx) (dead m hm mx) nm

def Block (T : C → Prop) (y i : C) := T i ∧ i ≠ y

theorem hitBlock (hT : Three T) (h : Only (Wrap A P T R) x y)
    (k : Hit A P R x m b) : Block T y m ∧ Block T y b := by
  obtain ⟨v,hv,vm,vb⟩ := hT.pick m b
  have vy := h v ⟨m,b,k,hv,vm,vb⟩
  subst v
  have cover : ∀ w, T w → w = m ∨ w = b ∨ w = y := by
    intro w hw
    by_cases wm : w = m
    · exact .inl wm
    by_cases wb : w = b
    · exact .inr (.inl wb)
    exact .inr (.inr (h w ⟨m,b,k,hw,wm,wb⟩))
  obtain ⟨s,hs,sb,sy⟩ := hT.pick b y
  obtain ⟨t,ht,tm,ty⟩ := hT.pick m y
  have sm := (cover s hs).resolve_right (fun e => e.elim sb sy)
  have tb := ((cover t ht).resolve_left tm).resolve_right ty
  exact ⟨⟨sm ▸ hs,vm.symm⟩,⟨tb ▸ ht,vb.symm⟩⟩

theorem deadOf (hT : Three T) (h : Only (Wrap A P T R) x y)
    (hm : P m) (mx : m ≠ x) (out : ¬Block T y m) : Dead A P R x m :=
  ⟨hm,mx,fun _ k => out (hitBlock hT h k).1⟩

theorem outFacts (r : Safe A R) (hA : Three A) (hP : Three P) (hT : Three T)
    (h : Only (Wrap A P T R) x y) (hm : P m) (mx : m ≠ x) (out : ¬Block T y m) :
    P x ∧ ∀ i, P i → A i := by
  have d := deadOf hT h hm mx out
  have cover : ∀ i j, A i → i ≠ x → i ≠ m → P j → j ≠ m → j ≠ i → j = x := by
    intro i j hi ix im hj jm ji
    obtain ⟨c,hc⟩ := r.total i hi
    have cm := d.only hi ix im c hc
    subst c
    apply Classical.byContradiction
    intro jx
    exact out (hitBlock hT h (m := j) (b := m) ⟨hj,jx,jm.symm,i,hi,ix,ji.symm,hc⟩).2
  obtain ⟨a,ha,ax,am⟩ := hA.pick x m
  obtain ⟨j,hj,jm,ja⟩ := hP.pick m a
  have px : P x := (cover a j ha ax am hj jm ja) ▸ hj
  have sub : ∀ i, A i → P i := by
    intro i hi
    by_cases ix : i = x
    · exact ix.symm ▸ px
    by_cases im : i = m
    · exact im.symm ▸ hm
    obtain ⟨l,hl,lx,lm⟩ := hP.pick x m
    have li : l = i := Classical.byContradiction (fun ne => lx (cover i l hi ix im hl lm ne))
    exact li ▸ hl
  exact ⟨px,fun _ hi => hA.same hP sub hi⟩

theorem forcedIn (r : Safe A R) (hA : Three A) (hP : Three P) (hT : Three T)
    (h : Only (Wrap A P T R) x y) : P x := by
  apply Classical.byContradiction
  intro no
  have inside : ∀ i, P i → Block T y i := by
    intro i hi
    have ix : i ≠ x := fun eq => no (eq ▸ hi)
    exact Classical.byContradiction fun out => no (outFacts r hA hP hT h hi ix out).1
  obtain ⟨t,ht⟩ := wrapTotal r hA hP hT x
  have ty := h t ht
  obtain ⟨m,b,_,tt,_⟩ := ht
  have py : P y := hP.same hT (fun i hi => (inside i hi).1) (ty ▸ tt)
  exact (inside y py).2 rfl

theorem crossBlock (r : Safe A R) (hA : Three A) (hP : Three P) (hT : Three T)
    (h : Only (Wrap A P T R) x y) (g : Only (Wrap A P T R) z u)
    (xz : x ≠ z) : Block T y z := by
  have px := forcedIn r hA hP hT h
  have pz := forcedIn r hA hP hT g
  apply Classical.byContradiction
  intro out
  have d := deadOf hT h pz xz.symm out
  have sub := (outFacts r hA hP hT h pz xz.symm out).2
  obtain ⟨n,hn,nx,nz⟩ := hP.pick x z
  have an := sub n hn
  obtain ⟨c,hc⟩ := r.total n an
  have cz := d.only an nx nz c hc
  subst c
  have k : Hit A P R z x z := ⟨px,xz,xz.symm,n,an,nz,nx,hc⟩
  have bn : ¬Block T u n := by
    intro en
    obtain ⟨t,ht⟩ := wrapTotal r hA hP hT z
    have tu := g t ht
    obtain ⟨_,_,_,tt,_⟩ := ht
    obtain ⟨⟨tx,xu⟩,⟨tz,zu⟩⟩ := hitBlock hT g k
    exact (hT.cap tx tz (tu ▸ tt : T u) en.1 xz xu zu).elim nx (fun e => e.elim nz en.2)
  exact noTwo r hA (deadOf hT g hn nz bn) d nz

theorem wrapSafe (B : C → Prop) (r : Safe A R) (hA : Three A) (hP : Three P) (hT : Three T) :
    Safe B (Wrap A P T R) := by
  refine ⟨fun x _ => wrapTotal r hA hP hT x,?_⟩
  intro x z y u _ _ xz yu h g
  have px := forcedIn r hA hP hT h
  have pz := forcedIn r hA hP hT g
  obtain ⟨tz,zy⟩ := crossBlock r hA hP hT h g xz
  obtain ⟨tx,xu⟩ := crossBlock r hA hP hT g h xz.symm
  obtain ⟨t,ht⟩ := wrapTotal r hA hP hT x
  have ty := h t ht
  obtain ⟨_,_,_,tt,_⟩ := ht
  have hy : T y := ty ▸ tt
  obtain ⟨s,hs⟩ := wrapTotal r hA hP hT z
  have su := g s hs
  obtain ⟨_,_,_,ts,_⟩ := hs
  have hu : T u := su ▸ ts
  apply Classical.byContradiction
  intro yx
  have uz := ((hT.cap tx tz hy hu xz (Ne.symm yx) zy).resolve_left xu.symm).resolve_right yu.symm
  have pair : ∀ i, Block T y i → i = x ∨ i = z := by
    intro i hi
    exact (hT.cap tx tz hy hi.1 xz (Ne.symm yx) zy).elim Or.inl
      (fun e => Or.inr (e.resolve_right hi.2))
  obtain ⟨m,hm,mx,mz⟩ := hP.pick x z
  have out : ¬ Block T y m := fun hw => (pair m hw).elim mx mz
  have d := deadOf hT h hm mx out
  have sub := (outFacts r hA hP hT h hm mx out).2
  have az := sub z pz
  have am := sub m hm
  have l := d.only az xz.symm mz.symm
  have k : Only R m x := by
    intro c hc
    have cz : c ≠ z := by
      rintro rfl
      have hit : Hit A P R c x c := ⟨px,xz,xz.symm,m,am,mz,mx,hc⟩
      exact (hitBlock hT g hit).2.2 uz.symm
    have hit : Hit A P R x z c := ⟨pz,xz.symm,cz,m,am,mx,mz,hc⟩
    exact (pair c (hitBlock hT h hit).2).resolve_right cz
  exact mz (r.faithful az am mz.symm mx l k)

/-- One can choose the input and the arrival together so the arrival
does not block the other root colour. -/
theorem shortPair (r : Safe A R) (hx : A x) (hz : A z) (xz : x ≠ z) :
    (∃ b, R x b ∧ b ≠ z) ∨ ∃ b, R z b ∧ b ≠ x := by
  apply Classical.byContradiction
  intro no
  have l : Only R x z := fun b hb => Classical.byContradiction fun ne => no (.inl ⟨b,hb,ne⟩)
  have k : Only R z x := fun b hb => Classical.byContradiction fun ne => no (.inr ⟨b,hb,ne⟩)
  exact xz.symm (r.faithful hx hz xz xz.symm l k)

/-- A marked first/last pair containing a short root. -/
theorem shortEnclosure (r : Safe A R) (hA : Three A) (hP : Three P) (hT : Three T)
    (dummy : C) :
    ∃ a m b y, A a ∧ P m ∧ a ≠ dummy ∧ m ≠ dummy ∧ a ≠ m ∧
      R a b ∧ b ≠ m ∧ T y ∧ y ≠ m ∧ y ≠ b := by
  obtain ⟨y,m,b,⟨pm,mx,bm,a,ha,ax,am,hab⟩,ty,ym,yb⟩ := wrapTotal r hA hP hT dummy
  exact ⟨a,m,b,y,ha,pm,ax,mx,am,hab,bm,ty,ym,yb⟩

/-- A second test meets every two by two square. It can come from
a different decomposition, provided its witnesses live in the SAME R. -/
def Squares (A T : C → Prop) (R : C → C → Prop) :=
  ∀ x z i j, A x → A z → x ≠ z → T i → T j → i ≠ j →
    R x i ∨ R x j ∨ R z i ∨ R z j

theorem faithfulViaSquares (r : Safe A R) (p : Squares A T R) (hT : Three T)
    (hx : A x) (hz : A z) (xz : x ≠ z) (h : Only R x y) (g : Only R z u) :
    y = x ∧ u = z := by
  have yu : y ≠ u := by
    intro eq
    subst u
    obtain ⟨i,hi,iy,_⟩ := hT.pick y y
    obtain ⟨j,hj,jy,ji⟩ := hT.pick y i
    rcases p x z i j hx hz xz hi hj ji.symm with xi|xj|zi|zj
    · exact iy (h i xi)
    · exact jy (h j xj)
    · exact iy (g i zi)
    · exact jy (g j zj)
  exact ⟨r.faithful hx hz xz yu h g, r.faithful hz hx xz.symm yu.symm g h⟩

theorem safeLarger (r : Safe A R) (sub : ∀ x y, R x y → S x y) : Safe A S := by
  constructor
  · intro x hx
    obtain ⟨y,hy⟩ := r.total x hx
    exact ⟨y,sub x y hy⟩
  · intro x z y u hx hz xz yu h g
    exact r.faithful hx hz xz yu (fun b hb => h b (sub x b hb))
      (fun b hb => g b (sub z b hb))

/-- A genuine identity of actual names may have different types
for the outgoing position numbers, here suppressed. -/
theorem idSafe (A : C → Prop) : Safe A (fun x y => x = y) :=
  ⟨fun x _ => ⟨x,rfl⟩, fun {_ _ _ _} _ _ _ _ l _ => (l _ rfl).symm⟩

/-- Graph-free syntax of independent noncrossing intervals. Any
composition of edges, requests and properly nested pairs is safe. -/
inductive Interval (C : Type) : (C → Prop) → (C → Prop) → (C → C → Prop) → Prop where
  | edge (A : C → Prop) : Interval C A A (fun x y => x = y ∧ A x)
  | req {A B : C → Prop} {q : C} : Three B → B q → Interval C A B (Ask B q)
  | join {A B D : C → Prop} {R S : C → C → Prop} : Interval C A B R →
      Interval C B D S → Interval C A D (ProdRel R S)
  | pair {A B P T Z : C → Prop} {R : C → C → Prop} : Interval C A Z R →
      Three A → Three P → Three T → Interval C B T (Wrap A P T R)

theorem intervalSafe (i : Interval C A B R) : Safe A R ∧ (∀ x y, A x → R x y → B y) := by
  induction i with
  | edge A =>
    exact ⟨⟨fun x hx => ⟨x,rfl,hx⟩, fun {_ _ _ _} hx _ _ _ l _ =>
      (l _ ⟨rfl,hx⟩).symm⟩,fun _ _ hx h => h.1 ▸ hx⟩
  | req hb hq => exact ⟨askSafe _ hb hq,fun _ _ _ h => h.1⟩
  | join _ _ h k =>
    refine ⟨h.1.comp k.1 h.2,?_⟩
    rintro x y hx ⟨m,hm,my⟩
    exact k.2 m y (h.2 x m hx hm) my
  | pair _ ha hp ht h =>
    refine ⟨wrapSafe _ h.1 ha hp ht,?_⟩
    rintro x y _ ⟨m,b,_,hy,_⟩
    exact hy

#print axioms intervalSafe
#print axioms faithfulViaSquares
#print axioms safeLarger

#print axioms Safe.comp
#print axioms askSafe
#print axioms wrapSafe
#print axioms shortPair
#print axioms shortEnclosure

end LECC.SWSources


