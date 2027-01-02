import Std

/-!
Three-list arms. The statements below concern actual two-port relations,
after the graph has been cut into pieces. They do not assert that all such
relations are realisable. No coloring conjecture is assumed.
-/
namespace LECC.FullArms
set_option autoImplicit false

variable {C : Type}
abbrev Port (C : Type) := C → C → Prop
def Pair (a b x : C) := x = a ∨ x = b
def Three (a b c x : C) := x = a ∨ x = b ∨ x = c
def Link (R S : Port C) (P : C → Prop) : Port C :=
  fun u v => ∃ z, P z ∧ R u z ∧ S z v
def Bad (R : Port C) (a b c d : C) :=
  ∀ u v, Pair a b u → Pair c d v → R u v → u = v
def Corner (R : Port C) (a b c d : C) :=
  ¬ R a c ∧ ¬ R a d ∧ ¬ R b c

variable {R S T : Port C} {a b c d x y z t u v : C}

theorem closeRoot (h : Corner R a b c b) : Bad R a b c b := by
  rintro _ _ (rfl | rfl) (rfl | rfl) w
  · exact (h.1 w).elim
  · exact (h.2.1 w).elim
  · exact (h.2.2 w).elim
  · rfl

/-- Isolate a block using genuine witnesses on each side. -/
theorem cutBlock (h : Corner T a b c d)
    (L U : Port C) (glue : ∀ i j k l, L i j → R j k → U k l → T i l)
    (highL : L a x) (midL : L b y) (highR : U z c) (midR : U t d) :
    Corner R x y z t := by
  exact ⟨fun w => h.1 (glue _ _ _ _ highL w highR),
    fun w => h.2.1 (glue _ _ _ _ highL w midR),
    fun w => h.2.2 (glue _ _ _ _ midL w highR)⟩

theorem bridgeNames {P : C → Prop}
    (h : Corner (Link R S P) a b c d)
    (px : P x) (py : P y) (pz : P z)
    (hx : R a x) (hy : R b y) (oy : S y d) (hz : S z c) :
    x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  exact ⟨fun e => h.2.1 ⟨x,px,hx,e.symm ▸ oy⟩,
    fun e => h.2.2 ⟨y,py,hy,e.symm ▸ hz⟩,
    fun e => h.1 ⟨z,pz,e ▸ hx,hz⟩⟩

/-- A real three-color join needs x, y, z distinct. The logical
    implication even holds before that separate size check. -/
theorem compose (r : Corner R a b x y) (s : Corner S z y c d) :
    Corner (Link R S (Three x y z)) a b c d := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨_, (rfl|rfl|rfl), h, k⟩
    · exact r.1 h
    · exact r.2.1 h
    · exact s.1 k
  · rintro ⟨_, (rfl|rfl|rfl), h, k⟩
    · exact r.1 h
    · exact r.2.1 h
    · exact s.2.1 k
  · rintro ⟨_, (rfl|rfl|rfl), h, k⟩
    · exact r.2.2 h
    · exact s.2.2 k
    · exact s.1 k

theorem shortJoin (r : Corner R a b x y) (s : Corner S z y c b) :
    Bad (Link R S (Three x y z)) a b c b :=
  closeRoot (compose r s)

/-- Two parallel edges with common list {u,y,v}. -/
def Bundle (u y v : C) : Port C :=
  fun i j => ∃ f g, Three u y v f ∧ Three u y v g ∧
    f ≠ i ∧ f ≠ j ∧ g ≠ i ∧ g ≠ j ∧ f ≠ g

theorem parallelCorner (uy : u ≠ y) (uv : u ≠ v) (yv : y ≠ v) :
    Corner (Bundle u y v) u y v y := by
  have no : ∀ i j, Three u y v i → Three u y v j → i ≠ j →
      ¬ Bundle u y v i j := by
    intro i j hi hj ij
    rintro ⟨f,g,hf,hg,fi,fj,gi,gj,fg⟩
    unfold Three at *
    grind
  exact ⟨no u v (.inl rfl) (.inr (.inr rfl)) uv,
    no u y (.inl rfl) (.inr (.inl rfl)) uy,
    no y v (.inr (.inl rfl)) (.inr (.inr rfl)) yv⟩

theorem longJoin (r : Corner R a b x y) (s : Corner S z y c b)
    (uy : u ≠ y) (uv : u ≠ v) (yv : y ≠ v) :
    Bad (Link (Link R (Bundle u y v) (Three x y u)) S (Three v y z)) a b c b :=
  shortJoin (compose r (parallelCorner uy uv yv)) s

/-- Counting two selected blocks, plus the optional two-edge parallel block. -/
theorem weightBound (M w₁ w₂ rest : Nat)
    (total : M = w₁ + w₂ + rest + 1)
    (small : M ≤ w₁ + w₂ + 4)
    (pieces : rest = 0 ∨ 3 ≤ rest) :
    rest = 0 ∨ rest = 3 := by omega

/-- Case with no feasible pair, even if a common root color were allowed. -/
theorem emptyJoin {P : C → Prop}
    (left : ∀ i j, Pair a b i → P j → R i j → j = x)
    (right : ∀ i j, P i → Pair c d j → S i j → i ≠ x) :
    ∀ i j, Pair a b i → Pair c d j → ¬ Link R S P i j := by
  rintro i j hi hj ⟨k,pk,l,r⟩
  exact right k j pk hj r (left i k hi pk l)

/-- On an equal root, a bridge carries two disjoint classes of signals. -/
theorem twoChannels {P : C → Prop} (h : Bad (Link R S P) a b a b)
    (ab : a ≠ b) (pk : P x) :
    ¬ (R a x ∧ S x b) ∧ ¬ (R b x ∧ S x a) := by
  exact ⟨fun q => ab (h a b (.inl rfl) (.inr rfl) ⟨x,pk,q.1,q.2⟩),
    fun q => ab (h b a (.inr rfl) (.inl rfl) ⟨x,pk,q.1,q.2⟩).symm⟩

theorem binaryJoin {P D : C → Prop}
    (leftA : ∀ j, P j → R a j → D j)
    (leftB : ∀ j, P j → R b j → ¬ D j)
    (rightA : ∀ j, P j → S j a → D j)
    (rightB : ∀ j, P j → S j b → ¬ D j) :
    Bad (Link R S P) a b a b := by
  rintro _ _ (rfl|rfl) (rfl|rfl) ⟨j,pj,l,r⟩
  · rfl
  · exact (rightB j pj r (leftA j pj l)).elim
  · exact (leftB j pj l (rightA j pj r)).elim
  · rfl

theorem duplicate {P : C → Prop} (disj : ∀ j, P j → R a j → ¬ R b j) :
    Bad (Link R (fun i j => R j i) P) a b a b := by
  exact binaryJoin (D := R a) (fun _ _ w => w)
    (fun j p w v => disj j p v w) (fun _ _ w => w)
    (fun j p w v => disj j p v w)

/-- Once all three colors are reachable, a full projection on the
    reverse side keeps every color reachable across the next block. -/
theorem propagate {P Q : C → Prop}
    (first : ∀ j, P j → R a j ∨ R b j)
    (onto : ∀ k, Q k → ∃ j, P j ∧ S j k) :
    ∀ k, Q k → Link R S P a k ∨ Link R S P b k := by
  intro k q
  obtain ⟨j,p,r⟩ := onto k q
  rcases first j p with l|l
  · exact .inl ⟨j,p,l,r⟩
  · exact .inr ⟨j,p,l,r⟩

/-- Two root choices forced into one true color. A fresh degree-two
    vertex at the other end makes two copies incompatible. -/
theorem collapseCopy {P : C → Prop}
    (force : ∀ i j, Pair a b i → P j → R i j → j = x)
    (i k s t : C) (hi : Pair a b i) (hk : Pair a b k) (hs : P s) (ht : P t)
    (h : R i s) (g : R k t) : s = t :=
  (force i s hi hs h).trans (force k t hk ht g).symm

theorem collapseAlone {P : C → Prop}
    (force : ∀ i j, Pair a b i → P j → R i j → j = x)
    (cP : P c) (dP : P d) (cx : c ≠ x) (dx : d ≠ x) :
    Bad R a b c d := by
  rintro i _ hi (rfl | rfl) h
  · exact (cx (force i _ hi cP h)).elim
  · exact (dx (force i _ hi dP h)).elim

def Signal (R : Port C) (P : C → Prop) (a b : C) :=
  ∀ z, P z → R a z → z = b

theorem transfer {P Q : C → Prop}
    (r : Signal R P a x) (s : Signal S Q x y) :
    Signal (Link R S P) Q a y := by
  rintro j p ⟨i,pi,h,g⟩
  exact s j p ((r i pi h) ▸ g)

theorem swappedEnd {P : C → Prop}
    (r : Signal R P a b) (s : Signal R P b a) :
    Bad (Link R (fun i j => i ≠ j) P) a b a b := by
  rintro _ _ (rfl|rfl) (rfl|rfl) ⟨i,p,h,g⟩
  · rfl
  · exact (g (r i p h)).elim
  · exact (g (s i p h)).elim
  · rfl

/-- Under two realizable diagonal channels, a thin side must give
    two distinct singleton outputs. -/
theorem thin {P : C → Prop} (h : Bad (Link R S P) a b a b)
    (ab : a ≠ b) (px : P x) (rx : R a x) (sx : S x a)
    (sy : S y b)
    (pair : ∀ i, P i → R a i ∨ R b i → i = x ∨ i = y) :
    x ≠ y ∧ Signal R P a x ∧ Signal R P b y := by
  have no := fun j p => twoChannels h ab (x := j) p
  refine ⟨fun e => (no x px).1 ⟨rx,e.symm ▸ sy⟩,?_,?_⟩
  · intro j p g
    exact (pair j p (.inl g)).resolve_right (fun e => (no j p).1 ⟨g,e.symm ▸ sy⟩)
  · intro j p g
    exact (pair j p (.inr g)).resolve_left (fun e => (no j p).2 ⟨g,e.symm ▸ sx⟩)

/-- All colors covered from both sides give the same partition. -/
theorem partition {P : C → Prop} (h : Bad (Link R S P) a b a b)
    (ab : a ≠ b)
    (l : ∀ i, P i → R a i ∨ R b i)
    (r : ∀ i, P i → S i a ∨ S i b) :
    ∀ i, P i → (R a i ↔ S i a) ∧ (R b i ↔ S i b) ∧ ¬(R a i ∧ R b i) := by
  intro i p
  have g := twoChannels h ab p
  have li := l i p
  have ri := r i p
  grind

/-- The estimates refer to weights (number of internal edges plus one).
    The strictness conclusions require the indicated unused weights. -/
theorem costLimits (W D F G : Nat) (w : 7 ≤ W) (big : W ≤ 2*D) :
    (W ≤ 2*F+1 → D+F+1 ≤ W → False) ∧
    (W ≤ 3*F+1 → W ≤ 3*G+1 → D+F+G ≤ W → False) ∧
    (W ≤ 3*F+1 → 4*F ≤ W → False) := by omega
theorem fourThin (W l m n o : Nat) (w : 5 ≤ W)
    (a₁ : W ≤ 3*l+1) (a₂ : W ≤ 3*m+1)
    (a₃ : W ≤ 3*n+1) (a₄ : W ≤ 3*o+1)
    (all : l+m+n+o ≤ W) : False := by omega

#print axioms collapseCopy
#print axioms collapseAlone
#print axioms transfer
#print axioms swappedEnd
#print axioms thin
#print axioms partition
#print axioms costLimits
#print axioms fourThin
#print axioms closeRoot
#print axioms cutBlock
#print axioms bridgeNames
#print axioms compose
#print axioms shortJoin
#print axioms parallelCorner
#print axioms longJoin
#print axioms weightBound
#print axioms emptyJoin
#print axioms twoChannels
#print axioms binaryJoin
#print axioms duplicate
#print axioms propagate
end LECC.FullArms


