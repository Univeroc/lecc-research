import GeneralListEdgeColoringSpec

/-! # The eight by eight branch when the central edge has colour zero -/
namespace LECC.Hole.Barrier


set_option maxHeartbeats 1200000
/-- A through R are the eighteen successive edges of the branch.
The centre edge meets L and M. Omit at most one terminal constraint. -/
private theorem stopped (a b c d e f g h i j k l m n o p q r t : ℕ)
    (la : a = 0 ∨ a = 1 ∨ a = 2)
    (lb : b = 0 ∨ b = 1 ∨ b = 2)
    (lc : c = 0 ∨ c = 1 ∨ c = 2)
    (ld : d = 0 ∨ d = 1 ∨ d = 3)
    (le : e = 0 ∨ e = 1 ∨ e = 3)
    (lf : f = 0 ∨ f = 1 ∨ f = 3)
    (lg : g = 0 ∨ g = 1 ∨ g = 3)
    (lh : h = 0 ∨ h = 1 ∨ h = 3)
    (li : i = 0 ∨ i = 1 ∨ i = 3)
    (lj : j = 0 ∨ j = 1 ∨ j = 3)
    (lk : k = 0 ∨ k = 1 ∨ k = 2)
    (ll : l = 0 ∨ l = 1 ∨ l = 2)
    (lm : m = 0 ∨ m = 1 ∨ m = 2)
    (ln : n = 0 ∨ n = 1 ∨ n = 2)
    (lo : o = 0 ∨ o = 2 ∨ o = 3)
    (lp : p = 0 ∨ p = 2 ∨ p = 3)
    (lq : q = 0 ∨ q = 2 ∨ q = 3)
    (lr : r = 0 ∨ r = 2 ∨ r = 3)
    (hab : a ≠ b)
    (hac : a ≠ c)
    (hbc : b ≠ c)
    (hde : d ≠ e)
    (hdf : d ≠ f)
    (hef : e ≠ f)
    (hgh : g ≠ h)
    (zg2 : g ≠ 1 ∨ t = 2)
    (zh2 : h ≠ 1 ∨ t = 2)
    (hij : i ≠ j)
    (zi3 : i ≠ 3 ∨ t = 3)
    (zj3 : j ≠ 3 ∨ t = 3)
    (hkl : k ≠ l)
    (zk4 : k ≠ 2 ∨ t = 4)
    (zl4 : l ≠ 2 ∨ t = 4)
    (hmn : m ≠ n)
    (zm5 : m ≠ 1 ∨ t = 5)
    (zn5 : n ≠ 1 ∨ t = 5)
    (hop : o ≠ p)
    (zo6 : o ≠ 2 ∨ t = 6)
    (zp6 : p ≠ 2 ∨ t = 6)
    (hqr : q ≠ r)
    (zq7 : q ≠ 3 ∨ t = 7)
    (zr7 : r ≠ 3 ∨ t = 7)
    (hag : a ≠ g)
    (za8 : a ≠ 1 ∨ t = 8)
    (zg8 : g ≠ 1 ∨ t = 8)
    (hdh : d ≠ h)
    (hdi : d ≠ i)
    (hhi : h ≠ i)
    (hbk : b ≠ k)
    (zb10 : b ≠ 2 ∨ t = 10)
    (zk10 : k ≠ 2 ∨ t = 10)
    (hlm : l ≠ m)
    (hl0 : l ≠ 0)
    (hm0 : m ≠ 0)
    (hen : e ≠ n)
    (ze12 : e ≠ 1 ∨ t = 12)
    (zn12 : n ≠ 1 ∨ t = 12)
    (hfo : f ≠ o)
    (_zf13 : f ≠ 2 ∨ t = 13)
    (zo13 : o ≠ 2 ∨ t = 13)
    (hcp : c ≠ p)
    (hcq : c ≠ q)
    (hpq : p ≠ q)
    (hjr : j ≠ r)
    (zj15 : j ≠ 3 ∨ t = 15)
    (zr15 : r ≠ 3 ∨ t = 15) : False := by
  grind
#print axioms stopped

/-- Internal positions are numbered 1 through 18. Each free terminal may
be blank or use an arbitrary new colour. Labels 0..15 are vertex labels. -/
structure Fill (x : ℕ → ℕ) (free : ℕ → Prop) : Prop where
  la : x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2
  lb : x 2 = 0 ∨ x 2 = 1 ∨ x 2 = 2
  lc : x 3 = 0 ∨ x 3 = 1 ∨ x 3 = 2
  ld : x 4 = 0 ∨ x 4 = 1 ∨ x 4 = 3
  le : x 5 = 0 ∨ x 5 = 1 ∨ x 5 = 3
  lf : x 6 = 0 ∨ x 6 = 1 ∨ x 6 = 3
  lg : x 7 = 0 ∨ x 7 = 1 ∨ x 7 = 3
  lh : x 8 = 0 ∨ x 8 = 1 ∨ x 8 = 3
  li : x 9 = 0 ∨ x 9 = 1 ∨ x 9 = 3
  lj : x 10 = 0 ∨ x 10 = 1 ∨ x 10 = 3
  lk : x 11 = 0 ∨ x 11 = 1 ∨ x 11 = 2
  ll : x 12 = 0 ∨ x 12 = 1 ∨ x 12 = 2
  lm : x 13 = 0 ∨ x 13 = 1 ∨ x 13 = 2
  ln : x 14 = 0 ∨ x 14 = 1 ∨ x 14 = 2
  lo : x 15 = 0 ∨ x 15 = 2 ∨ x 15 = 3
  lp : x 16 = 0 ∨ x 16 = 2 ∨ x 16 = 3
  lq : x 17 = 0 ∨ x 17 = 2 ∨ x 17 = 3
  lr : x 18 = 0 ∨ x 18 = 2 ∨ x 18 = 3
  hab : x 1 ≠ x 2
  hac : x 1 ≠ x 3
  hbc : x 2 ≠ x 3
  hde : x 4 ≠ x 5
  hdf : x 4 ≠ x 6
  hef : x 5 ≠ x 6
  hgh : x 7 ≠ x 8
  zg2 : x 7 ≠ 1 ∨ free 2
  zh2 : x 8 ≠ 1 ∨ free 2
  hij : x 9 ≠ x 10
  zi3 : x 9 ≠ 3 ∨ free 3
  zj3 : x 10 ≠ 3 ∨ free 3
  hkl : x 11 ≠ x 12
  zk4 : x 11 ≠ 2 ∨ free 4
  zl4 : x 12 ≠ 2 ∨ free 4
  hmn : x 13 ≠ x 14
  zm5 : x 13 ≠ 1 ∨ free 5
  zn5 : x 14 ≠ 1 ∨ free 5
  hop : x 15 ≠ x 16
  zo6 : x 15 ≠ 2 ∨ free 6
  zp6 : x 16 ≠ 2 ∨ free 6
  hqr : x 17 ≠ x 18
  zq7 : x 17 ≠ 3 ∨ free 7
  zr7 : x 18 ≠ 3 ∨ free 7
  hag : x 1 ≠ x 7
  za8 : x 1 ≠ 1 ∨ free 8
  zg8 : x 7 ≠ 1 ∨ free 8
  hdh : x 4 ≠ x 8
  hdi : x 4 ≠ x 9
  hhi : x 8 ≠ x 9
  hbk : x 2 ≠ x 11
  zb10 : x 2 ≠ 2 ∨ free 10
  zk10 : x 11 ≠ 2 ∨ free 10
  hlm : x 12 ≠ x 13
  hl0 : x 12 ≠ 0
  hm0 : x 13 ≠ 0
  hen : x 5 ≠ x 14
  ze12 : x 5 ≠ 1 ∨ free 12
  zn12 : x 14 ≠ 1 ∨ free 12
  hfo : x 6 ≠ x 15
  zf13 : x 6 ≠ 2 ∨ free 13
  zo13 : x 15 ≠ 2 ∨ free 13
  hcp : x 3 ≠ x 16
  hcq : x 3 ≠ x 17
  hpq : x 16 ≠ x 17
  hjr : x 10 ≠ x 18
  zj15 : x 10 ≠ 3 ∨ free 15
  zr15 : x 18 ≠ 3 ∨ free 15

theorem two {x : ℕ → ℕ} {free : ℕ → Prop} (H : Fill x free) :
    ∃ i j, free i ∧ free j ∧ i ≠ j := by
  by_contra no
  obtain ⟨t,ht⟩ : ∃ t, ∀ v, free v → t = v := by
    by_cases h : ∃ v, free v
    · obtain ⟨v,hv⟩ := h
      exact ⟨v,fun w hw => Classical.byContradiction (fun ne => no ⟨v,w,hv,hw,ne⟩)⟩
    exact ⟨0,fun w hw => (h ⟨w,hw⟩).elim⟩
  exact stopped
    (x 1) (x 2) (x 3) (x 4)
    (x 5) (x 6) (x 7) (x 8)
    (x 9) (x 10) (x 11) (x 12)
    (x 13) (x 14) (x 15) (x 16)
    (x 17) (x 18) t H.la
    H.lb H.lc H.ld H.le
    H.lf H.lg H.lh H.li
    H.lj H.lk H.ll H.lm
    H.ln H.lo H.lp H.lq
    H.lr H.hab H.hac H.hbc
    H.hde H.hdf H.hef H.hgh
    (H.zg2.imp_right (ht 2)) (H.zh2.imp_right (ht 2)) H.hij (H.zi3.imp_right (ht 3))
    (H.zj3.imp_right (ht 3)) H.hkl (H.zk4.imp_right (ht 4)) (H.zl4.imp_right (ht 4))
    H.hmn (H.zm5.imp_right (ht 5)) (H.zn5.imp_right (ht 5)) H.hop
    (H.zo6.imp_right (ht 6)) (H.zp6.imp_right (ht 6)) H.hqr (H.zq7.imp_right (ht 7))
    (H.zr7.imp_right (ht 7)) H.hag (H.za8.imp_right (ht 8)) (H.zg8.imp_right (ht 8))
    H.hdh H.hdi H.hhi H.hbk
    (H.zb10.imp_right (ht 10)) (H.zk10.imp_right (ht 10)) H.hlm H.hl0
    H.hm0 H.hen (H.ze12.imp_right (ht 12)) (H.zn12.imp_right (ht 12))
    H.hfo (H.zf13.imp_right (ht 13)) (H.zo13.imp_right (ht 13)) H.hcp
    H.hcq H.hpq H.hjr (H.zj15.imp_right (ht 15))
    (H.zr15.imp_right (ht 15))

#print axioms two
end LECC.Hole.Barrier
