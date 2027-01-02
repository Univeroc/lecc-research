# 任意变量数下的截断乘积，线性因子、整除和降维

2027-01-01 · 配合 [五变量计算](LECC_U3_DIFF_PRODUCT.md) 的手证和[局部 Lean 形式化](#lean)。本稿不依赖计算即可得到第 1 至 3 节，第 4 节明确标出用到有限计算的地方。未经独立审查。

沿用任意特征零域 $K$，$k\ge 2$，令 $R_k=K[x_1,\dots,x_k]/(x_1^k,\dots,x_k^k)$，$D_i x^a=[a_i>0]x^{a-e_i}$ 在标准单项式上逐次降幂，$\Delta_k=\det(x_i^{j-1})$，$H_k$ 是所有 $D^b\Delta_k$ 的线性张成，$N=\binom k2$。

**结论。** 对 $0\ne G\in H_k$，下列各项独立成立。

1. 如果 $F$ 在 $R_k$ 中整除 $\Delta_k$，则 $FG\ne0$。特别地，任取若干不同无序变量对，其差的乘积满足该结论。
2. 如果 $L$ 是非零线性齐次式，则 $LG=0$ 当且仅当 $L$ 是 $\sum_i x_i$ 的倍数且 $G$ 是 $\Delta_k$ 的倍数。尤其非零的 $L\in H_k$ 不会发生这种情况。
3. 设 $L$ 使用 $s<k$ 个变量，$1\le r\le s(k-s)$。那么 $L^rG\ne0$。界对所有支撑大小为 $s$ 的线性式统一而言是最佳的。
4. 若已知 $s$ 变量时任意两个非零降幂空间元素的积都不为零，那么对于 $F\in H_k$ 非零且只使用 $s$ 个变量的情形，$FG$ 也非零。另有按单个变量的最高次系数降维的方法。

线性因子和整除条件都只是假设于一个因子。第 1 项无需 $F\in H_k$，第 3 项也不要求 $L^r\in H_k$。

在线检查　两份输入都作为固定的完整多项式处理。  
核定向检查　手证只用对称性、正交性和升降算子。  
DP 检查　因子之间使用的是逐个变量一致的普通乘法，未处理逐邻接任意对应。

## 1　降幂空间的两个刻画

用 $\langle\ ,\ \rangle$ 表示以标准单项式为正交归一基的双线性型。对多项式 $P=\sum_a P_ax^a$ 写

$$\mathcal R P=\sum_a P_ax^{(k-1,\dots,k-1)-a}.$$

第一，$\mathcal R\Delta_k=(-1)^N\Delta_k$，且 $\mathcal R D_i P=x_i\mathcal R P$，等式右侧在截断环中取积。因此

$$\mathcal R H_k=\Delta_k R_k.$$

若 $\Delta_k G=0$，则对所有 $Q\in R_k$ 有

$$
 0=[(x_1\cdots x_k)^{k-1}]\,G\Delta_k Q
   =\langle G,\mathcal R(\Delta_k Q)\rangle.
$$

故 $G$ 与 $H_k$ 正交。$H_k$ 有有理系数的基，基的 Gram 行列式在实数域上严格为正，因而是非零有理数。任意特征零域上此行列式仍非零，所以 $G=0$，矛盾。如果 $FT=\Delta_k$ 而 $FG=0$，也会得到 $\Delta_kG=0$。这证明第 1 项。

第二，记 $e_r$ 为初等对称多项式。则

$$H_k=\bigcap_{r=1}^{k}\ker e_r(D).$$

一边包含由 $e_r(D)\Delta_k$ 交替且次数小于 $N$ 直接得到。另一边用 $D_i$ 与乘 $x_i$ 互为转置。右侧等于理想 $(e_1,\dots,e_k)\subset R_k$ 的正交补，故维数等于 $R_k/(e_1,\dots,e_k)$ 的维数。商环中 $\prod_{j=i}^k(1-x_jt)^{-1}=\prod_{j<i}(1-x_jt)$，比较 $t^i$ 系数，得首项为 $x_i^i$ 的齐次关系。按 $x_1>\cdots>x_k$ 字典序消去这些首项，知 $0\le b_i<i$ 的单项式张成商环，维数至多 $k!$。另一方面，按反向变量字典序，$D^b\Delta_k$ 对这些 $b$ 的首项指数分别为 $(0,1,\dots,k-1)-b$，线性无关，故两空间相同。

## 2　固定若干变量时，最低次部分仍有约束

取非空变量集 $S$，$s=|S|$。按 $S$ 中变量的总次数分解 $G$，称最低非零部分为 $G_d$，这时允许外部变量次数不固定。对 $1\le r\le s$，考察 $e_r(D)G=0$ 中 $S$ 次数为 $d-r$ 的部分。由最低次定义，只有 $G_d$ 被全部 $r$ 次组内降幂时才能有贡献。因此

$$e_r(D_S)G_d=0,\qquad 1\le r\le s.$$

$d<r$ 时也因次数直接成立。逐个外部单项式提取系数得到同样方程。虽然目前组内每个变量仍允许次数到 $k-1$，但在算子多项式环中恒有

$$D_i^s-e_1(D_S)D_i^{s-1}+\cdots+(-1)^s e_s(D_S)=0\qquad(i\in S),$$

因为左边是 $\prod_{j\in S}(D_i-D_j)$。因此 $D_i^sG_d=0$，组内每个次数已经小于 $s$。由第 1 节的第二个刻画，每个外部单项式的系数都属于 $H_s$，从而

$$d\le \binom s2.$$

还会用到一个反向事实。仅在 $S$ 中取一个 $H_s$ 元素并视为 $k$ 变量多项式，它也属于 $H_k$，因为所有带外部降幂的项都为零，其余项由组内方程消掉。

## 3　单个支撑上的乘法

先在 $s$ 个变量的截断环 $K[x_i:i\in S]/(x_i^k:i\in S)$ 工作。设 $L=\sum_{i\in S}c_ix_i$ 且每个 $c_i\ne0$。缩放变量后只需考虑全部系数为 1 的情形。这一变换只用于研究整次空间上的乘法单射，不要求它保持 $H_s$。

令 $E$ 为乘 $\sum_{i\in S}x_i$，令

$$
 Yx^a=\sum_{i\in S}a_i(k-a_i)x^{a-e_i},\qquad C=s(k-1),
$$

其中 $a_i=0$ 的项略去。直接逐坐标计算，在次数 $d$ 的空间上 $YE-EY=(C-2d)I$，边界 $a_i=k-1$ 时升一次被截为零，也符合等式。因而在该空间上

$$
 YE^r=E^{r-1}\bigl(EY+r(C-2d-r+1)I\bigr).
$$

由此递推得

$$
 Y^rE^r=\prod_{\ell=1}^{r}\bigl(EY+\ell(C-2d-\ell+1)I\bigr).
$$

给实系数单项式赋正交平方范数 $\prod_{i\in S} a_i!(k-1)!/(k-1-a_i)!$，则 $Y$ 是 $E$ 的伴随，$EY$ 半正定。当 $1\le r\le C-2d$ 时，上式每个因子都正定，所以 $E^r$ 单射。矩阵有整数系数，满列秩传递到任意特征零域。由变量缩放，乘 $L^r$ 在同一范围单射。

对第 2 节中 $G_d$ 的任一非零外部系数，都有 $C-2d\ge s(k-s)$。当 $s<k$ 且 $1\le r\le s(k-s)$，立刻得到 $L^rG_d\ne0$。更高的组内次数不会抵消这一项。取 $L=\sum_{i\in S}x_i$，$G=\Delta_s\in H_k$。若 $r=s(k-s)+1$，乘积为交替多项式，其次数比 $0,\ldots,k-1$ 中最大的 $s$ 个不同指数之和还大一。交替多项式的每个非零单项式都要求各指数互异，所以截断后必为零。这同时证明第 3 项及其界的最佳性。

最后设 $s=k$ 且 $r=1$。最低总次数 $d<N$ 时仍由单射解决。$d=N$ 时只有 $G$ 为 $\Delta_k$ 的非零倍数。$\Delta_k\sum x_i=0$，因为它在截断前交替且次数超过可用最大值。反之若存在 $c_u\ne c_v$，取一个指数向量把 1 同时放在位置 $u,v$，其余位置排 $2,3,\dots,k-1$。在 $L\Delta_k$ 中此单项式的系数恰为 $\pm(c_u-c_v)$。因此恰好所有系数相等时乘积才为零。$L\in H_k$ 时系数和为零，特征零排除非零常系数向量。这证明第 2 项。

## 4　两项降维

设 $P(k)$ 表示 $H_k$ 的任意两个非零元素在 $R_k$ 相乘非零。取 $F,G\in H_k$ 都非零。

* **限定一个因子的变量数。** 若 $F$ 只使用 $S$ 中的变量，由第 2 节对每个组内齐次部分应用同样方程知 $F\in H_s$。$G$ 的最低组内次部分 $G_d$ 至少有一个非零外部系数 $B\in H_s$。若 $P(s)$ 成立，则 $FB$ 在组内按 $s$ 截断时非零，从而按 $k$ 截断也非零。因为 $F$ 不含外部变量，这个外部单项式和更高组内次数的贡献需要分开处理。若 $F$ 齐次，最低组内次直接给出结论。一般情形改对 $F$ 的最低非零齐次部分与 $B$ 使用 $P(s)$，它们的积给出不受其余项影响的最低组内次。
* **沿单个变量取最高项。** 若 $\deg_{x_i} F=a$，则 $[x_i^a]F\in H_{k-1}$。取组内为其余 $k-1$ 个变量，直接在 $e_r(D)F=0$ 中读 $x_i^a$ 的系数，带 $D_i$ 的项没有贡献。再依第 2 节的算子恒等式把其余变量次数降到 $k-1$ 以下即可。$G$ 同理，记次数为 $b$。只要 $a+b\le k-1$ 且 $P(k-1)$ 成立，那么积的 $x_i^{a+b}$ 次系数在其余变量按 $k-1$ 截断时非零，从而在原环中也非零。

把第 1 条和[五变量计算](LECC_U3_DIFF_PRODUCT.md)合用，得到不限 $k$、其中一个因子至多使用五个变量的情形。第 2 条说明首个违背 $P(k)$ 的 $k$ 若存在，则 $k\ge6$ 且每个坐标都必须满足

$$\deg_{x_i}F+\deg_{x_i}G\ \ge\ k.$$

首个违例还可取齐次，由第 1、3 节可假定两者总次数都在 $2$ 到 $N-1$ 之间，且两者都不能整除 $\Delta_k$。这些条件不排除所有剩余次数对，也没有证明图论拼接必能提供两个非零的 $H_k$ 因子。

## 5　查新与适用范围

本轮另查 [arXiv 美式拼法](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20coloring%22)、[英式拼法](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20colouring%22)、[Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20coloring)和[英式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20colouring)（修订 4728）、GitHub、Crossref，兼查 coinvariant、Vandermonde、Lefschetz、Hodge–Riemann、harmonic bases、zero divisors。Crossref 有一项返回 429。

[新无穷族预印本](https://arxiv.org/abs/2608.22895v2)讨论特定完全图及删去某些完美匹配后的图，未给出一般结论。核对 Goldbach 分仓的[条件归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/SubcubicExactConditionalEliminator.lean)、[离线接口](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean)、[单空移动](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OneHoleTransfer.lean)，另检索[广义余不变量调和基](https://arxiv.org/abs/2004.00767)、[超空间中的 Vandermonde](https://arxiv.org/abs/1906.03315)和[Sage 舒伯特多项式源码](https://github.com/sagemath/sage/blob/develop/src/sage/combinat/schubert_polynomial.py)。这些资料的导数约定和商环各有条件。第 3 节使用标准强 Lefschetz 升降算子方法，并已从头核对所需结论。没有在所查范围内找到一般 $P(k)$ 的现成证明，检索不穷尽。

<a id="lean"></a>
## 6　有理数整除分支的 Lean 核验

[完整源文件](LECC_U3_DIFF_PRODUCT_GENERAL.lean)使用 Lean 4.35.0 及同版 mathlib，系数为有理数，$k$ 任意。可在配置好该版 mathlib 的目录执行

~~~sh
lake env lean -DwarningAsError=true LECC_U3_DIFF_PRODUCT_GENERAL.lean
~~~

实测用相同版本 Lean 二进制直接读取已编译的 mathlib 依赖。14 个定理均检查公理，依赖限于 `propext`、`Classical.choice`、`Quot.sound`。

指数用 `Fin k → Fin k` 表示，乘法 `mul` 在每个输出指数上对两因子的可能指数分解求和。`down_index` 与 `down_bound` 核实降幂的取项下标和截断界。`delta` 依据系数直接定义 Vandermonde，任意两个指数相等时为零，其余取逆序对符号的积。`delta_rev` 在这个表示中验证指数反转的总符号。

核心恒等式为

$$
 (G\cdot\mathcal R P)_{(k-1,\ldots,k-1)-b}
   = \sum_x G_x (D^bP)_x.
$$

若 $G=\sum_b c_bD^bP$，且左边对每个 $b$ 都为零，按 $c_b$ 加权求和就有 $\sum_xG_x^2=0$。有理数上便得 $G=0$。这是 `generated_nonzero` 所用论证。再用截断卷积交换外面两次相乘的次序，得到 `vandermonde_divisor_nonzero`，即第 1 项的有理数版本。

此处没有把系数数组另行转换到 mathlib 的多项式商环，也没有另证行列式展开与系数定义的对应。该文件没有形式化第 2 至 4 项、五变量有限计算或一般 LECC。

### 公理检查

~~~text
'LECC.DiffProduct.down_index' depends on axioms: [propext, Quot.sound]
'LECC.DiffProduct.down_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.DiffProduct.rev_rev' depends on axioms: [propext, Quot.sound]
'LECC.DiffProduct.up_up' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.DiffProduct.up_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.DiffProduct.convolution_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.DiffProduct.pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.DiffProduct.generated_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.DiffProduct.divisor_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.DiffProduct.pairSign_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.DiffProduct.delta_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.DiffProduct.mul_delta_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.DiffProduct.vandermonde_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.DiffProduct.vandermonde_divisor_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

### LECC_U3_DIFF_PRODUCT_GENERAL.lean

~~~lean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Rational coefficient arrays in the truncated polynomial ring

An exponent is a function Fin k → Fin k. The `up` operator multiplies by one
monomial and drops overflows. The `down` operator lowers by a multi-index
without factorial weights. The two index lemmas verify its cut and its index.
The principal result is `vandermonde_divisor_nonzero`.
-/

open Finset
namespace LECC.DiffProduct
noncomputable section

variable {k : ℕ}
abbrev Exp (k : ℕ) := Fin k → Fin k
abbrev Poly (k : ℕ) := Exp k → ℚ

def rev (a : Exp k) : Exp k := fun i => Fin.rev (a i)
def sub (a b : Exp k) : Exp k :=
  fun i => ⟨(a i).val - (b i).val, (Nat.sub_le _ _).trans_lt (a i).isLt⟩

def up (F : Poly k) (b a : Exp k) : ℚ :=
  if b ≤ a then F (sub a b) else 0

/-- Coefficient of the truncated product at the output exponent a. -/
def mul (G F : Poly k) (a : Exp k) : ℚ :=
  ∑ b, G b * up F b a

def down (F : Poly k) (b x : Exp k) : ℚ :=
  if x ≤ rev b then F (rev (sub (rev b) x)) else 0

/-- A rational linear combination of all bounded lowering shifts of F. -/
def Generated (F G : Poly k) : Prop :=
  ∃ c : Poly k, ∀ x, G x = ∑ b, c b * down F b x

/-- At a surviving index, this is exactly lowering without coefficients. -/
theorem down_index (b x : Exp k) (h : x ≤ rev b) (i : Fin k) :
    ((rev (sub (rev b) x)) i).val = (b i).val + (x i).val := by
  have hi : (x i).val ≤ k - ((b i).val + 1) := by
    simpa only [rev, Fin.val_rev] using (Fin.le_def.mp (h i))
  simp only [rev, sub, Fin.val_rev]
  omega

theorem down_bound (b x : Exp k) :
    x ≤ rev b ↔ ∀ i, (b i).val + (x i).val < k := by
  simp only [Pi.le_def, rev, Fin.le_def, Fin.val_rev]
  exact forall_congr' fun i => by omega

theorem rev_rev (b : Exp k) : rev (rev b) = b := by
  funext i
  exact Fin.rev_rev (b i)

/-- Two monomial multiplications commute, including overflow. -/
theorem up_up (F : Poly k) (b x a : Exp k) :
    up (up F b) x a = up (up F x) b a := by
  have hh : x ≤ a ∧ b ≤ sub a x ↔ b ≤ a ∧ x ≤ sub a b := by
    simp only [Pi.le_def, sub, Fin.le_def]
    constructor
    · rintro ⟨u,v⟩
      exact ⟨fun i => by specialize u i; specialize v i; omega,
             fun i => by specialize u i; specialize v i; omega⟩
    · rintro ⟨u,v⟩
      exact ⟨fun i => by specialize u i; specialize v i; omega,
             fun i => by specialize u i; specialize v i; omega⟩
  have hs : sub (sub a x) b = sub (sub a b) x := by
    funext i
    apply Fin.ext
    simp only [sub, Nat.sub_sub, Nat.add_comm (x i).val (b i).val]
  simp only [up, ← ite_and, hh, hs]

theorem up_mul (G F : Poly k) (x a : Exp k) :
    up (mul G F) x a = ∑ b, G b * up (up F b) x a := by
  by_cases hx : x ≤ a
  · simp only [up, hx, ite_true, mul]
  · simp only [up, hx, ite_false, mul_zero, sum_const_zero]

theorem convolution_swap (G Q F : Poly k) : mul G (mul Q F) = mul Q (mul G F) := by
  funext a
  change (∑ b, G b * up (mul Q F) b a) = ∑ x, Q x * up (mul G F) x a
  simp only [up_mul, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro b _
  rw [up_up, mul_left_comm]

def reflection (F : Poly k) : Poly k := fun b => F (rev b)

theorem pairing (G F : Poly k) (b : Exp k) :
    mul G (reflection F) (rev b) = ∑ x, G x * down F b x := by
  simp only [mul, up, reflection, down]

theorem generated_nonzero (F G : Poly k) (hg : Generated F G) (hn : G ≠ 0) :
    mul G (reflection F) ≠ 0 := by
  intro hzero
  have hpair (b : Exp k) : ∑ x, G x * down F b x = 0 := by
    rw [← pairing, hzero]
    rfl
  obtain ⟨c, hc⟩ := hg
  have hsq : ∑ x, G x * G x = 0 := by
    calc
      _ = ∑ x, G x * (∑ b, c b * down F b x) := by
        apply sum_congr rfl
        intro x _
        rw [← hc]
      _ = ∑ b, c b * (∑ x, G x * down F b x) := by
        simp only [Finset.mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro x _
        exact mul_left_comm _ _ _
      _ = 0 := by simp only [hpair, mul_zero, sum_const_zero]
  apply hn
  funext x
  have hz := (sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ (univ : Finset (Exp k))) => mul_self_nonneg (G i))).mp hsq x (mem_univ _)
  exact mul_self_eq_zero.mp hz

theorem divisor_nonzero (P G F Q : Poly k) (hg : Generated P G) (hn : G ≠ 0)
    (hd : reflection P = mul Q F) : mul G F ≠ 0 := by
  intro hzero
  apply generated_nonzero P G hg hn
  rw [hd, convolution_swap, hzero]
  funext a
  simp [mul, up]

/-! The Vandermonde has coefficient zero at any repeated exponent.
At permutations, the product of pair signs is the permutation sign. -/

def pairSign (a b : Fin k) : ℚ :=
  if a = b then 0 else if a < b then 1 else -1

def pairs (k : ℕ) : Finset (Fin k × Fin k) :=
  univ.filter fun p => p.1 < p.2

def delta (k : ℕ) : Poly k := fun a =>
  ∏ p ∈ pairs k, pairSign (a p.1) (a p.2)

theorem pairSign_rev (a b : Fin k) :
    pairSign (Fin.rev a) (Fin.rev b) = (-1 : ℚ) * pairSign a b := by
  rcases lt_trichotomy a b with h | h | h
  · simp [pairSign, Fin.rev_lt_rev, h.ne, h, h.not_gt]
  · subst b
    simp [pairSign]
  · simp [pairSign, Fin.rev_lt_rev, h.ne', h, h.not_gt]

theorem delta_rev (a : Exp k) :
    reflection (delta k) a = (-1 : ℚ) ^ (pairs k).card * delta k a := by
  simp only [reflection, rev, delta, pairSign_rev, prod_mul_distrib, prod_const]

theorem mul_delta_rev (G : Poly k) (a : Exp k) :
    mul G (reflection (delta k)) a = (-1 : ℚ) ^ (pairs k).card * mul G (delta k) a := by
  simp only [mul, up, delta_rev, Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases h : b ≤ a
  · simp only [h, ite_true, mul_left_comm (G b)]
  · simp [h]

theorem vandermonde_nonzero (G : Poly k) (hg : Generated (delta k) G) (hn : G ≠ 0) :
    mul G (delta k) ≠ 0 := by
  intro hzero
  apply generated_nonzero (delta k) G hg hn
  funext a
  rw [mul_delta_rev, hzero]
  exact mul_zero _

theorem vandermonde_divisor_nonzero (G F Q : Poly k)
    (hg : Generated (delta k) G) (hn : G ≠ 0) (hd : delta k = mul Q F) :
    mul G F ≠ 0 := by
  intro hzero
  apply vandermonde_nonzero G hg hn
  rw [hd, convolution_swap, hzero]
  funext a
  simp [mul, up]

#print axioms down_index
#print axioms down_bound
#print axioms rev_rev
#print axioms up_up
#print axioms up_mul
#print axioms convolution_swap
#print axioms pairing
#print axioms generated_nonzero
#print axioms divisor_nonzero
#print axioms pairSign_rev
#print axioms delta_rev
#print axioms mul_delta_rev
#print axioms vandermonde_nonzero
#print axioms vandermonde_divisor_nonzero

end
end LECC.DiffProduct
~~~
