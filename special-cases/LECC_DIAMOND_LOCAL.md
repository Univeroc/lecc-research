# Diamond insertion and row certificates in Lean 4

[Graph argument](LECC_DIAMOND_TRANSFER.md) · [Replay](#replay) · [中文摘要](#zh) · [Lean source](LECC_DIAMOND_LOCAL.lean) · [42 axiom reports](verification/diamond_lean.txt)

**What is proved.** Fix the ordered slots of one diamond insertion. If the old central coefficient is zero modulo 3, every old row certificate passes to the new matrix with its replaced coordinate repeated seven times. If that coordinate carried a unit certificate, has target degree two and has a nonzero pinned coefficient $g_2$ modulo 3, then the new first connector carries a unit certificate. Both statements hold for arbitrary integer weights in the exterior expansion described below.

This file formalizes the coefficient and row arguments in §§4–5 of the [graph note](LECC_DIAMOND_TRANSFER.md), plus the final linear implication of §3. It assumes the support equations when using them. The identification of a graph's vertex stars with the exterior data, the proof of the support equations from a failed list assignment, the seed calculations and the graph induction still lie outside this formalization.

**Online scope.** A colour support uses a complete fixed list assignment.<br>
**Kernel orientations.** The coefficient calculation needs no kernel-perfect orientation.<br>
**Correspondence colouring.** The support argument uses one colour name consistently across lists, which arbitrary correspondence assignments need not provide.

## 1. Four stars

Write $d$ for the old target exponent, called `b` in Lean. It is either 1 or 2. The old stars provide powers $0\le p\le d$ and $0\le q\le2$ on the two new connectors. The four local stars use the following triples in order.

$$
(0,2,3),\quad(1,4,5),\quad(2,4,6),\quad(3,5,6).
$$

The signed expansion of each Vandermonde factor assigns powers $(0,1,2)$ in all six orders. `expanded` nests the four sums. For a target $t$ it tests all seven resulting powers simultaneously. `expand_coeff` proves over the integers that the faster successive extraction `coeff` equals this full $6^4$-term sum for **every** $t$. A negative target cannot match a term.

Let $u_{-}=0$ and $u_i$ be the indicated coordinate vector otherwise. The residue $K_{ij}$ is the local coefficient at $(d-p,2-q,2,2,2,2,2)-u_i+u_j$, reduced modulo 3. `diamond_table` checks all 15 possible triples $(d,p,q)$ and each marked column $j$. The five conclusions below are in $\mathbb F_3$, with brackets for indicators.

$$
\begin{aligned}
K_{--} &= 2[p+q=d],\\
K_{-j} &= 2[p+q=d+1],\\
K_{j-} &= 2[p+q=d-1],\\
\sum_i K_{ij} &= \lambda_j[p+q=d],\quad
\lambda=(2,2,0,0,0,0,2),\\
K_{0j} &= 2[p+q=2][j=0\ \text{or}\ p\ne 2]\qquad(d=2).
\end{aligned}
$$

The last line includes the zero values away from $p+q=2$. The table is proved by Lean's `decide +kernel` after the extraction identities are established.

## 2. Exterior data and the seven rows

Let $I$ index the untouched edges. The old indices are $I$ and a distinguished slot $f$ represented by `none`. The new indices are $I$ and the seven local edges. For each pair of exterior shifts, `Exterior I b` supplies a finite list of triples $(p,q,a)$ with integer weight $a$. Each list records the terms remaining after taking the coefficients in all untouched variables. The row shift is minus one, the column shift plus one, and `none` here means no shift on the exterior. All rows or columns inside the new block use the **same** exterior list for the same exterior shifts.

For one such list $T$ the old extractor at $k$ returns $\sum_T a[p+q=k]$. The new extractor sums $a$ times the corresponding integer coefficient of the four local stars. The definitions `old` and `after` build both matrices directly from those lists.

| Old indices | Old power $k$ | New marks | Formal result |
| --- | --- | --- | --- |
| $i,j\in I$ | $d$ | $-,-$ | `central_scale` |
| $(i,f)$ with $i\in I$ | $d+1$ | $-,j'$ | `right_scale` |
| $(f,j)$ with $j\in I$ | $d-1$ | $i',-$ | `left_scale` |
| $f,f$ | $d$ | sum over $i'$ at $j'$ | `seven_scale` |

The first three entries double modulo 3. The last sum is $\lambda_{j'}C$ for $C=A_{ff}$. In particular the central coefficient stays zero modulo 3 if it started there. The doubling result applies to any exterior list, including a list that has already been filtered by a prescribed power at some other slot. `preserve_nonzero` gives the corresponding nonvanishing result. Applying it on a graph requires identifying the same filter on the two sides of the replacement.

`Span` closes the generating rows under zero, addition, integer scaling and pointwise equality modulo 3. For row $f$, sum all seven new rows. Outside the block this produces $7\cdot2 A_{fj}\equiv 2 A_{fj}$. Inside the block it produces zero whenever $C\equiv0$. Multiplying again by 2 recovers the old row with the $f$-entry copied seven times. The same scaling works on each untouched row. `transfer` extends this argument to every element of `Span`. `unit_away` and `pair_away` specialize it to one or two untouched coordinates.

## 3. When the replaced coordinate itself carries a unit

For $d=2$, `pin` records the contribution $g_p$ with endpoint powers $(p,2-p)$. `split_central` proves the exact integer equality $C=g_0+g_1+g_2$. `row_zero` computes row 0 in the block. Its residue is $2C$ at 0 and $2(g_0+g_1)$ elsewhere.

When $C\equiv0$, subtracting the seven-row sum from row 0 gives zero outside the block and $g_2(0,1,1,1,1,1,1)$ inside. This yields `row_difference`. If $g_2\not\equiv0$, divide by $g_2$ and subtract from the transferred unit at $f$. The result is the unit at connector 0, proved as `unit_connector`.

Finally, let $S$ be the duplicate-free list of columns carrying one colour. If each row sums to zero modulo 3 on $S$, then so does every element of `Span` by `annihilate`. For $i\in S$, the unit at $i$ sums to 1. A sum of that unit and another positive unit sums to 1 or 2. This proves `unit_obstruction` and `pair_obstruction`.

<a id="replay"></a>
## 4. Replay

Use the [standalone file](LECC_DIAMOND_LOCAL.lean). With Lean 4.35.0 selected, run the following in its directory.

~~~sh
lean -DwarningAsError=true LECC_DIAMOND_LOCAL.lean
~~~

The standalone file imports only `Std`. It was checked with an empty additional import directory and a fresh output directory under Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. All 42 theorem declarations, including 12 private helpers, have corresponding `#print axioms` commands. The reported dependencies are subsets of `propext`, `Quot.sound` and `Classical.choice`. There are no proof holes, project axioms or calls to `native_decide`.

**References.** The graph construction follows A. R. Galié, [*Infinitely many cubic graphs that are 3-edge-choosable but not 3-edge-paintable*](https://doi.org/10.5281/zenodo.25488563), v3, §5. The support equation is from Z. Dvořák, [Theorem 5 in the arXiv version](https://arxiv.org/abs/2301.06571v1). The [Lean 4.35.0 tactic source](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Tactics.lean#L1459) documents the kernel decision procedure.

<a id="zh"></a>
## 中文摘要

Lean 已核验四个局部星的完整有符号展开与快速提取等价、五条模 3 系数恒等式，以及它们对任意整数权外部项的传递。旧中心系数模 3 为零时，旧行空间的每个向量都能在新矩阵中实现，被替换坐标复制七次。若该坐标原有单位证书、目标次数为 2 且固定首端幂次的贡献 $g_2$ 模 3 非零，还能得到新连接边 0 的单位证书。

颜色支持方程在文件中作为假设，Lean 验证了它与单位或同号双单位证书的矛盾。把图的星展开对应到外部项、从染色失败推出支持方程、种子验证和整条图归纳仍在形式化范围之外。这里没有给出一般 LECC 的证明。
