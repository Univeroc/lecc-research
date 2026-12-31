# Independent diamond chains on every edge of three cubic graphs

陈冯鹏宇 (Univeroc) · 1 January 2027 · Mathematical development and verification with OpenAI Codex

[Seed definitions and H1](LECC_DIAMOND_SEEDS.md#graphs) · [Local Lean proof](LECC_DIAMOND_LOCAL.md) · [Transfer program](scripts/check_diamond_transfer.py) · [All 102 witnesses](verification/diamond_transfer.txt) · [中文导读](#zh)

<a id="statement"></a>
## 1. Theorem

Take one of the three labelled simple cubic graphs $H=G_8,N_{10},G_{16}$ defined in the [seed note](LECC_DIAMOND_SEEDS.md#graphs). Assign **independently** to each edge $f$ a nonnegative integer $m_f$. Replace $f$ by a chain of $m_f$ diamonds. Call the result $H(m)$.

**Theorem.** Every assignment of three-element lists to the edges of $H(m)$ admits a proper edge colouring from the lists. Consequently

$$
|V(H(m))|=|V(H)|+4\sum_f m_f,\qquad
\chi'_\ell(H(m))=\chi'(H(m))=3 .
$$

The selected edges may meet, and all original edges may be selected. Lists on the new edges are arbitrary. The restriction is on the underlying graph. For instance, replacing all 24 edges of $G_{16}$ by one diamond each gives a 112-vertex graph covered by the theorem.

One replacement removes $f=uv$ and adds fresh vertices $x,y,a,b$ and the following edges in the indicated **local** numbering.

~~~text
index      0   1   2   3   4   5   6
edge      ux  yv  ax  bx  ay  by  ab
~~~

Repeat on the connector at $v$ to grow the chain. Length zero leaves $f$ in place. The two growth directions give the same graph up to relabelling that fixes the old vertices.

**Online scope.** We read the whole list assignment in the support equations. No online conclusion follows.<br>
**Kernel orientations.** The proof uses signed polynomial coefficients, with no kernel-perfect orientation hypothesis.<br>
**Correspondence colouring.** It identifies a colour across different lists by one indeterminate, which needs globally consistent names.

## 2. The induction and its extra requirement

Use Galié's terminology [1, §5].

- H1 means that every assignment of three-element lists on the graph is colourable.
- H2$(e,w)$ for an endpoint $w$ of $e$ means that after deleting $e$, the two other edges at $w$ may have **arbitrary two-element lists** and all other edges three-element lists. Every such assignment must be colourable. The other endpoint gives a separate assertion.

Larger lists may always be trimmed. By [1, Theorem 5.3], if H1 and both H2 assertions hold for $e$, inserting a diamond there preserves H1 and gives both H2 assertions on each new connector. Thus a chain of any prescribed length may be built on $e$.

Here is the mechanism. With the connectors coloured $\alpha,\beta$, the four sides and the central edge have conflict graph a four-spoke wheel. Lastrina and Young's wheel lemma [1, Lemma 5.1 and its proof] suffices when the hub and at least one rim vertex have three colours and the other rim vertices have at least two. Write $A,B$ for the connector lists. Call a pair good if it allows the diamond interior to be coloured. If no entire row or column of $A\times B$ is good, then every colour in $A$ occurs on both $x$-sides and every colour in $B$ on both $y$-sides, by the wheel lemma. Hence those side lists are $A,A,B,B$. For each pair the two residual pairs of colours can be ordered to avoid both cross-conflicts. A bad pair therefore forces the hub list into $(A\setminus\{\alpha\})\cup(B\setminus\{\beta\})$. A bad pair in each row and column excludes every colour of the symmetric difference from the hub. Thus the hub list is $A=B$ and the diagonal is good.

H2 at $u$ gives an exterior colouring for any prescribed $\alpha$ and some compatible $\beta$. H2 at $v$ covers every column in the same way. In the diagonal case use H1 with the common list on $e$. For H2 after deleting $ux$, if the short edges are at $u$, first colour the exterior by H2 at $u$, then $yv$, then the wheel. If the short edges are at $x$, colour the wheel first, then $yv$, then use H2 at $v$ on the exterior. Interchanging ends proves the other cases.

The [seed proof](LECC_DIAMOND_SEEDS.md) supplies H1 on the three original graphs. The difficulty with a second selected original edge $e$ is that it is generally **not a connector** of the first diamond. We will certify H2$(e,w)$ in a graph where earlier chains are already present.

<a id="support"></a>
## 3. A row certificate for H2

Fix $e,w$ and work in the graph with $e$ deleted. Write $b_i=1$ on the two remaining edges at $w$ and $b_i=2$ elsewhere. At each vertex order its incident edges, initially by seed index, and take the product of $X_j-X_i$ over pairs with $i$ earlier than $j$ there. Multiply these Vandermonde factors over all vertices to obtain $P$. Deleting $e$ removes four factors from the cubic graph, so $\deg P=\sum_i b_i$. Define, with unit vectors $u_i$,

$$
C=[X^b]P,\qquad A_{ij}=[X^{b-u_i+u_j}]P .
$$

If H2 fails, then $C=0$ and for **each** colour $c$ the binary vector $s(c)_j=\mathbf1_{\{c\in L_j\}}$ satisfies $As(c)=0$ over the integers. This is Dvořák's support equation [2, Theorem 5]. Briefly, give each true colour a separate indeterminate $Y_c$. Reduce in each $X_j$ modulo the monic polynomial with roots $Y_c$ for $c\in L_j$. The reduced polynomial vanishes on the entire grid and is zero by interpolation over the rational function field. Reductions lower total degree in $X$, so $C=0$. For the term $X^{b-u_i}$ only a single loss of one degree is possible. It comes from $X_j^{b_j+1}$ for $j\ne i$, with multiplier $\sum_{c\in L_j}Y_c$. Comparing the coefficient of $Y_c$ gives the equation, since $A_{ii}=C=0$.

It follows that H2 holds whenever the row space of $A$ modulo 3 contains a unit vector or a sum of two distinct unit vectors. Indeed choose a colour from the first indicated list. Its dot product with the row combination is 1 or 2 modulo 3. **The two signs must agree.**

## 4. How a certificate passes a replacement

Replace $f\ne e$ by a diamond. Allow $f$ to meet $e$. The old endpoint stars put the corresponding connectors in the old slot of $f$. If $b_f=1$, name that endpoint $u=w$, so the new short edge is 0. Put $d=b_f$. The seven new targets are $B=(d,2,2,2,2,2,2)$. At the four new vertices use the star orders

$$
(0,2,3),\quad (1,4,5),\quad (2,4,6),\quad (3,5,6).
$$

Let $D$ be their Vandermonde product. Denote the powers supplied by the two old endpoint stars by $p,q$ respectively, with $0\le p\le d$ and $0\le q\le2$. The first bound for $d=1$ holds because $w$ has degree two after deleting $e$. With $u_{-}=0$ define

$$
K_{ij}(p,q)=[X^{B-pu_0-qu_1-u_i+u_j}]D .
$$

A negative exponent means zero. For indices in $0,\dots,6$ the following equalities hold modulo 3, with brackets denoting indicators.

$$
\begin{aligned}
K_{--}&=2[p+q=d],\\
K_{-j}&=2[p+q=d+1],\qquad K_{i-}=2[p+q=d-1],\\
\sum_{i=0}^6 K_{ij}&=\lambda_j[p+q=d],\qquad
\lambda=(2,2,0,0,0,0,2).
\end{aligned}
$$

For $d=2$ and $q=2-p$ the additional values are $K_{00}=2$ and, for every $j\ne0$, $(K_{0j}(0,2),K_{0j}(1,1),K_{0j}(2,0))=(2,2,0)$ modulo 3.

These small identities are checked by the function `diamond_table` in the [verifier](scripts/check_diamond_transfer.py). It assigns each permutation of $(0,1,2)$ to each star, adds its powers to the seven coordinates and adds the product of the four permutation signs to the resulting coefficient. All $6^4$ terms are used. The coefficient lookups cover the 6 boundary assignments for $d=1$ and the 9 for $d=2$.

**Row transfer.** Assume $C=0$ modulo 3, and use primes for the new matrix and coefficient. Expand the old stars first. The first identity gives $C'=2C=0$. For each old row $i\ne f$ the corresponding new row is twice the old row, with its $f$-entry repeated seven times. Indeed, a column outside the block uses $K_{--}$ and a column in the block uses $K_{-j}$.

For the old row $f$, take the **sum of all seven new rows**. Outside the block this gives $7\cdot 2A_{fj}=2A_{fj}$ modulo 3, by $K_{i-}$. In the block it gives $\lambda_j C=0$, agreeing with $2A_{ff}=0$. Thus, after rescaling by the inverse of 2, every old row combination passes to the new graph with its $f$-coordinate repeated seven times. In particular, a certificate with zero $f$-coordinate survives unchanged on its support. The rows used to produce it may include $f$.

## 5. Keeping a unit vector when its edge is replaced

One additional case suffices for the last step of each schedule. Suppose $f$ is disjoint from $e$, the old row space contains the unit vector at $f$, and $C=0$ modulo 3. Orient $f$ from its smaller original endpoint. Split the central coefficient according to the exponent supplied there,

$$
C=g_0+g_1+g_2,\qquad g_p=\text{contribution with powers }(p,2-p)\text{ at the ends of }f.
$$

Assume $g_2\ne0$ modulo 3. After inserting the first diamond, the transferred unit vector is the all-ones vector on the seven new coordinates, zero elsewhere. New row 0 agrees with the sum of all seven new rows outside the block. Inside it, row 0 has entry $2C=0$ at 0 and $2(g_0+g_1)=g_2$ elsewhere by the additional values in §4. The seven-row sum vanishes there. Their difference, divided by $g_2$, therefore gives $(0,1,1,1,1,1,1)$ supported on the block. Subtracting this from the transferred vector gives a unit vector at connector 0. Further growth at connector 1 and its successors leaves this unit vector untouched by §4.

If chains have already been inserted on other edges, each $g_p$ is multiplied by 2 modulo 3 per insertion. Indeed the contraction $K_{--}$ in §4 still applies with the power in the old slot of $f$ fixed, even when the changed edge has an endpoint in common with $f$. Nonvanishing of $g_2$ is therefore preserved.

<a id="schedules"></a>
## 6. Finite seed data and conclusion

Process the original edges in the following orders, doing nothing on a length-zero request. Numbers are the zero-based lexicographic edge indices of the [seed note](LECC_DIAMOND_SEEDS.md#graphs).

~~~text
G8    11 10  9  7  4  3  0  6  5  1  8  2
N10   14 13 12 10  7  6  3  2  9  8  5  4  1 11  0
G16   23 22 21 20 19 18 17 16 10 15  4 14 13 12 11  9  8  7  6  1  3  2  5  0
~~~

For each nonfinal position $e$ and each of its two ends $w$, the seed matrix has a row certificate supported entirely on **later columns**. All earlier insertions therefore preserve that certificate by §4. For the final edge $e$, both endpoints have unit certificates on the indicated earlier edge $f$. The two triples are given in increasing order of the endpoints $w$ of $e$.

| Seed | Final $e$ | $f$ | First triple | Second triple |
| --- | ---: | ---: | --- | --- |
| $G_8$ | 2 | 8 | $(1,1,-2)$ | $(-2,1,1)$ |
| $N_{10}$ | 0 | 11 | $(-1,-1,2)$ | $(2,-1,-1)$ |
| $G_{16}$ | 0 | 5 | $(2,0,-2)$ | $(-2,0,2)$ |

For this last H2 test alone we may compute the row space by inserting all the other earlier chains before the chain on $f$. They are on distinct original edges, so the final graph and old star slots are unchanged up to relabelling. This auxiliary calculation uses only the coefficient identities, with no H1 assumption on the auxiliary intermediate graphs. If $m_f=0$ use §4 alone. Otherwise §5 produces a surviving unit vector. We now have both H2 assertions at every step where a chain is requested. Starting with H1 on the seeds, §2 gives H1 on the entire graph by induction. Identical three-element lists supply an ordinary colouring, and any cubic vertex gives the lower bound. This proves the theorem.

## 7. Reproduction and scope of the checks

Run from this directory with Python 3.10 or later.

~~~sh
python -I scripts/check_diamond_seeds.py --grid
python -I scripts/check_diamond_transfer.py --cross-check --show
~~~

[Seed output](verification/diamond_seeds.txt) · [Transfer output including the row weights](verification/diamond_transfer.txt)

For the deleted seed matrices the first algorithm uses $t=b+u_j$. The coefficient at $X^t$ of $(X_i-t_i)P$ is $A_{ij}$, since the lower-degree part cannot contribute. Finite differences on the grid $0,\ldots,t_h$ in each variable $h$ give every row of column $j$ at once. The second algorithm multiplies the signed star expansions, retaining pending powers at the boundary of the processed vertices. It also computes $g_p$ by fixing one star exponent. The verifier checks equality of the two computations for every matrix entry with `--cross-check`, including every diagonal. It pads the deleted coordinate by a zero row and column, which play no role in the witnesses. Each row combination is checked by direct multiplication against the original matrix.

| Seed | Integer entries | Unit certificates | Two-unit certificates |
| --- | ---: | ---: | ---: |
| $G_8$ | 2,904 | 24 | 0 |
| $N_{10}$ | 5,880 | 30 | 0 |
| $G_{16}$ | 25,392 | 44 | 4 |
| Total | 34,176 | 98 | 4 |

The [Lean supplement](LECC_DIAMOND_LOCAL.md) checks the four-star expansion and the transfer and unit-vector arguments for arbitrary exterior term lists. It also proves the linear obstruction given the support equations. The computations prove finite assertions about the seeds and the four new stars. The passage to unbounded lengths is the mathematical induction in §§2–6. This note makes no claim for arbitrary cubic graphs. The proof is computer-assisted and has no complete Lean formalization here.

## References

1. Andrea Riccardo Galié, [*Infinitely many cubic graphs that are 3-edge-choosable but not 3-edge-paintable*](https://doi.org/10.5281/zenodo.25488563), v3, §5. The one-diamond theorem, the wheel input and the original selected-edge chains for $G_8,N_{10}$ are from this paper.
2. Zdeněk Dvořák, [*An efficient implementation and a strengthening of Alon-Tarsi list coloring method*](https://arxiv.org/abs/2301.06571v1), Theorem 5.
3. Andrea Riccardo Galié, [*Cubic graphs on a three-rail Möbius band: a parity theorem for 1-factorizations and 3-edge-paintability*](https://doi.org/10.5281/zenodo.25488594), v3, Example 7.10. See also the [earlier 16-vertex certificate](https://github.com/Univeroc/cubic16-edge-choosability/tree/56924184feb2a6cebacc40bbaa913dfa7acf4627).

<a id="zh"></a>
## 中文导读

三张[种子图](LECC_DIAMOND_SEEDS.md#graphs)的每条原边各选任意非负整数，把该边换成这么多个串联的菱形。可以选相邻边，也可以全选。每条新旧边任给三元表，整图都有正常列表边染色，因此两个边色数都恰为三。举例说，16 点图的 24 条边各换一个菱形，就得到一张 112 点的适用图。

Galié 的单次替换定理要求整图任意三表可染，还要求删去待换边后，在其任一端把剩下两张表缩成任意二元表也能染。后者要分两端证明。它会随新连接边传下去，但仍需为下一条原边建立证据。

本文先按每个真色的出现位置写出模三线性约束。若行空间能给出一个单位向量或两个不同单位向量之和，则取第一处表中任一真色就矛盾。替换一条边时，四颗新星的系数展开表明，原来用到的那一行可以用七条新行之和模拟。旧证据的目标列只要留到后面，前面换掉相邻边也无妨。最后一条边已没有更晚的列可用，第 5 节用固定一端指数的三项分解，把已经换掉的目标列移到连接边上。

第 6 节给出全部次序和最后一步的数据。程序核验的是有限部分，任意长度靠归纳。没有证明所有三正则图的猜想。
