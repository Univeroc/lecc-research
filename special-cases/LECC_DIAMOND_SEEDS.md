# Static three-edge-choosability of the three diamond-chain seeds

[Standalone Python verifier](scripts/check_diamond_seeds.py) · [Finite calculation](#counts) · [Reproduction](#replay) · [中文摘要](#zh)

**Theorem (H1).** For each of the three simple cubic graphs $G_8,N_{10},G_{16}$ specified below, every assignment of a set of three colours to each edge admits a proper edge colouring from those lists. In particular, $\chi'_\ell=\chi'=3$ on each seed.

The proof checks just the supports of colours on one chosen edge. After a linear test and a connectedness restriction, the three graphs require 32, 145 and 1,075 supports respectively. In each graph all but two supports have a matching certificate. The same argument resolves the last two. The verifier reconstructs all certificates from the graph descriptions, using exact integers and the Python standard library. It needs no external program, coefficient table or bound on the palette.

This is a computer-assisted proof of the seed condition H1. The edge-deletion condition H2 and the passage to longer diamond chains are proved in the [transfer note](LECC_DIAMOND_TRANSFER.md).

**Online scope.** We use the full static lists to determine each colour's support.<br>
**Kernel orientations.** The proof uses polynomial coefficients and assumes no kernel-perfect orientation.<br>
**Correspondence colouring.** A colour has one name across all incident lists. The argument requires those equalities to be consistent.

<a id="graphs"></a>
## 1. Graphs and edge numbering

Number the edges $e_0,e_1,\ldots$ lexicographically, smaller endpoint first. Each two-digit entry in the first two lines gives the endpoints of an edge. For the last line, number the triples from 0 to 15 and join two indices when the triples share exactly two symbols.

~~~text
G8   01 02 03 12 14 25 36 37 46 47 56 57
N10  01 02 03 12 14 25 34 36 47 58 59 68 69 78 79
G16  102 207 324 824 548 568 163 016 213 537 435 637 605 507 678 728
~~~

The first two graphs are the seeds in Galié [1]. The last is the dual in Galié [2, Example 7.10]. The chosen edges are $e_6=(3,6)$ in $G_8$, $e_{11}=(6,8)$ in $N_{10}$ and $e_6=(2,8)$ in $G_{16}$.

## 2. Two polynomial facts

For a subset $F$ of the edges, let

$$
P_F(X)=\prod_{\substack{i<j,\ e_i,e_j\in F\\ e_i\cap e_j\ne\emptyset}}(X_j-X_i).
$$

An assignment of values to the edges of $F$ gives a nonzero value of $P_F$ precisely when it is proper. Let $E$ be the full edge set, $m=|E|$, $b=(2,\ldots,2)$ and $u_i$ the $i$th unit vector. Every edge has four distinct neighbours, so $\deg P_E=2m$.

**Grid test [3].** Suppose a polynomial over a field has total degree at most $\sum_i t_i$ and a nonzero coefficient at $X^t$. Then it takes a nonzero value on any product of sets with at least $t_i+1$ distinct elements in coordinate $i$. To see this, restrict each set to $t_i+1$ elements and reduce modulo its monic vanishing polynomial in that variable. Every changed monomial loses total degree, so the specified coefficient survives. A reduced polynomial vanishing on the whole product is zero by successive univariate interpolation.

**Support equation [4, Theorem 5].** Suppose an assignment $L$ of three-element lists has no proper colouring. For each colour $c$ set $S_c=\{i:c\in L(e_i)\}$, and define the integer matrix

$$
A_{ij}=[X^{b-u_i+u_j}]P_E.
$$

Then $A\mathbf 1_{S_c}=0$ for every colour $c$.

Here is the derivation. Represent every colour by its own indeterminate $Y_c$ in the rational function field over $\mathbb Q$. Reduce $P_E$ in each variable modulo $\prod_{c\in L(e_j)}(X_j-Y_c)$. The remainder vanishes on the whole grid and hence is zero. Thus $A_{ii}=[X^b]P_E=0$, since reductions strictly lower degree in $X$. To contribute to $X^{b-u_i}$, a monomial of $P_E$ must lose exactly one degree. This is possible only by replacing a third power $X_j^3$ with $(\sum_{c\in L(e_j)}Y_c)X_j^2$ for $j\ne i$. The coefficient of $Y_c$ in that equation is $\sum_{j\in S_c}A_{ij}$, as claimed.

## 3. Why one chosen edge suffices

Replace each colour by distinct private names for the connected components of its support in the line graph. At a given edge each original colour still appears at most once. A proper colouring with the private names would give one with the old names, since two incident edges carrying the same original colour would have belonged to the same component. Thus an uncolourable assignment, if one exists, can be taken to have connected supports.

Fix the chosen edge in Section 1. A **candidate** is a subset $S$ of edge indices containing that index with $A\mathbf 1_S=0$. All three colours on the chosen edge have connected candidate supports. Different colours may have identical supports.

**One colour.** For a connected candidate $S$ of size at least six, the calculation finds a matching $M\subseteq S$ such that $3|M|=|S|$ and

$$
[X^t]P_{E\setminus M}\ne 0,\qquad
t_i=2-\mathbf 1_{i\in S}\quad(e_i\notin M).
$$

We identify a set of indices with the corresponding edges. If $S=S_c$, colour all of $M$ with $c$ and delete $c$ from every remaining list. Each remaining list has exactly $t_i+1$ entries. Each removed edge takes away four conflict pairs and the removed edges form a matching. Consequently

$$
\deg P_{E\setminus M}=2m-4|M|
=2m-|M|-|S|
=\sum_{e_i\notin M}t_i.
$$

The grid test completes a proper colouring. Thus no such $S$ is the support of a colour in the assumed uncolourable assignment.

**Two colours on the same star.** The only remaining candidates are the two endpoint stars of the chosen edge. Two of the three distinct colours on the chosen edge must therefore have the same star $T$ as their support. Give these two colours, one each, to the first two edges $B$ of $T$ in index order. Delete both colours from the remaining lists. Only the third star edge loses colours and its list now has size one. In all six cases $e_0\notin T$.

For $F=E\setminus B$ take exponent zero on the third star edge, one on $e_0$ and two on every other remaining edge. The two removed edges are adjacent, so they remove $4+4-1=7$ conflict pairs. The exponent sum is $2(m-2)-2-1=2m-7$. The six nonzero coefficients in Section 4 give a proper completion by the grid test. This is the final contradiction. Identical three-element lists now give ordinary three-edge-colourability, and the edges at a cubic vertex require at least three colours. This proves the theorem.

<a id="counts"></a>
## 4. Finite calculation

The unfiltered counts include disconnected candidates. Each single-colour certificate is counted by the support it verifies.

| Graph | Candidates through the chosen edge | Connected | Single-colour certificates | Remaining stars |
|---|---:|---:|---:|---:|
| $G_8$ | 38 | 32 | 30 | 2 |
| $N_{10}$ | 229 | 145 | 143 | 2 |
| $G_{16}$ | 1,858 | 1,075 | 1,073 | 2 |

Connected candidates by support size are as follows.

| Graph | 3 | 6 | 9 | 12 | 15 | 18 | 21 | 24 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $G_8$ | 2 | 17 | 12 | 1 | 0 | 0 | 0 | 0 |
| $N_{10}$ | 2 | 27 | 83 | 32 | 1 | 0 | 0 | 0 |
| $G_{16}$ | 2 | 16 | 102 | 378 | 410 | 146 | 20 | 1 |

The repeated-star certificates use the edge indices from Section 1. The sign convention is $X_j-X_i$ for $i<j$ throughout.

| Graph | Centre | Removed edge indices | Third star edge | Coefficient |
|---|---:|---|---:|---:|
| $G_8$ | 3 | 2, 6 | 7 | −1 |
| $G_8$ | 6 | 6, 8 | 10 | 2 |
| $N_{10}$ | 6 | 7, 11 | 12 | −1 |
| $N_{10}$ | 8 | 9, 11 | 13 | 1 |
| $G_{16}$ | 2 | 5, 6 | 7 | −2 |
| $G_{16}$ | 8 | 2, 6 | 15 | −2 |

**Exhaustion.** The verifier computes all $12^2+15^2+24^2=945$ entries of the three matrices. It splits each matrix into two groups of columns and forms every subset sum in each group by adding or skipping each column. A binary null vector is exactly a pair of subsets with opposite sums. The table retains every subset, including ties. No half contains more than 12 columns. The verifier keeps the pairs containing the chosen edge and checks connectedness by repeatedly adding edges meeting a reached endpoint.

For each connected candidate other than a three-edge star, the verifier tries matchings of the required size by including or skipping the first available edge. Inclusion removes all incident edges from further consideration. It checks the matching and coefficient explicitly, failing if no witness is found. It checks the exceptional set against the two actual endpoint stars and computes both repeated-star coefficients.

**Integer coefficients.** In a simple graph every conflict pair belongs to exactly one vertex star. At a vertex with $d$ remaining incident edges, ordered by index, the corresponding Vandermonde determinant has one term for each permutation of $0,\ldots,d-1$, weighted by its sign. During a traversal of the vertices the verifier subtracts the powers contributed at each star. After the first endpoint, a remaining power must be in $\{0,1,2\}$ because the other star has size at most three. After the second endpoint it must be zero. Summing signed contributions with these tests gives the coefficient by determinant expansion.

**Second calculation.** The optional `--grid` check recomputes every coefficient directly from the conflict pairs by finite differences. When $\sum t_i=\deg P_F$, the identity used is

$$
\left(\prod_i t_i!\right)[X^t]P_F
=\sum_{0\le a_i\le t_i}
P_F(a)\prod_i(-1)^{t_i-a_i}\binom{t_i}{a_i}.
$$

Indeed, the order-$t_i$ difference annihilates powers below $t_i$ and sends the power $t_i$ to $t_i!$. By total degree, the target is the only monomial for which no coordinate is below its target. Assignments with equal values on incident edges have zero weight and can be skipped. These are two coefficient algorithms in the same verifier. They share the support and matching enumeration.

<a id="replay"></a>
## 5. Reproduction

From the directory containing this note, run the [verifier](scripts/check_diamond_seeds.py) with Python 3.10 or later. It reads no input files. If using this note alone, save the [embedded source](#standalone) as `scripts/check_diamond_seeds.py`.

~~~sh
python -I scripts/check_diamond_seeds.py
python -I scripts/check_diamond_seeds.py --grid
python -I scripts/check_diamond_seeds.py --rows
~~~

The default output is

~~~text
G8 pivot (3, 6) supports 38 connected 32 matchings 30 repeated (-1, 2)
N10 pivot (6, 8) supports 229 connected 145 matchings 143 repeated (-1, 1)
G16 pivot (2, 8) supports 1858 connected 1075 matchings 1073 repeated (-2, -2)
PASS
~~~

`--rows` prints all 1,246 single-colour witnesses as index tuples with signed coefficients. `--grid` compares both coefficient calculations on 205, 700 and 5,771 calls respectively, including rejected matchings. Both options can be used together.

## 6. Earlier results and sources

The static assertion for $G_8$ also appears in [Tanaka's Lean source](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean). Galié [1, Proposition 5.4(a)] reports a computation for $N_{10}$ using 7,324 connected classes through edge $01$. The proof here uses a different edge and filters by the support equation. It does not invoke that computation. For $G_{16}$ this note adapts the [earlier project certificate](https://github.com/Univeroc/cubic16-edge-choosability/tree/56924184feb2a6cebacc40bbaa913dfa7acf4627) to connected supports. All 1,073 single-colour witnesses for this graph agree with the corresponding rows of that certificate. The old CSV is unnecessary for replay.

1. A. R. Galié, [*Infinitely many cubic graphs that are 3-edge-choosable but not 3-edge-paintable*](https://doi.org/10.5281/zenodo.25488563), preprint v3, Section 5.
2. A. R. Galié, [*Cubic graphs on a three-rail Möbius band: a parity theorem for 1-factorizations and 3-edge-paintability*](https://doi.org/10.5281/zenodo.25488594), preprint v3, Example 7.10.
3. N. Alon, [*Combinatorial Nullstellensatz*](https://doi.org/10.1017/S0963548398003411), Combinatorics, Probability and Computing 8 (1999), 7–29.
4. Z. Dvořák, [*A Strengthening and an Efficient Implementation of Alon-Tarsi List Coloring Method*](https://doi.org/10.37236/12058), Electronic Journal of Combinatorics 31 (2024). The numbering follows [arXiv:2301.06571v1](https://arxiv.org/abs/2301.06571v1).

<a id="zh"></a>
## 中文摘要

三张种子图 $G_8,N_{10},G_{16}$ 的任意静态三元边表均可染。证明先把每个颜色按支撑的连通分量拆名，再用 Dvořák 的支撑方程筛选固定边上的三个颜色。三图分别剩 32、145、1,075 个连通候选。除各自的两端星外，其余候选均能先染一份匹配，再用非零整系数补完。三个颜色只有两种星可选，其中两个必然重复，六个直接计算的非零系数排除这种情况。

[自足脚本](scripts/check_diamond_seeds.py) 仅用 Python 标准库，`--rows` 输出全部 1,246 份单色匹配证书，`--grid` 用有限差分复核全部 6,676 次系数计算。此处证明种子条件 H1。[任意原边的菱形链替换](LECC_DIAMOND_TRANSFER.md)另用 H2 和接回论证。一般静态列表边染色猜想仍待证。


<a id="standalone"></a>
## Standalone source

<details>
<summary>Expand the complete Python verifier</summary>

~~~python
"""Exact H1 certificates for G8, N10 and G16. Python 3.10+, standard library."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial, prod
import sys


def check(ok, message):
    if not ok:
        raise ValueError(message)


# A Vandermonde determinant on a star of size d has d! signed terms.
TERMS = [[(p, (-1) ** sum(a > b for a, b in combinations(p, 2)))
          for p in permutations(range(d))] for d in range(4)]


def supports(matrix, pivot):
    """All binary kernel vectors containing pivot, found by subset sums."""
    m = len(matrix)
    cut = m // 2

    def sums(indices):
        states = [((), (0,) * m)]
        for i in indices:
            states += [(s + (i,), tuple(x + row[i] for x, row in zip(t, matrix)))
                       for s, t in states]
        return states

    left = defaultdict(list)
    for s, t in sums(range(cut)):
        left[t].append(s)
    for s, t in sums(range(cut, m)):
        for r in left.get(tuple(-x for x in t), ()):
            if pivot in r or pivot in s:
                yield r + s


def grid(edges, drop, t):
    """Optional independent coefficient check by finite differences."""
    adj = {i: [] for i in range(len(edges)) if i not in drop}
    for i, j in combinations(adj, 2):
        if set(edges[i]).intersection(edges[j]):
            adj[i].append(j)
            adj[j].append(i)
    check(2 * sum(t[i] for i in adj) == sum(map(len, adj.values())), "grid degree")
    choices = {i: set(range(t[i] + 1)) for i in adj}
    assigned = {}

    def visit():
        if not choices:
            return 1
        i = min(choices, key=lambda j: len(choices[j]))
        values = choices.pop(i)
        total = 0
        for x in values:
            assigned[i] = x
            weight = (-1) ** (t[i] - x) * comb(t[i], x)
            changed = []
            for j in adj[i]:
                if j in assigned:
                    weight *= x - assigned[j] if i > j else assigned[j] - x
                elif x in choices[j]:
                    choices[j].remove(x)
                    changed.append(j)
            total += weight * visit()
            for j in changed:
                choices[j].add(x)
            del assigned[i]
        choices[i] = values
        return total

    total = visit()
    denominator = prod(factorial(t[i]) for i in adj)
    check(total % denominator == 0, "nonintegral coefficient")
    return total // denominator


def prove(name, edges, pivot, order, expected, profile, repeated):
    I = range(len(edges))
    n = len(order)
    check(sorted(order) == list(range(n)), "vertex order")
    check(edges == sorted(set(edges)) and all(0 <= a < b < n for a, b in edges),
          "not a sorted simple graph")
    stars = [tuple(i for i in I if v in edges[i]) for v in range(n)]
    check(all(len(s) == 3 for s in stars), "not cubic")
    last = [max(order.index(a), order.index(b)) for a, b in edges]

    checked = 0

    def coeff(drop, powers):
        nonlocal checked
        inc = [tuple(i for i in stars[v] if i not in drop) for v in order]
        target = tuple(0 if i in drop else powers[i] for i in I)
        check(sum(target) == sum(len(s) * (len(s) - 1) // 2 for s in inc),
              "degree mismatch")

        @cache
        def visit(j, rem):
            if j == n:
                return int(not any(rem))
            total = 0
            for p, sign in TERMS[len(inc[j])]:
                r = list(rem)
                for i, d in zip(inc[j], p):
                    r[i] -= d
                    if not 0 <= r[i] <= 2 or (last[i] == j and r[i]):
                        break
                else:
                    total += sign * visit(j + 1, tuple(r))
            return total

        value = visit(0, target)
        visit.cache_clear()
        if "--grid" in sys.argv:
            check(grid(edges, drop, powers) == value, "grid disagreement")
            checked += 1
        return value

    def connected(s):
        reached = {pivot}
        while True:
            seen = {v for i in reached for v in edges[i]}
            more = {i for i in s if any(v in seen for v in edges[i])}
            if more == reached:
                return reached == set(s)
            reached = more

    def matching(s, need):
        if need == 0:
            yield ()
        elif len(s) >= need:
            i, rest = s[0], s[1:]
            disjoint = tuple(j for j in rest if set(edges[i]).isdisjoint(edges[j]))
            for tail in matching(disjoint, need - 1):
                yield (i,) + tail
            yield from matching(rest, need)

    matrix = [[coeff((), [2 - (e == i) + (e == j) for e in I])
               for j in I] for i in I]
    check(all(matrix[i][i] == 0 for i in I), "central coefficient")
    through = list(supports(matrix, pivot))
    check(len(through) == len(set(through)) == expected, "support count")
    live = [s for s in through if connected(s)]
    check(Counter(map(len, live)) == profile, "connected support counts")
    exceptional = set()
    for s in live:
        if len(s) == 3:
            exceptional.add(s)
            continue
        check(len(s) % 3 == 0, "unexpected support size")
        powers = [2 - (i in s) for i in I]
        for take in matching(s, len(s) // 3):
            check(set(take) <= set(s) and len(take) * 3 == len(s) and
                  len({v for i in take for v in edges[i]}) == 2 * len(take),
                  "not a matching of the required size")
            val = coeff(take, powers)
            if val:
                if "--rows" in sys.argv:
                    print(name, "support", s, "matching", take, "coefficient", val)
                break
        else:
            raise ValueError((name, "no witness", s))

    check(exceptional == {stars[v] for v in edges[pivot]}, "wrong exceptions")
    check(len(exceptional) == 2, "expected two stars")
    for v, value in zip(edges[pivot], repeated, strict=True):
        star = stars[v]
        check(0 not in star, "slack edge belongs to star")
        powers = [2 - 2 * (i in star) - (i == 0) for i in I]
        check(coeff(star[:2], powers) == value != 0, "repeated-star coefficient")
    if checked:
        print(name, "grid checks", checked)
    print(name, "pivot", edges[pivot], "supports", len(through),
          "connected", len(live), "matchings", len(live) - 2, "repeated", repeated)


def pairs(text):
    return [tuple(map(int, s)) for s in text.split()]


if __name__ == "__main__":
    check(set(sys.argv[1:]) <= {"--rows", "--grid"},
          "usage: check_diamond_seeds.py [--rows] [--grid]")
    prove("G8", pairs("01 02 03 12 14 25 36 37 46 47 56 57"), 6, list(range(8)),
          38, {3: 2, 6: 17, 9: 12, 12: 1}, (-1, 2))
    prove("N10", pairs("01 02 03 12 14 25 34 36 47 58 59 68 69 78 79"),
          11, list(range(10)), 229, {3: 2, 6: 27, 9: 83, 12: 32, 15: 1}, (-1, 1))
    faces = "102 207 324 824 548 568 163 016 213 537 435 637 605 507 678 728".split()
    dual = [(a, b) for a, b in combinations(range(16), 2)
            if len(set(faces[a]) & set(faces[b])) == 2]
    prove("G16", dual, 6, [0, 7, 6, 8, 1, 12, 13, 9, 11, 5, 14, 15, 2, 3, 4, 10],
          1858, {3: 2, 6: 16, 9: 102, 12: 378, 15: 410, 18: 146, 21: 20, 24: 1}, (-2, -2))
    print("PASS")
~~~

</details>
