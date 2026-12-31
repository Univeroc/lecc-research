# Four reductions for list edge-colouring · 四项结构归约

[中文首页](../README.zh-CN.md) · [English overview](../README.md) · [核验说明 / Verification](../VERIFICATION.md#reductions)

**陈冯鹏宇（Univeroc）** · 25–29 December 2026 · Mathematical work assisted by OpenAI Codex

These four results have internal project grade **A / V2**. They are hand proofs. Grade A identifies a reduction that removes an intermediate requirement at arbitrary size. V2 records a step-by-step check of the argument and its hypotheses within the project. The general conjecture and the unrestricted cubic case remain unresolved here.

| 归约 | 原稿中纳入评级的部分 | 仍需解决 |
| --- | --- | --- |
| [无非平凡紧奇割](#odd-cuts) | 12 月 25 日，正则化、四口传色与分层割计数，§§1–4 | 新图上的任意给定列表仍须求解。 |
| [三列表的循环五边连通归约](#cubic) | 12 月 27 日，定理二及证明 | 对该类每条序列仍缺以异表点数为分母的低阶界。 |
| [先染满连通二部本体](#body) | 12 月 29 日，全部接线版本，§§2.1、4、6 和 §7.1 第 2 项 | 可达性没有保证错对数下降。 |
| [远距空位与逐色扩张](#supports) | 12 月 29 日，远距定理 1、联合归约、原星读回定理 3 | 原星分别取值后，仍须在同一份解中协调全部原边两端。 |

**如何选用。** 第一项和第四项都可从普通 $k$ 边可染的输入出发。第一项保留原色域。第四项可引入新颜色，能保留每份原图预先指定的空边。第二项限三列表。第三项需要另一类带划分的序列。四项没有组成一条可直接依次套用的证明链。

## Notation · 记号

Work with finite loopless multigraphs, keeping parallel edges distinct. For $k\ge3$, let $T_k$ assert that every graph admitting an ordinary proper $k$-edge-colouring admits a proper colouring from every assignment of static lists of size $k$. Longer lists may be trimmed for the existence question. Trimming can change the optimum of a partial colouring problem.

- $d(G,L)$ is the minimum number of uncoloured edges in a proper partial list edge-colouring. With a subscript $Z$, every edge outside $Z$ must be coloured.
- $W$ consists of vertices whose incident lists are not all equal. Write $j$ for its size. A local bound on the union of lists at a vertex puts no fixed bound on the total palette.
- A colour support consists of all edges listing that colour, together with their endpoints. A colour used in an ordinary decomposition is a row label. It need not be available on those edges in the given lists.

<a id="odd-cuts"></a>
## 1. Removing nontrivial odd cuts of size k

[Theorem](LECC_TIGHT_CUT_REDUCTION.md#statement) · [Four terminals](LECC_TIGHT_CUT_REDUCTION.md#four-ports) · [Extension and restriction](LECC_TIGHT_CUT_REDUCTION.md#lift) · [Cut count](LECC_TIGHT_CUT_REDUCTION.md#cuts)

For each $k\ge3$ it suffices to prove $T_k$ on connected $k$-regular graphs admitting an ordinary $k$-edge-colouring in which every odd shore with at least two vertices on each side has more than $k$ edges leaving it. For $k=3$ one may also require simplicity and that every nonempty cut of size at most three isolates a vertex.

The construction uses copies of the given lists. Each solution of the input extends and every output solution restricts through the construction to an input solution. Its size can grow. The manuscript distinguishes the odd-cut convention used here from the matching-theoretic definition of a tight cut. It also identifies a shared doubling step in an existing Lean treatment of the cubic case.

<a id="cubic"></a>
## 2. Large girth and cyclic edge-connectivity five for three lists

[Definitions](LECC_KELSHI_PACKING.md#notation) · [Theorem II](LECC_KELSHI_PACKING.md#cubic) · [External input](LECC_KELSHI_PACKING.md#snark) · [Six terminals](LECC_KELSHI_PACKING.md#six-ports) · [Cuts](LECC_KELSHI_PACKING.md#cuts) · [Counting](LECC_KELSHI_PACKING.md#readback)

Suppose $T_3$ fails. There is then a sequence of connected simple cubic graphs admitting ordinary three-edge-colourings, with three-element lists and at most four colours visible at each vertex. Every cut with a cycle on each side has size at least five. Girth and pairwise distances in $W$ tend to infinity, $j$ tends to infinity, and $j/|V|$ tends to zero.

Choose any listed colour and any inclusion-maximal matching in its support. Delete the matching and remove that colour from the remaining lists. In every such residual instance at least $c j$ pairwise vertex-disjoint edge-minimal uncolourable subgraphs can be found, for some $c>0$ depending on the original bad instance. The construction fixes disjoint regions before the choice of colour or matching. The argument uses the snark construction of [Karabáš, Máčajová, Nedela and Škoviera](https://doi.org/10.1016/j.disc.2022.113040).

[Dave Goel's manuscript](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/70d09eb74d3ef8707bd62435a8acb0dbb3fea9ac/paper/list_edge_colouring_colour_supports_v1.tex#L7987-L8058) also obtains large girth and widely separated vertices of $W$ for all fixed $k\ge2$, along with induced colour supports. The two connectors in that substitution can form a cyclic cut of size two. Theorem II uses a six-terminal construction to obtain the simultaneous cubic conditions above.

The [separate Theorem I](LECC_KELSHI_PACKING.md#all-k) states the hypotheses for the next reduction. It is included as background. No simultaneous bipartition is assumed in Theorem II.

<a id="body"></a>
## 3. Filling the bipartite part without losing the optimum

[Input sequence](LECC_RESERVE_F_LAST.md#input) · [Moving uncoloured edges](LECC_RESERVE_F_LAST.md#move) · [Preservation](LECC_RESERVE_F_LAST.md#preservation) · [Reachability](LECC_RESERVE_F_LAST.md#reachability) · [Step count](LECC_RESERVE_F_LAST.md#length)

Use the tail of a sequence from Theorem I, with all its distance, sparsity and degree assumptions. The edges within one part form a matching $F$ of size $f$, and the other part is independent. Replace every edge of $F$ and every edge of $G-F$ incident with $W$. The new instance belongs to the same class, $j'=j$, and $f'=f+k^2j=\Theta(f)$. The connected bipartite graph $H'=G'-F'$ can be fully coloured at optimum cost.

$$
d(G,L)=d(G',L')=d_{F'}(G',L').
$$

From any complete list colouring of $H'$, every attainable ordered vector of missing colours at the ends of $F'$ can be reached. Each step uses at most three colours and changes the missing colour at at most six endpoints. A step can change many actual edges. Intermediate costs may rise. No descent or sublinear bound follows from reachability alone.

<a id="supports"></a>
## 4. Prescribing distant uncoloured edges while keeping every colour support expanding

[Base construction](LECC_DISTANT_JUNCTIONS.md#base) · [Joint theorem](LECC_DISTANT_JUNCTIONS_expansion.md#statement) · [Arbitrary inputs](LECC_DISTANT_JUNCTIONS_expansion.md#original) · [Reading original stars](LECC_DISTANT_JUNCTIONS_ports.md#ports)

Fix $k\ge3$ and distance $R\ge1$ before varying the positive integer $t$. Start with a connected graph $G_0$ with at least one edge, an ordinary proper $k$-edge-colouring and lists of size $k$. Write $z=1$ in the $k$-regular case and $z=2$ otherwise. The output $D$ has a matching $F$ and a distinguished distant submatching $M$. For **every** $U\subseteq F$, both $D-U$ and every colour support in it have edge expansion bounded below by the same positive constant depending only on $k,R$. All nontrivial odd cuts of $D$ have size at least $k+2$. Vertices in $W$ are far apart with tree neighbourhoods of radius $R$.

The construction preserves separate prescriptions of the exact uncoloured edges in all $zk^2t$ copies of the input. In particular,

$$
d(D)=d_M(D)=zk^2t\,d(G_0).
$$

The [gap placement in Theorem 3](LECC_DISTANT_JUNCTIONS_ports.md#choice) allows reading the colours on all original incidences from one actual solution of $D-M$. After an initial clean-up, a change on one original star can be implemented by recolouring a number of edges bounded in terms of $k,R$. The two ends of an original edge may still disagree. The initial clean-up can affect the entire graph.

**Two distinctions matter.** The $k$ central placements and the $k-1$ gap placements are separate options proved in separate constructions of $M$. The graph $D-F$ is bipartite. The graph $D-M$ need not be bipartite, so the three-colour result in §3 does not automatically apply.

The [three-layer construction](LECC_SIX_PORT_LIFT.md), [cut calculation](LECC_DISTANT_JUNCTIONS_cut_check.md) and [incidence calculation](LECC_DISTANT_JUNCTIONS_incidence_check.md) are included as supporting arguments. The original section numbers are retained in the excerpts.
