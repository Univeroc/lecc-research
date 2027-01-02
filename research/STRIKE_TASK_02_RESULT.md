# STRIKE_TASK_02｜全支持稳定匹配的 14 点反例与换秩的边界

## 结论

**A 的加强版为假。** 同一张 14 点、21 边的简单三正则 Class‑1 图 $H$ 没有非平凡的三边及以下割。给它配表 $X$，全部 12 种普通分解诱导秩、全部 4 种真色均无全支持稳定匹配。所有支持含奇圈且严格非饱和。第 3 节给出 48 格穷尽检验和实际剥离链。因此循环 4 边连通不足以保证 `full_tan` 首步。

**A 的局部版本在这张母图上对任意三元表成立。** 第 4 节给出 11 条边的奇偶证书，允许任意多真色。全支持失败和局部可行在同一张图上得到区分。任意阶的局部首步存在性仍待证。

**B 有两类可染的停滞状态。** 在 10 点图上，有一个已执行的首步使原秩无下一步，换秩后能完成。在上述 14 点图的另一套表 $Y$ 上，有一个真正的全支持稳定匹配，剥掉后余图有完整解，二元表边组成森林，但重新分解余图得到的全部 12 种兼容秩标注都没有任何非空 `(1*)` 步。第 5–7 节给出两例、精确换秩判据与一个可保持的充分不变量。全称的防陷阱归纳仍未闭合。

所有反例只排除相应的策略断言。两张 14 点表均给出了从起点走完的实际链。附录为不依赖外部文件、SAT 求解器或第三方库的 Python 核验程序。

## 1　查新与屏障

本轮重查 arXiv 的 [coloring](https://arxiv.org/search/?query=list+edge+coloring+conjecture&searchtype=all)、[colouring](https://arxiv.org/search/?query=list+edge+colouring+conjecture&searchtype=all)、Tan stable partition、stable matching existence、2-list-coloring odd cycle、Fleiner / Király、rank-maximal / b-matching、combinatorial Nullstellensatz、CEGIS / QBF、Crossref、[Palomar 近期索引](https://data.palomar-registry.org/recent.json)和公开 Lean 源码。未在可读材料中查到直接解决下述局部全称问题的定理。查新不保证穷尽。

- 读取了 [Fleiner 原文定理 2](https://egres.elte.hu/qp/egresqp-17-01.pdf)。它要求每个奇圈上的表交为空。第 7 节仅在实际的分量内逐色二部时使用其稳定匹配方法。
- [Tan 原出版入口](https://doi.org/10.1016/0196-6774(91)90028-W) 本轮只返回跳转页。按 [Glitzner–Manlove 定理 2.10](https://arxiv.org/html/2406.00437v4) 和 [Pittel §1](https://arxiv.org/html/1705.08340v1) 核对稳定分划。下文直接枚举匹配并检查阻挡边，不以循环偏好奇圈代替不存在性。另核对了[受限稳定流](https://arxiv.org/html/1309.3701v1)的网络条件。
- [Dvořák 定理 2–3](https://arxiv.org/html/2301.06571v1) 的多项式证书针对可染性。[无爪完美图预印本](https://arxiv.org/html/2611.01068v1) 需要完美性。下文的线图含诱导五圈。秩极大匹配或一般容量匹配的最优性也不能直接保证逐边稳定。
- 实际搜索采用[反例引导展开](https://arxiv.org/html/1611.01553v1)的思路。用本机 GenReg、nauty、C++ 和 Python 生成图、秩及匹配，用 CaDiCaL 搜索同一套真表。若 $A$ 在秩 $D$ 下可行，则固定其必含边和必须缺色的边，排除整批已有该见证的候选。对全支持模式，必须缺色的边为 $e\notin A$ 且 $D(e)\cap A=\varnothing$；对局部模式再限于与 $A$ 相邻者。搜索用的限额和阴性样本均不参与反例证明。
- [G₈ 固定版 Lean 入口](https://raw.githubusercontent.com/truth-mines/online-list-edge-colouring-counterexample/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean) 同时陈述静态可染和在线失败。[一般 LECC 规格](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean) 主命题仍有 `sorry`。本轮未做 Lean 内核验收。

**在线**　先读全表形成各色支持，依它们决定初始秩、保留色及剥离次序。没有推出 $G_8$ 在线三可涂。  
**核定向**　全支持逐边检查较优见证，局部只检查实际损失与预算。任何地方均不预设非二部线图核完美。  
**DP**　同一色名在两个端点、各边及所有轮次中一致。支持计数、删色和偶圈交替均依赖这一点，不能用于任意扭转对应。

## 2　统一的合法性与秩口径

$D(e)$ 是当前与 $e$ 相邻且被公共端点严格优先的边，$b(e)=|D(e)|$。只考虑简单图。选真色 $c$ 的非空匹配 $A\subseteq S_c$。记 $W$ 为 $S_c\setminus A$ 中与 $A$ 相邻的边，只从 $W$ 删 $c$。记余量 $s(e)=|L(e)|-1-b(e)$。则对留下的边有恒等式

$$
s'(e)=s(e)+|D(e)\cap A|-\mathbf 1_{e\in W}.
$$

`(1*)` 等价于逐边 $s'(e)\ge0$。全紧时就是 `(1)`，要求 $W$ 每条边指向 $A$。`full_tan` 要求 $S_c\setminus A$ 每条边都指向 $A$。一个固定色的全支持稳定匹配不一定能延拓成完整剥离链。

顶点 $10,11,12,13$ 分别写作 `a,b,c,d`，两字符组成一条边。母图取中秩匹配，余下偶圈定向，出边、中秩、入边的秩分别为 $0,1,2$。余图重新分解时允许中秩行不完美，另外两行可以形成路径及偶圈。核验程序在每条边两端直接赋互补的 $0,1,2$，同一点秩互异，检验所有非中秩边的并二部。这个生成法无遗漏。确实，非中秩部分最大度二，可在每条路或偶圈上交替分成两行，而互补及点处互异保证路径或圈的方向一致。反向由普通行构造显然满足这些条件。

## 3　反例 X 与同图的另一套表 Y

下表同时提供两份独立输入，彼此不混用。`012` 表示集合 $\{0,1,2\}$。列号从零开始，供按位核验。

| 序号 | 边 | X | Y |
|---:|---|---|---|
| 0 | 05 | 123 | 123 |
| 1 | 16 | 234 | 012 |
| 2 | 27 | 134 | 123 |
| 3 | 08 | 134 | 012 |
| 4 | 18 | 124 | 012 |
| 5 | 38 | 123 | 012 |
| 6 | 19 | 134 | 012 |
| 7 | 49 | 234 | 012 |
| 8 | 59 | 134 | 123 |
| 9 | 0a | 123 | 123 |
| 10 | 2a | 124 | 013 |
| 11 | 3a | 134 | 023 |
| 12 | 2b | 123 | 123 |
| 13 | 4b | 234 | 023 |
| 14 | 5b | 124 | 123 |
| 15 | 3c | 234 | 123 |
| 16 | 6c | 123 | 012 |
| 17 | 7c | 124 | 123 |
| 18 | 4d | 234 | 023 |
| 19 | 6d | 123 | 023 |
| 20 | 7d | 123 | 123 |

**母图。** 每点度三。附录枚举较小岸大小 $2$ 至 $7$，最小割大小恰为四。下列 A 圈经过全部顶点，补匹配为 `05 18 2b 3a 49 6d 7c`。沿圈交替分行即为普通三分解。穷尽互补端点赋秩后，恰有以下六圈及其反向。每行的中秩匹配均由取圈边的补集唯一确定。

| 编号 | 正向十四圈，末位接首位 |
|---|---|
| A | `72a083c6195b4d` |
| B | `6180a3c72b594d` |
| C | `6c72b50a38194d` |
| D | `6c38194b50a27d` |
| E | `7c6195083a2b4d` |
| F | `6180594b2a3c7d` |

**支持假设。** 两表均无公共色。$X$ 按色 $1,2,3,4$ 的支持边数为 $(16,16,17,14)$，匹配数均为六。$Y$ 按色 $0,1,2,3$ 的支持边数为 $(12,17,20,14)$，匹配数分别为 $(5,7,7,6)$。各色支持边数均严格小于三倍匹配数。附录对各支持用二部染色检查确有奇圈。

**穷尽证书。** $X$ 四个支持内的非空匹配总数分别为 $925,1120,1400,659$。对每个秩、每个色、每份匹配，直接检验未选支持边是否都有较优匹配邻边。下表每格写成“全支持稳定数 / 局部合法数”。分母包括所有满足 `(1)` 的非空匹配。

| 秩 | 色 1 | 色 2 | 色 3 | 色 4 |
|---|---:|---:|---:|---:|
| A+ | 0/0 | 0/2 | 0/1 | 0/4 |
| A− | 0/2 | 0/0 | 0/3 | 0/7 |
| B+ | 0/0 | 0/0 | 0/0 | 0/5 |
| B− | 0/2 | 0/1 | 0/2 | 0/7 |
| C+ | 0/0 | 0/0 | 0/2 | 0/4 |
| C− | 0/2 | 0/1 | 0/0 | 0/4 |
| D+ | 0/2 | 0/0 | 0/4 | 0/3 |
| D− | 0/0 | 0/3 | 0/0 | 0/3 |
| E+ | 0/1 | 0/0 | 0/3 | 0/4 |
| E− | 0/1 | 0/0 | 0/1 | 0/7 |
| F+ | 0/1 | 0/0 | 0/0 | 0/2 |
| F− | 0/1 | 0/1 | 0/4 | 0/4 |

因此，循环 4 边连通无法作为保证全支持首步的门槛。`G10_strike` 的原表有整条普通行同色可用，把它置为中秩行即可稳定。这里每种色的匹配数都小于七，已经失去那项充分条件。全支持失败由上表的穷尽检验给出，单靠没有完美匹配不能推出失败。

**$X$ 的完整解。** 固定 A+，下列每行先写真色，再写同时染的匹配。重复颜色只从实际冲突边删除。附录每步重算预算。

```text
2  16 38 4d 7c
1  05 19 2b 3a 7d
1  6c
2  0a 5b
3  08 27 3c 49 6d
4  18 2a 4b 59
```

## 4　A 的正引理与 14 点图的全色盘结论

对母图的所有允许秩，称非空边集 $S$ 为坏支持，若把它当作一种色的支持时，对每种秩都没有非空 `(1)` 匹配。这个定义与其他色名无关。

**奇偶引理。** 若存在奇数条边组成的集合 $F$，与每个坏支持的交均为偶数，则该图上任意静态三元表必有离线局部首步。

**证明。** 每边出现三次。因此 $\sum_c|S_c\cap F|=3|F|$ 为奇数。某个色的交为奇数，支持非空且不坏。先找这种色，再找见证秩即可。同一论证对任意奇数表长及预先给定的候选秩族也成立，前提是沿用该族定义坏支持。证毕。

在 $H$ 上取

$$
F=\{05,16,27,08,38,49,5b,3c,6c,4d,6d\}.
$$

附录同时检查 $2^{21}$ 种支持掩码。先删空集。对每个秩与每条边 $e$，只要 $e\in S$ 且 $D(e)\cap S=\varnothing$，选单边就合法，直接排除。还余 1409 个。对每份剩余候选匹配 $A$ 和每个秩，令

$$
U_D(A)=\{e\notin A:e\text{ 与 }A\text{ 相邻且 }D(e)\cap A=\varnothing\}.
$$

所有满足 $A\subseteq S$ 且 $U_D(A)\cap S=\varnothing$ 的支持均可排除，反之任何合法匹配都在此被检查。余下恰 26 个非空坏支持。

| 支持大小 | 5 | 10 | 11 | 16 | 18 |
|---|---:|---:|---:|---:|---:|
| 数量 | 6 | 6 | 6 | 6 | 2 |
| 与 $F$ 奇交者 | 0 | 0 | 0 | 0 | 0 |

于是 $H$ 上局部首步对所有三元表成立，无需限定色盘、严格非饱和或无公共色。**不能直接把这一种奇偶证书推广到所有图。** 只要所有边的示性向量在坏支持向量的二元线性张成内，这样的 $F$ 就不存在。下文不把该充分条件当成全称结论。

## 5　B 的三类陷阱

### 5.1　同二表奇圈可以从满足全部 T1 条件的起点到达

下文 T1 指题面限定的简单、循环 4 边连通三正则 Class‑1 图，无公共色且每色含奇圈、严格非饱和。两个十点例共用 `G10_strike` 的边序和两份秩。

```text
边序   03  14  25  06  16  26  17  27  37  08  48  58  39  49  59
表 L1 134 123 234 123 123 123 124 234 234 123 123 123 234 123 234
表 L2 012 123 123 012 012 012 013 023 013 012 123 123 013 123 123
十点 A+  3714806259
十点 B+  3725806149
```

$L_1$ 把题面四色陷阱的 `03` 改成 `134`，`17` 改成 `124`。按 $1,2,3,4$ 的支持大小为 $(10,14,14,7)$，匹配数为 $(5,5,5,3)$。色 1 包含 `06148`，色 4 包含 `37259`，色 2、3 均包含这两圈。四种色均有缺席。

十点 A+ 下，$A_1=\{03,17,26,49,58\}$ 仍为色 1 的全支持稳定匹配。它的支持没有变化。染掉后只剩两个五圈，`06148` 的五条边全为二表 $\{2,3\}$，且每条仍只有一个较优邻边。任何秩都无法恢复这条奇圈的二染色。母图本身有解，下面给出按真色分组的证书。

```text
1  03 16 58 49
2  06 25 17 48 39
3  08 26 14 37 59
4  27
```

### 5.2　无单边步不能推出二表边指向相同二表

对 $L_2$ 在十点 A+ 下先用色 0 染 $\{03,16,27\}$。这是全支持稳定匹配。余图每边预算都紧，且原秩下连一个非空 `(1*)` 匹配都没有。此时

$$
L_{\rm rem}(17)=\{1,3\},\quad D_{\rm rem}(17)=\{14\},\quad
L_{\rm rem}(14)=\{1,2,3\}.
$$

因此任务书第 4 项中“二元表的唯一较优邻边也持同二表”在混合表长下失效。精确结论为

$$
L(e)\subseteq\bigcup_{\substack{f\in D(e)\\s(f)=0}}L(f).
$$

否则取左侧未覆盖的一个色单染 $e$ 即可。故无单边步时 $b(e)\ge1$，二表边的唯一出邻边紧且表包含它的二表，可能还多一个色。若追踪中始终停留在二表层，沿有向环才可推出表完全一致。本例的二表边会进入三表层。

**这条分支确实需要换秩。** 固定首步后，在母图全部 12 种秩中，限制到余图后符合预算的比较关系只有十点 A+ 和 B+ 两种。保留 A+ 无步可走。换成 B+ 后有如下合法链。

```text
1  06 17 25 39 48
2  08 14 26 59
3  37 49 58
```

若首步尚未执行，则可以保持十点 A+ 改走另一条链。

```text
0  03 17 26
1  08 16 25 37 49
2  06 27 48 59
3  14 39 58
```

换秩的必要性针对给定历史、继续用单色预算步并且不回退。它不意味着这套表的每种解法都要换秩。

### 5.3　表 Y 的可染余图即使重新分解也无合法步

回到第 3 节十四点 A+，在 $Y$ 上取色 0 和匹配

$$
B=\{18,49,3a,6d\}.
$$

它是色 0 的全支持稳定匹配。支持中其余八边及较优见证如下。

| 未选边 | 16 | 08 | 38 | 19 | 2a | 4b | 6c | 4d |
|---|---|---|---|---|---|---|---|---|
| 已选较优边 | 18 | 18 | 3a | 49 | 3a | 49 | 6d | 6d |

余图 $R=H-B$ 有 17 边，每条仍满足 $b(e)=|L_{\rm rem}(e)|-1$。八条二表边恰为表中第一行，组成路径 `c619`、`083`、`2a`、`b4d`，连一个二表圈也没有。其余九条全为三表。余图连通且最大度三。以下三行是同一份实际解，不主张能按这个次序记账。

```text
1  16 08 2a 5b 7d 3c
2  19 6c 38 05 27 4b
3  0a 2b 59 4d 7c
```

任意严格端点次序下，$\sum_e b(e)=\sum_v\binom{d_R(v)}2$ 固定。现有秩已使所有预算取等，所以任何兼容新秩仍须逐边取等。附录直接从 $R$ 的边重新生成全部互补秩，不要求它们延拓回原图。符合预算的端点标注有 12 份，诱导的边间比较关系却只有一份，正是原关系。若只许限制原母图的秩，则只有十四点 A+ 兼容。

| 余真色 | 非空匹配数 | `(1*)` 合法数 |
|---|---:|---:|
| 1 | 684 | 0 |
| 2 | 1102 | 0 |
| 3 | 205 | 0 |

因此这 1991 个匹配全部被排除。即使允许重新选择余图的普通分解、换中秩行、翻转各路径与偶圈，也不能继续。这个结果只覆盖题设的普通分解诱导秩，不外推至任意严格偏好。

**同一母图、同一静态表、同一初始秩可以走完。** 从十四点 A+ 改选以下首步，全程保持该秩。

```text
0  3a
3  05 2a 4b 6d 7c
0  08 19 4d 6c
1  0a 16 27 38 5b
1  49
2  18 2b 3c 59 7d
```

故任何有效的防陷阱不变量都必须排除 §5.3 的后继，即使它有真实完整解、没有二表奇圈、来自真正稳定匹配。只靠可染性加预算、禁止同二表奇圈或事后重选普通秩，都不能保证下一步。

## 6　何时需要换秩，何时换秩也无效

以下判据对任意有限简单次三正则余图成立。它判定给定历史下是否能迈出下一步，还可判定给定多步计划能否共用一份秩。

**固定一个候选中秩匹配 $M$。** 要求 $R-M$ 最大度至多二且所有圈为偶圈。给其每个非平凡分量一个布尔方向变量。余图每点的局部偏好只依赖至多一个变量。对任意要保留的边集 $U\subseteq R$ 以及 $e=xy\in U$，两个端点分别贡献

$$
p_{v,e}(U)=\#\{f\in U\setminus\{e\}:v\in f,\ r_v(f)<r_v(e)\}.
$$

这个值可以由该点所在分量的一个方向位查表。对约束

$$
p_{x,e}(U)+p_{y,e}(U)\le |L_U(e)|-1
$$

至多枚举两个方向位的四种赋值。每个超限赋值用一个长度至多二的子句禁掉。若两端共用变量，只枚举一致赋值。若没有变量且超限，产生空子句。

**精确性。** 给定一份真实候选步 $(c,A)$，先检查表内归属与不交，直接计算删色后的表。把当前和后继两套约束一起放入 2-SAT，得到的每个解给出一份预算兼容且该步合法的秩。反向，任何使该步合法的这类秩都通过每条子句。对给定多步计划，可把每一步实际余图的约束继续合取，始终使用最初那些方向变量。先前已删边不再参与 $p_{v,e}(U)$。因此不需要逐份枚举 $2^t$ 个方向组合，$t$ 是路径和偶圈的数量。若只许从母图继承秩，就在母图上指定 $M$ 和变量，再限制当前边集计算贡献。

**三种互斥结果。** 对当前表逐个取色，并取其支持的非空匹配。先用余量恒等式测当前秩，再对可能的中秩匹配作上述 2-SAT 测试。

1. 当前秩有步时，暂时可以不换秩。为避开后续陷阱仍可能要改选。
2. 当前秩无步，但有一组 $(c,A,M)$ 的公式可满足时，在不回退的前提下，换秩是继续单色剥离的必要且充分操作。§5.2 属于此类。
3. 全部不可满足时，重选普通分解诱导秩也不能继续。§5.3 属于此类。必须回退或扩大允许的操作。

对每个已固定的中秩行和匹配计划，公式规模随各阶段余边数之和线性增长。选择中秩行和真色匹配仍可能需要指数搜索。这个判据的作用是消去独立翻向的指数枚举，并精确判别一次换秩的作用范围。

## 7　一个对任意规模可保持的充分不变量

这里给出一个可以直接用于收尾的条件，明确限制其起点范围。它也解释为何在混合表长下只跟踪二表层不够。

在余边上构造有向图 $J$。只保留 $D$ 中两边余表相交的弧。对每个强连通分量 $C$，按原图的边集看待它，定义

$$
P_C(e)=L(e)\setminus\bigcup_{f\in D(e)\setminus C}L(f),\qquad e\in C.
$$

这是不被分量外较优邻边争用的表内颜色。要求逐边预算成立，并且每个 $C$ 至少满足下列一项。

- **条件一。** 每个真色在 $C$ 内的支持均二部。
- **条件二。** $C$ 的原图边集恰为一个简单奇圈，且圈上存在一条边 $g$ 满足 $D(g)\subseteq C$。对每个共同色对 $T\subseteq\bigcap_{e\in C}L(e)$且 $|T|=2$，都存在 $e\in C$ 使 $P_C(e)\setminus T\ne\varnothing$。

**定理。** 满足上述条件的任意非空状态都有一项保持条件的 `(1*)` 步。因此可以固定原秩一直走完。

**证明。** 取 $J$ 的一个汇强连通分量 $C$。外边若因本步选择而失色，必与相应已选边原本有公共色。由汇条件，外边指向已选边，故外部预算保持。

若 $C$ 满足条件一，选在其中出现的任一颜色，按二部延迟接受取稳定匹配。非空支持上的稳定匹配非空。每条未选同色支持边都有较优见证。

若取条件二，简单圈的边比较图强连通，必为一致定向圈。每条边至少有一个较优圈邻边，故每表至少两项。若各表不全相同，沿有向圈必有弧 $e\to f$ 使 $L(e)\setminus L(f)$ 非空，否则沿圈包含将迫使全相等。取差集中的颜色单染 $e$。唯一较优圈邻边 $f$ 不失色，前驱如失色则有 $e$ 作见证。若各表相同，条件二排除共同二表，故至少有三色。由 $D(g)\subseteq C$ 知 $b(g)=1$，故 $g$ 至少还有一份余量。单染 $g$ 的前驱即可。这里需要限制所有较优外邻边，因为即使没有公共色，它们仍占用预算。两种情形删除一条圈边后，原圈剩下的是路径的子图，均进入条件一。

最后，删边删色只会让 $J$ 丢弧，强连通分量只能分裂。原属条件一的分量仍满足条件一。未被选的条件二分量 $C'$ 若分裂，真子集均为路径的子图。若不分裂，它的 $g$ 仍无外部较优邻边。原有 $P_{C'}(e)$ 中的颜色不会因外部步骤损失，因为有同色冲突时，外部已选边必须是较优邻边，与保护条件矛盾。各外部表也只会缩小，所以共同色对条件保留。归纳结束。

**覆盖范围。** 这是一个可检验的收尾条件，在任意规模适用。特别是最大度二的余图，排除同二表奇圈后满足它。它不覆盖全部 T1 起点。对 $X,Y$，四色盘中的任意两张三表都相交，$J$ 为全偏好图。连通三正则图的这种偏好图每个线图顶点入度、出度都为二，故弱连通即强连通。整图既有非二部色支持，又不只是一条奇圈。不能声称该条件已证明一般 LECC。

## 8　边界与未闭合部分

- **Petersen 图。** 所有完美匹配的补图都含奇圈，没有可用的起点秩。附录直接枚举确认。分数匹配不能代替普通行。
- **Catlin 图 $G_8$。** $K_{3,3}$ 的一点三角展开有普通三分解，展开三角形的出边构成循环三割，故不在本题 T1 图类。所有用表交、共同色对或可选秩的选择均离线。
- **偶圈 $C_{2m}$。** 每色支持二部，适用条件一。以两行交替定向时，普通二表也能收尾。这里没有跨端点的色名扭转。
- **十点两例。** §5.1 的坏分支不能用换秩修补，§5.2 的坏分支可以。原 `G10_strike` 的无循环偏好奇圈反例与 `full_tan` 存在性相容。
- **十四点两表。** $X$ 反驳全支持首步保证，$Y$ 反驳任取一个全支持稳定匹配后仅靠可染性、二表禁令和重选普通秩就能继续。两者都允许成功的局部选择链。

**交接的精确缺口。** 仍未证明每个 T1 起点都存在一份普通秩及非空局部匹配，使后继进入一个对合法选择归纳封闭、并能排除 §5.3 这类可染停滞状态的类。即使仅要求第一步存在，奇偶引理也尚未给出任意母图结论。

## 附录　独立数据核验

保存下方唯一的 Python 代码块为 `check02.py`，运行 `python check02.py`，不要使用 `-O`。代码内含所有反例输入。程序直接赋端点秩、检查二部性、枚举匹配、模拟每步真实删色，不调用搜索程序。其中的掩码并行核对 §4 的全部支持。程序核验有限证据，§6–7 的一般命题由文字证明负责。属于本轮内部复算，尚未经过独立同行审阅或 Lean 内核验收。

```python
from itertools import combinations
from collections import Counter
if not __debug__:
    raise SystemExit("Enable assertions")
def edge(x,y): return ''.join(sorted((x,y)))
def ring(w): return [edge(x,y) for x,y in zip(w,w[1:]+w[:1])]
def ranks(E):
    # Choose complementary endpoint labels on indexed edges.
    # Non-middle edges must alternate between two ordinary rows.
    V = sorted(set(''.join(E)))
    used = {v:set() for v in V}
    r = {}
    def rec(i):
        if i==len(E):
            F = {e for e in E if r[e[0],e]!=1}
            if not bip(F): return
            yield {e:{f for f in E for v in e if v in f and r[v,f]<r[v,e]}
                   for e in E}
            return
        e = E[i]
        x,y = e
        for a in range(3):
            b = 2-a
            if a in used[x] or b in used[y]: continue
            used[x].add(a)
            used[y].add(b)
            r[x,e],r[y,e]=a,b
            yield from rec(i+1)
            used[x].remove(a)
            used[y].remove(b)
    yield from rec(0)

def bip(S):
    N = {}
    for u,v in S:
        N.setdefault(u,[]).append(v)
        N.setdefault(v,[]).append(u)
    side = {}
    for w in N:
        if w in side: continue
        side[w]=0
        todo=[w]
        while todo:
            x=todo.pop()
            for y in N[x]:
                if y in side:
                    if side[y]==side[x]: return False
                else:
                    side[y]=1-side[x]
                    todo.append(y)
    return True

def anchor(E,w):
    assert len(set(w))==len(w) and set(ring(w))<=set(E)
    r={(x,e):1 for e in E for x in e}
    for x,y in zip(w,w[1:]+w[:1]):
        e=edge(x,y)
        r[x,e],r[y,e]=0,2
    D={e:{f for f in E for v in e if v in f and r[v,f]<r[v,e]}for e in E}
    return D

def matchings(S):
    S=sorted(S)
    def dfs(j,used,A):
        for i in range(j,len(S)):
            e=S[i]
            if set(e)&used: continue
            B=A|{e}
            yield B
            yield from dfs(i+1,used|set(e),B)
    yield from dfs(0,set(),set())

def check_graph(E):
    V=sorted(set(''.join(E)))
    assert len(E)==len(set(E)) and all(x<y for x,y in E)
    assert all(sum(v in e for e in E)==3 for v in V)
    assert min(sum((x in U)!=(y in U) for x,y in E)
               for n in range(2,len(V)//2+1)
               for U in combinations(V,n))==4

def lists(E,s):
    P=s.split()
    assert len(P)==len(E) and all(len(x)==len(set(x))==3 for x in P)
    L={e:set(t) for e,t in zip(E,P)}
    assert not set.intersection(*L.values())
    for c in sorted(set.union(*L.values())):
        S={e for e in E if c in L[e]}
        assert not bip(S) and 3*max(map(len,matchings(S)))>len(S)
    return L

def fits(L,D): return all(len(D[e]&L.keys())<len(L[e]) for e in L)
def sig(D,R):
    return tuple(tuple(sorted(D[e]&R.keys()))for e in sorted(R))
def after(L,c,A):
    V=set(''.join(A))
    assert A and len(V)==2*len(A) and all(c in L[e] for e in A)
    return {e:P-({c} if V&set(e) else set())for e,P in L.items() if e not in A}
def play(L,D,steps):
    assert fits(L,D)
    for s in steps.split('/'):
        c,*B=s.split()
        L=after(L,c,set(B))
        assert fits(L,D)
    return L
def stable(S,D,A):
    return all(D[e]&A for e in S-A)
def options(L,D,c):
    S={e for e in L if c in L[e]}
    P=list(matchings(S))
    return (len(P),sum(stable(S,D,A) for A in P),
            sum(fits(after(L,c,A),D) for A in P))

E='05 16 27 08 18 38 19 49 59 0a 2a 3a 2b 4b 5b 3c 6c 7c 4d 6d 7d'.split()
check_graph(E)
O=list(ranks(E))
w='72a083c6195b4d'
D=anchor(E,w)
assert len(O)==12 and D in O
U='72a083c6195b4d 6180a3c72b594d 6c72b50a38194d 6c38194b50a27d 7c6195083a2b4d 6180594b2a3c7d'.split()
ordered=[anchor(E,z)for x in U for z in (x,x[::-1])]
assert {sig(Q,D)for Q in O}=={sig(Q,D)for Q in ordered}
X=lists(E,'123 234 134 134 124 123 134 234 134 123 124 134 123 234 124 234 123 124 234 123 123')
for j,Q in enumerate(ordered):
    t=[options(X,Q,c) for c in '1234']
    assert [a for a,b,h in t]==[925,1120,1400,659]
    assert all(b==0 for a,b,h in t)
    exp='0214 2037 0005 2127 0024 2104 2043 0303 1034 1017 1002 1144'
    assert [h for a,b,h in t]==list(map(int,exp.split()[j]))
    print('X',j+1,[h for a,b,h in t])
assert not play(X,D,'2 16 38 4d 7c/1 05 19 2b 3a 7d/1 6c/2 0a 5b/3 08 27 3c 49 6d/4 18 2a 4b 59')

Y=lists(E,'123 012 123 012 012 012 012 012 123 123 013 023 123 023 123 123 012 123 023 023 123')
B=set('18 49 3a 6d'.split())
assert stable({e for e in E if '0' in Y[e]},D,B)
R=play(Y,D,'0 18 49 3a 6d')
for L0,counts in [(X,[(16,6),(16,6),(17,6),(14,6)]),
                  (Y,[(12,5),(17,7),(20,7),(14,6)])]:
    sets=[{e for e in E if x in L0[e]} for x in sorted(set.union(*L0.values()))]
    assert [(len(U),max(map(len,matchings(U)))) for U in sets]==counts
assert len(R)==17 and all(len(D[e]&R.keys())+1==len(R[e]) for e in R)
assert set(e for e in R if len(R[e])==2)==set('16 08 38 19 2a 4b 6c 4d'.split())
Z=[Q for Q in ranks(list(R)) if fits(R,Q)]
assert len(Z)==12 and {sig(Q,R) for Q in Z}=={sig(D,R)}
assert [j for j,Q in enumerate(ordered) if fits(R,Q)]==[0]
assert [options(R,D,c)for c in '123']==[(684,0,0),(1102,0,0),(205,0,0)]
W=R
for s in ['1 16 08 2a 5b 7d 3c','2 19 6c 38 05 27 4b','3 0a 2b 59 4d 7c']:
    c,*P=s.split()
    W=after(W,c,set(P))
assert not W
assert not play(Y,D,'0 3a/3 05 2a 4b 6d 7c/0 08 19 4d 6c/1 0a 16 27 38 5b/1 49/2 18 2b 3c 59 7d')
print('Y: 12 compatible labelings, 1 preference graph, 1991 failed matchings')


J='03 14 25 06 16 26 17 27 37 08 48 58 39 49 59'.split()
check_graph(J)
P=anchor(J,'3714806259')
Q=anchor(J,'3725806149')
OJ=list(ranks(J))
assert len(OJ)==12 and P in OJ and Q in OJ
L=lists(J,'012 123 123 012 012 012 013 023 013 012 123 123 013 123 123')
H=play(L,P,'0 03 16 27')
assert all(len(H[e])==len(P[e]&H.keys())+1 for e in H)
assert all(options(H,P,c)[2]==0 for c in '123')
assert H['17']==set('13') and P['17']&H.keys()=={'14'} and H['14']==set('123')
assert {sig(F,H) for F in OJ if fits(H,F)}=={sig(P,H),sig(Q,H)}
assert not play(H,Q,'1 06 17 25 39 48/2 08 14 26 59/3 37 49 58')
assert not play(L,P,'0 03 17 26/1 08 16 25 37 49/2 06 27 48 59/3 14 39 58')
L1=lists(J,'134 123 234 123 123 123 124 234 234 123 123 123 234 123 234')
A1=set('03 17 26 49 58'.split())
assert stable({e for e in J if '1' in L1[e]},P,A1)
H1=play(L1,P,'1 03 17 26 49 58')
assert stable({e for e in J if '0' in L[e]},P,{'03','16','27'})
K=L1
for a in ['1 03 16 58 49','2 06 25 17 48 39','3 08 26 14 37 59','4 27']:
    c,*B=a.split()
    K=after(K,c,set(B))
assert not K
assert all(H1[e]==set('23') for e in ring('06148'))
assert set(H1)==set(ring('06148')+ring('37259'))
print('G10: forced switch for this branch, and T1 odd trap verified')

# All supports simultaneously. Bit s encodes whether support mask s survives.
def bad_supports(E,O):
    m=len(E)
    N=1<<m
    allbits=(1<<N)-1
    col=[]
    for i in range(m):
        block=1<<i
        col.append((allbits//((1<<block)+1))<<block)
    idx={e:i for i,e in enumerate(E)}
    remaining=allbits^1
    for x,e in enumerate(E):
        for t in {tuple(sorted(Q[e]))for Q in O}:
            ok=col[x]
            for f in t: ok &= ~col[idx[f]]
            remaining &= ~ok
    raw=remaining.to_bytes((N+7)//8,'little')
    masks=[8*j+i for j,a in enumerate(raw) if a for i in range(8) if a>>i&1]
    print('after singleton exclusions',len(masks))
    # For a selected matching A any adjacent support edge must point to A.
    # Precompute which supports are excluded by each possible A.
    masks=set(masks)
    for A in matchings(E):
        if len(A)==1:continue
        a=sum(1<<idx[e]for e in A)
        T=[s for s in masks if s&a==a]
        if not T:continue
        Nbr=[e for e in E if e not in A and set(e)&set(''.join(A))]
        for Q in O:
            denied=sum(1<<idx[e]for e in Nbr if not Q[e]&A)
            for s in T:
                if not s&denied:masks.discard(s)
    return masks

bad=bad_supports(E,O)
F=set('05 16 27 08 38 49 5b 3c 6c 4d 6d'.split())
z=sum(1<<i for i,e in enumerate(E) if e in F)
assert len(F)==11 and len(bad)==26
assert all(bin(z&s).count('1')%2==0 for s in bad)
print('H14 parity certificate:',Counter(bin(s).count('1')for s in bad))
petersen=[edge(str(i),str((i+1)%5)) for i in range(5)]
petersen += [edge(str(i+5),str((i+2)%5+5)) for i in range(5)]
petersen += [str(i)+str(i+5) for i in range(5)]
assert not list(ranks(petersen))
g8='01 12 02 03 14 25 36 37 46 47 56 57'.split()
assert list(ranks(g8)) and sum(bool(set(e)&set('012')) and
                                not set(e)<=set('012') for e in g8)==3
print('PASS')
```
