# STRIKE_TASK_03｜18 点整数障碍、调度计数纠正与固定秩的全局算法

## 结论先行

**A 的两种证书同时失效。** 在一张围长六、循环边连通度至少六的 18 点三正则 Class‑1 图上，坏支持既能非负分数覆盖全图，又能用带符号整数系数覆盖全图。两份证书只用严格非饱和、含奇圈的支持。故直接的 Farkas 权、$\mathbb F_2$ 奇偶权乃至任意模数的线性同余，都不能在所有目标图上解决原 ILP。这个图的三重非负整数覆盖仍然不存在。第 2 节给出极小坏支持的结构限制和二度路径压缩，第 3 节给出完整的有限证书。

**B 的题面公式必须改一处。** 一条余边的同一真色可能已被两个端点同时挡住。表只损失一项。题面 $(\star)$ 数邻边，正确公式应数不同的真色。第 6 节给出满足全部 T1 条件的 20 点图及其任意奇数层扩展。原式对每种秩和每份实际解都不可能，实际规则却能固定秩、五轮完成。这个例子不能用于宣告剥离路线失败。

**修正后有一个全局调度定理。** 固定秩和预定的表内分配后，若只调度两种真色，可在多项式时间内找出能到达的唯一最大边集。对完整预定染色，只需在一种明确的局部情形下分支。分支固定后可合并不同历史，不枚举轮次排列。第 5 节还给出不需要预知完整解的收尾推论。

**未闭合。** 一般图的三重整数覆盖不可行性，以及正确计数下对任意 T1 起点存在完整剥离链，仍未证明。本轮没有找到所有真实轨迹均失败的起点。

## 1　查新与三道屏障

本轮联网检索了 arXiv 的 [coloring](https://arxiv.org/search/?query=list+edge+coloring+conjecture&searchtype=all) 和 [colouring](https://arxiv.org/search/?query=list+edge+colouring+conjecture&searchtype=all)、三正则列表边染色、坏支持与集合划分、整数锥与 Farkas、贪心边染色调度、核与稳定匹配、在线和 DP、CEGIS，并查看 Crossref、[Palomar 近期记录](https://data.palomar-registry.org/recent.json)及 Lean 源码。部分组合词查询未返回直接相关结果。一般规格的原始链接第一次返回 503，重试后可读。没有查到覆盖本题全称量词的现成证明。查新不保证穷尽。

- [整数锥择一定理](https://arxiv.org/html/1906.00144v1) 和[整数锥与多面体相交算法](https://arxiv.org/html/2609.31328v1) 用于区分实锥、整数线性张成与非负整数生成。第 3 节用可逐位核对的证书把这三者分开。
- [Fleiner 原文定理 2](https://egres.elte.hu/qp/egresqp-17-01.pdf) 要求每个奇圈的各边没有公共色。[McDonald 定理 2](https://arxiv.org/html/1508.01820v1) 涉及线图核完美定向。[DP 与普通列表染色的差异](https://arxiv.org/html/1705.04883v1) 说明需要区分两种冲突模型。以下只在适用的二部支持上使用稳定匹配。
- 参考[反例引导展开](https://arxiv.org/html/1611.01553v1)，搜索时用已知合法匹配排除整批支持。实作中用本机图生成器、C++、线性规划和整数运算定位候选，最终核验直接从边表重建，证明不依赖浮点判定或求解器的不可行状态。
- [G₈ 固定版源码](https://raw.githubusercontent.com/truth-mines/online-list-edge-colouring-counterexample/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean) 区分静态三可选与在线失败。[一般 LECC 规格](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean) 主命题仍以 `sorry` 结束。本文为内部证明稿与可复算有限证据，未经同行审阅或 Lean 内核验收。

**在线**　候选分配、全局调度分支和各色支持都在读取全部真表之后决定，不推出 Catlin 图 $G_8$ 在线三可涂。  
**核定向**　首步按实际相邻失色检查较优见证，后续按每条余边剩余的不同色名数记账。未预设非二部线图核完美。  
**DP**　两端冲突的同名真色只删一次，跨轮仍沿用同一色名。扭转对应不保证这一点，不能由此推出偶圈普遍 2-DP-边可染。

## 2　A 的结构引理

固定三正则简单 Class‑1 母图 $H$。偏好弧从较差边指向较好边。$D(e)$ 是 $e$ 的两个较优邻边，$N(e)$ 为四条邻边。支持 $S$ 的非空匹配 $A$ 满足首步规则，当且仅当每条与 $A$ 相邻的 $e\in S\setminus A$ 都满足 $D(e)\cap A\ne\varnothing$。所有普通分解、所有偶圈翻向均不允许任何这种匹配时，称 $S$ 为坏支持。极小一律指按包含关系极小。

### 2.1　极小坏支持的必要结构

1. **连通且非二部。** 不同有边分量间没有冲突。任一分量若在某秩能走一步，原支持也能走。因此极小坏支持只有一个有边分量。二部支持在任意严格偏好下有稳定匹配，可用延迟接受直接得到。
2. **非孤立点仅有二度、三度。** 若某点在支持内只剩边 $e$，把包含 $e$ 的普通行放入极端秩对，让 $e$ 进入该点。另一端的 $e$ 为首选，于是它是单边合法步。
3. **每条连续二度路径的偏好比较必须沿同一方向。** 固定任一允许秩。若两相邻的二度点都更喜欢连接它们的边，这条边可单独选。若都更不喜欢它，把所有偶圈同时翻转，三正则的每个点都交换秩零和二，全部比较反向，仍可单独选。故两个连续比较必定同向。这条结论对每一种秩分别成立，方向可以随秩改变。
4. **全二度情形完全分类。** 极小坏支持若全为二度，就是在每种允许秩下比较都绕圈同向的奇圈。偶圈可以交替选。奇圈上只要选了一条边，其后继不能选却必须指向再下一条已选边，如此强制交替，绕奇圈矛盾。真子集为路径的并。

第三点还有一个母图约束。若二度点间的边被放入中秩，两个端点各自保留的另一条支持边必须属于同一个普通偶圈。否则独立翻向就能让中秩边在两端同时胜出。即使属于同一圈，两个保留臂也必须一个进入、一个离开各自端点。

### 2.2　有三度点时，二度长路径只需保留奇偶性

该结论针对已经通过上面单边检验的连通支持。固定秩，把每条内部全为二度点、两端为三度点的极长路径记作 $e_1,\ldots,e_t$。允许两端为同一三度点。$t\ge2$ 时从比较方向取序，使 $e_i\to e_{i+1}$。每个三度点只需指定“不选”或三条臂中选哪一条，合计四种状态。对当前路径的一端，将该点选择记为下列相对状态。

| 标记 | 端点选择 |
|---|---|
| P | 选路径自己的端边 |
| B | 选另一条比端边好的臂 |
| W | 选另一条比端边差的臂 |
| N | 不选 |

这张表给出确切可延拓关系。行是左端，格内为可取的右端状态。

| 左端 | $t$ 偶 | $t$ 奇且至少三 |
|---|---|---|
| P | B | P |
| W | P | B |
| B 或 N | P、B、N | P、B、N |

**证明。** 一旦 $e_i$ 被选，$e_{i+1}$ 不可选，且它比 $e_i$ 更受偏好。若它还不是末边，只能由 $e_{i+2}$ 提供见证。若它是末边，右端必须选 B。故第一次选择之后只能交替到末端。左端 P 从第一条开始，W 强制从第二条开始。左端 B 或 N 时，右端 P 可只选末边，右端 B 或 N 可整路不选。右端 W 永远不行，因为末边不能在内部从前一条得到较优见证。证毕。

$t=1$ 的直连边另处理。两端要么都选它，要么都不选它。未选且接触了已选边时，至少有一端为 B。对回到同一点的路径，两个相对状态都从该点的同一份选择读取。非空解必须至少一个三度点选择了臂，因为任一内部选择都会交替传到右端 P 或 B。反之，给定满足上表的非空三度点选择，逐路填入即可，路径之间的冲突已全部由共同端点的选择处理。

由此，对给定秩、$b$ 个三度点的支持，完成单边检验后，只需至多 $4^b$ 份端点选择，每份线性检查。这里压缩的是一个实际支持上的判定，不把压缩后新图的普通秩误当成原图的秩。下节极小例说明不能只找奇圈。

## 3　18 点图同时排除两种直接对偶证书

### 3.1　输入

顶点编号为 0 至 17，下面 27 条无向边依次编号 0 至 26。支持用十进制掩码 $z$ 表示，第 $i$ 位为一表示包含第 $i$ 条边，最低位对应第 0 条。

```text
(0,7) (1,8) (2,9) (0,10) (3,10) (4,10) (0,11) (1,11) (2,11)
(1,12) (3,12) (5,12) (2,13) (3,13) (6,13) (5,14) (6,14) (7,14)
(4,15) (6,15) (8,15) (4,16) (5,16) (9,16) (7,17) (8,17) (9,17)
```

一份普通分解由如下十八圈的交替两行与其补匹配给出。

```text
7 14 5 16 9 2 11 0 10 4 15 6 13 3 12 1 8 17 7
```

图简单、三正则。按小岸大小 1 至 9，最小割大小依次为 $(3,4,5,6,7,6,7,6,7)$。由岸内边数公式，至多五点的岸无圈，六点岸存在六圈，例如 `0,10,3,12,1,11,0`。所以围长六，任何循环割至少六条边。按全部完美匹配及补图偶圈翻向生成，共有 12 种秩。

### 3.2　两份短证书

记 $v(z)$ 为掩码 $z$ 的 27 维示性向量，$\mathbf 1$ 为全一向量。下列各掩码经附录确认为坏支持，且每个都含奇圈并满足 $|S|<3\nu(S)$。

**分数覆盖。** 取以下六个掩码。

```text
51810043  94597501  114851718  58691323  99611005  117309318
```

前三个各 16 边，后三个各 20 边。六个向量之和恰为 $4\mathbf 1$。所以每个乘 $3/4$ 就给出原 ILP 的非负实数解。不存在在所有坏支持上非负、而在目标向量上严格为负的 Farkas 线性权。相反符号的写法同样被排除。

**整数线性张成。** 更强的等式为

$$
\begin{aligned}
v(125828671)+v(131891135)+v(129417215)\\
{}-v(118931007)-v(133988287)&=\mathbf 1 .
\end{aligned}
$$

因此 $3\mathbf 1$ 落在坏支持的整数线性张成内。对任意模数，任何在所有坏列上取零的线性泛函也必在目标上取零。特别地，不存在与所有坏支持偶交、自己却有奇数条边的测试集。它们不排除增加有效不等式、按色数分支、或利用非负整数性的更强方法。

### 3.3　非负三重覆盖仍不可能

对上述母图，精确枚举结果如下。每个支持只数一次。

| 边数 | 16 | 18 | 19 | 20 | 22 | 23 | 24 | 总计 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 全部坏支持 | 3 | 3 | 12 | 9 | 15 | 42 | 18 | 102 |
| 包含极小者 | 3 | 3 | 12 | 0 | 0 | 6 | 0 | 24 |

例如极小掩码 `51810043` 有 16 边，六个三度点和七个二度点。压缩二度路径后得到 $K_{3,3}$，二岸分别为 $\{0,8,12\}$ 和 $\{1,7,10\}$。它本身不是圈，内部没有更小坏支持。极小坏支持不能统一描述成全秩循环奇圈。

设有三重覆盖，把重复的列分开计，所用列数记为 $q$。总次数为 $3\cdot27=81$。三列至多给出 72 次，六列至少给出 96 次，所以 $q$ 只能是四或五。

- 五列时，五个最小列的大小和为 80。只要有一列超过 16，和至少为 82，无法恰为 81。
- 四列时，每边恰缺一次。四个补集必须两两不交且并为全体 27 边。因补集非空，也不可能重复。附录遍历全部两两不交的四补集组合，共 32675 组，最大并只有 24 边。

所以此图对任意色盘的三元表总有局部首步。这是利用非负整数条件得到的结论。这里没有证明所有母图的非负整数锥都具有相同缺口。

**穷尽性。** 枚举支持时每个点只需考虑支持度零、二、三。已选的某条边在某秩的两条较优邻边都确定缺席时，直接排除。对剩余完整支持，从每条可能首选边开始。若有已接触但未获较优见证的支持边，任何合法扩张都须在它当前仍可用的较优邻边中至少再选一条。逐一分支、删去冲突，直到所有已接触边有见证或无路可选。若存在合法匹配，从它的一条边起总能沿该匹配选下去。故此检验没有遗漏合法匹配，也没有假定必须覆盖整个支持。

## 4　B 的计数纠正

给定同一份实际正常列表染色 $\psi$ 和时刻表 $\tau$。每层非空、同色，允许同一真色分多轮。设 $X_r=\{g:\tau(g)\le r\}$。对未染边 $e$ 记

$$
C_e(X)=L(e)\cap\{\psi(g): g\in N(e)\cap X\},\qquad
p_e(X)=|D(e)\cap X|.
$$

这里 $C_e(X)$ 是**色名集合**。起点 $b(e)=2$。处理 $X_r$ 后的真实余表恰为 $L(e)\setminus C_e(X_r)$，预算数恰为 $2-p_e(X_r)$。于是正确公式为

$$
\boxed{\quad |C_e(X_r)|\le p_e(X_r)\quad
\text{对所有 }e\text{ 和 }r<\tau(e).\quad} \tag{1}
$$

每层的染色合法性来自 $\psi$ 正常且表内，逐步余量非负则由 (1) 精确给出。反向由真实完整链读出 $\psi,\tau$ 立即得到 (1)。

题面 $(\star)$ 的左侧取了已染邻边集合的大小。两条相互不邻接的邻边可在 $e$ 两端同用一个色，成为两条已染邻边，却只从 $L(e)$ 删除一项。原式是充分条件，必要性错误。第 6 节会把此差异扩大到对整张图的存在性判断。

## 5　全局调度定理

### 5.1　预先指定一部分边的真色

先给定边集 $U$ 及一份在 $U$ 上正常、表内的部分染色 $\psi$。尚未指定其余边的颜色。我们想先完成 $U$，中途不能借用 $U$ 外的染色。若 $U=E$ 就是完整计划。下文只用 $X\subseteq U$ 计算 $C_e(X)$。

先对 $e\notin U$ 检查 $|C_e(U)|\le p_e(U)$，不通过就不可能完成该部分计划。通过后，每条边最多有两种可能损失的色名。对 $e\notin U$，这是因为 $p_e(U)\le2$。对 $e\in U$，这是因为它自己的指定色不会出现在相邻的已指定边上。

称 $X$ 可接受，若对每条 $e\notin X$ 都有 $|C_e(X)|\le p_e(X)$。可接受仅指当前集合满足约束，不隐含到达顺序。

### 5.2　唯一需要分支的一类边

称已指定的较优邻边 $f\in D(e)\cap U$ 为中性，若 $\psi(f)\notin L(e)$。它一旦被选，会给 $e$ 腾出一份预算，却不删除 $e$ 的色。定义

$$
B_e=L(e)\cap\{\psi(h):h\in U\cap(N(e)\setminus D(e))\}.
$$

仅对同时满足以下两条的边 $e$ 分支。

1. $D(e)\cap U$ 含中性邻边。
2. $|B_e|=2$，即两条较差邻边已指定了两种不同的、会从 $L(e)$ 删除的颜色。

每条这样的边选一个 $a_e\in B_e$，所有选项组成分支 $\alpha$。对没有分支而 $|B_e|\le1$ 的边，直接保留集合 $B_e$。附加规则如下。

> 若 $e\notin X$，恰有一条较优邻边已经进入 $X$，且该邻边中性，那么 $C_e(X)$ 必须包含于 $\{a_e\}$。无分支时只须包含于 $B_e$。

称同时满足预算与附加规则的集合为本分支的可接受集。

**不漏调度。** 对任一真实调度，某边存活且恰有一个较优邻边已染的时段内，该邻边身份固定，已经失去的色名集合单调增加且大小至多一。若较优邻边中性，唯一可能损失的色必来自 $B_e$。用这个色确定分支即可，若从未损失可任取。所以每一条完整计划都至少属于一个分支。

**并集引理。** 固定分支后，任意两个可接受集 $X,Y$ 的并仍可接受。

证明只看 $e\notin X\cup Y$。若并集含零条较优边，两个集合都没损失颜色。若含两条，可能损失色总数至多二。若恰含一条较优边 $f$，不含 $f$ 的那一方不能损失任何色。所有含 $f$ 的一方，若 $f$ 非中性，已损失色只能是 $\psi(f)$。若 $f$ 中性，分支把损失限制在同一单元素集合或空集内。因此并集仍符合要求。证毕。

### 5.3　多项式求最大可达集

固定分支，设 $X$ 已通过合法轮次到达。为某个色 $c$ 找下一批。

1. 先令 $A$ 等于所有尚未进入 $X$ 且指定色为 $c$ 的边。由正常性，它是匹配。
2. 检查 $Y=X\cup A$ 的可接受性。若 $e\notin Y$ 违反条件，则把 $A$ 中所有与 $e$ 相邻的边删掉，重复检查。
3. 检查通过后，所得 $A$ 是从当前 $X$ 出发、该色唯一最大的可行批次。若空集则该色此刻无步。

**为什么删除安全。** 从 $X$ 到 $Y$ 的新损失至多为一个真色 $c$。若没有新损失，只增加较优邻边不可能制造违例。具体地，从零个较优邻边增加到一个时，原损失为空。已有一个再加至两个时不再有单色限制。故违例必涉及新损失 $c$。保留任一条本批相邻边就会保留同一新损失。缩小本批只能减少已进入的较优边，不能修复预算违例。若违反的是中性单边限制，缩小后要么仍是同一中性邻边，要么没有较优邻边，两者都不能保留该损失。$e$ 本来就不在 $Y$，缩小批次也不能把它染掉。故删掉的每一条边在任何可行子批中都不可能保留。重复到通过即得最大批次。

**为什么无须枚举轮次顺序。** 反复任选有非空批次的颜色，取其最大批次，直到不能再走。设终态为 $X^*$。若另有可达边集不含于 $X^*$，沿到达它的链取第一个不含于 $X^*$ 的前缀 $Y$。则 $Y\setminus X^*$ 是同色非空匹配。并集引理给出 $X^*\cup Y$ 可接受，违反终止条件。因此 $X^*$ 是唯一最大的可达集。这个证明同时说明，**固定分配和分支后**，不同成功历史可以合并。它不允许任意改变后续指定的颜色。

设需要分支的边数为 $h$，边数为 $m$。枚举 $2^h$ 个分支，每支用至多 $m$ 批、每次至多 $m$ 个候选色、每色至多 $m$ 次缩减、每次线性检查，得到直接上界 $O(2^h m^4)$。存在一支到达 $U$ 当且仅当该部分计划可调度。算法可直接记录见证链，失败时给出各分支的最大可达集。它不枚举 $m!$ 个顺序。

### 5.4　无须完整染色的二色推论

若 $U$ 上只预定两种颜色，则 $h=0$。因为较差邻边若能造成两种损失，两种指定色就都在 $L(e)$ 中，已指定的较优邻边不可能中性。因此**任意阶、任意原始色盘、固定秩下，两种预定色的完整前缀可以多项式时间精确决定**，允许交错并反复使用这两种真色。

据此得到一个适用于静态表的充分判据。给定两种真色和一个拟先处理的边集 $U$，若 $U$ 是路径与偶圈的并，只需在每个非平凡分量上尝试两种交替相位，先丢弃不符合表的相位。对每份联合相位运行上述无分支算法。若其中一份完成 $U$，且余图满足以下任一条件，就可以用同一初始秩完成全图。

- 每种剩余色的支持均二部。
- 每张余表至多两项，且没有整圈同二表的奇圈分量。

第一种用逐色二部稳定匹配。第二种由预算得最大度二。否则三臂星的末位边至少有两个较优邻边。路径与偶圈用第一种方法。奇圈上总比较数等于圈长，每条边预算至多一，所以各边都恰有一个较优圈邻边，且都为二表。比较沿圈同向。若表不全同，取一条边用其后继表没有的色，前驱如失色则有较优见证，剩下是路径。

该判据只预定两种色的分配，完全不需要预知其余边的最终染色。$U$ 有 $p$ 个非平凡分量时，联合相位最多 $2^p$ 种。选取适合的 $U$ 和初始秩仍是额外问题。下节实例的前三轮正好是一次二色前缀。

## 6　任意大 T1 实例上原公式与真实调度的分离

### 6.1　二十点底图及五轮链

用 `0,1,…,9,a,b,…,j` 表示顶点 0 至 19。图由六对相邻的点和八个独立点组成。每行是同一张表的五条边，其中首边连接该对的两个点，其余四边接向独立点。

| 顶点对 | 五条边 | 三元表 |
|---|---|---|
| 89 | 89 58 28 09 79 | 123 |
| ab | ab 7a 4a 2b 6b | 023 |
| cd | cd 3c 1c 2d 5d | 013 |
| ef | ef 6e 0e 3f 4f | 012 |
| gh | gh 4g 5g 1h 0h | 123 |
| ij | ij 1i 6i 7j 3j | 023 |

图简单三正则，按较小岸大小 1 至 10 的最小割依次为 $(3,4,5,4,5,6,7,6,7,6)$。取 `7982d5gh0ef4ab6i1c3j` 为定向二十圈，圈边交替分行，补匹配取中秩。四种真色均有缺席。

| 色 | 支持大小 | 奇圈，末位接首位 | 匹配大小下界 |
|---|---:|---|---:|
| 0 | 20 | `c1i6b2d` | 8 |
| 1 | 20 | `3cd5g4f` | 8 |
| 2 | 25 | `ji6e097` | 9 |
| 3 | 25 | `j3c1i` | 9 |

各支持严格非饱和，并且每色都完全缺席于一对顶点，没有一种色能覆盖完美匹配。

**原式的全称否定。** 任取正常表内染色和任意时刻表。取最后一轮的一条边 $e$。它的四条邻边都在更早轮次。$e$ 至少有一端是顶点对中的点，该点上三条边同表，因此该端两条邻边的颜色都在 $L(e)$。另一端的两条邻边颜色不同，四色盘中只有一个颜色不在 $L(e)$，所以至少又有一条邻边计入。原式左侧至少为三，右侧恰为二。这与秩、调度顺序、同色拆分轮数均无关。

**同一输入的真实全程链。** 下表首列为轮次。每行同时着色，删色按不同真色名计算。

| 轮 | 真色 | 匹配 |
|---|---:|---|
| 1 | 0 | 5d |
| 2 | 1 | 09 1h 28 3f 4g 6e cd |
| 3 | 0 | 0e 2b 4f 7a 3c ij |
| 4 | 2 | 0h 1i 4a 6b 5g 7j 89 ef |
| 5 | 3 | 1c 2d 3j 58 6i 79 ab gh |

在最后一轮的 `ab` 上看得最直接。四条邻边 `7a,4a,2b,6b` 分别用 $0,2,0,2$。原式计四次，真实损失只有 $\{0,2\}$ 两项。附录对所有轮次与所有存活边逐条验证 (1)，还从前三轮的无序二色分配重新求出大小 $1,7,6$ 的三个批次。

### 6.2　任意奇数层的扩展

取任意正奇数 $d$。顶点为 $(v,i)$，其中 $i\in\mathbb Z/d\mathbb Z$。除 `89` 和 `ab` 外所有边在层内连接。两条例外分别接 $(8,i)$ 到 $(9,i+1)$、$(a,i)$ 到 $(b,i+1)$。列表、普通行、边方向和轮次全部沿投影复制。

**割条件。** 令 $K$ 为底图删除这两条边后的图。附录检查 $K$ 删除任一点仍连通，故 $K$ 没有桥。对覆盖图的一岸 $W$，记 $h_v$ 为其中投影到 $v$ 的点数。跨割边数至少为

$$
\sum_{uv\in E(H)}|h_u-h_v|
=\sum_{\ell=1}^d|\delta_H(\{v:h_v\ge\ell\})|.
$$

如果跨割数至多三，非平凡高度层至多一层，且该层必为一个单点或其补集。

- 高度全相等时，每类母边的跨割副本数为偶数，因两端的选中数相同。故至多一类母边有跨割副本。删掉该类母边后，剩下的层内图仍连通，且至少一条移层边仍在。覆盖图删掉这类边后仍连通，$W$ 只能为空或全体。
- 高度不全相等时，只有一个顶点 $v$ 高度比其余点多一或少一。$v$ 的三条关联母边已经用尽割预算。删去 $v$ 的整束副本后，各层内 $K-v$ 连通，且两条移层边端点互不相交，至少一条仍在。剩余图连通。故该部分全在同一岸，较小一岸只能是 $v$ 的一个副本。

于是覆盖图简单、连通且没有非平凡三边及以下割。每个普通行提升为完美匹配。每种色的奇圈提升成奇圈，因为回到原层所需的绕行次数整除奇数 $d$。匹配提升后大小乘 $d$，支持边数也乘 $d$，故严格不等式保留。没有公共色，也没有单色完美匹配。

**调度。** 每点邻接及秩比较沿投影一一对应，整个匹配层同时提升仍为同色匹配，各步每边的已损失色名和已获得预算与底图一致。五轮链全部提升。每条边仍至少有一个同表端点，故原式的最后一轮矛盾也逐层保留。

由此得到任意大、满足全部 T1 条件、没有单色完美匹配、真实固定秩五轮可完成而题面原公式无解的实例。这是对等价调度刻画的纠正，不是否定真实剥离路线。

## 7　交接与核验等级

A 已排除只靠原列族的实线性分离或线性同余完成全称证明的可能。B 已将固定实际分配后的顺序问题缩到明确的二选一分支，并在两色前缀上完全免去这类分支。

**仍缺的全称蕴含只有一句。** 对每个 T1 输入，须证明存在一份初始普通秩、一份正常表内分配和一份第 5 节的中性邻边分支，使最大可达集为全边集，或者给出对所有这些选择均失败的可染输入。

采用这个蕴含作为完整链的目标时，它已蕴含 A 的 T1 首步。A 在不限制支持的所有三元表上的原始版本仍应单独区分。本文没有把第 6 节对原公式的否定算成对正确公式的否定，也没有断言中途换秩必需。

## 附录　Python 3 标准库核验

将唯一的 Python 代码块保存为 `check03.py`，执行 `python check03.py`，不要带 `-O` 优化选项。程序不读取外部文件。18 点部分直接构造完美匹配、普通秩与全部坏支持，核对分数、整数线性张成、三重覆盖排除与极小列统计。20 点部分核对图、支持、匹配、割、五轮链、原公式障碍、二色前缀及扩展所需的底图连通性。一般结构引理、分支算法的正确性与任意层扩展由上文手证负责。

```python
from collections import Counter
from itertools import product
from functools import reduce
from operator import xor
if not __debug__:
    raise SystemExit("run without -O")

def bits(t):
    while t:
        p=t&-t
        yield p.bit_length()-1
        t-=p

def pc(t):
    return bin(t).count("1")

def setup(E,n):
    assert all(0<=u<v<n for u,v in E) and len(E)==len(set(E))
    stars=[sum(1<<j for j,e in enumerate(E) if v in e) for v in range(n)]
    assert all(pc(a)==3 for a in stars)
    # Gray code, one representative from each complementary pair
    cut=0
    mn=[100]*(n//2+1)
    for j in range(1,1<<(n-1)):
        cut^=stars[(j&-j).bit_length()-1]
        u=pc(j^(j>>1))
        i=min(u,n-u)
        mn[i]=min(mn[i],pc(cut))
    assert mn[1]==3 and min(mn[2:])>=4
    print("cut minima",mn[1:])
    return stars

def preferences(E,stars,M,out):
    D=[]
    for j,(x,y) in enumerate(E):
        if M>>j&1:
            D.append(out[x]|out[y])
        else:
            u=y if out[x]==1<<j else x
            assert out[u]!=1<<j
            D.append(stars[u]^(1<<j))
    assert all(pc(z)==2 for z in D)
    return tuple(D)

def allranks(E,stars):
    n=len(stars)
    def pm(U,M):
        if not U:
            yield M
            return
        u=next(bits(U))
        for j in bits(stars[u]):
            v=sum(E[j])-u
            if U>>v&1:
                yield from pm(U^(1<<u)^(1<<v),M|(1<<j))
    for M in pm((1<<n)-1,0):
        seen=set()
        cycles=[]
        for u in range(n):
            if u in seen:continue
            v=u
            prev=0
            c=[]
            while v not in seen:
                seen.add(v)
                j=next(bits(stars[v]&~M&~prev))
                c.append((v,1<<j))
                prev=1<<j
                v=sum(E[j])-v
            assert v==u
            cycles.append(c)
        if any(len(c)%2 for c in cycles):continue
        for signs in product([0,1],repeat=len(cycles)):
            out={}
            for c,s in zip(cycles,signs):
                for i,(v,p) in enumerate(c):out[v]=c[i-s][1]
            yield preferences(E,stars,M,out)

def incidence(E,stars):
    return [stars[u]|stars[v] for u,v in E]

def find_local(S,D,N):
    # Every adjacent, as yet unwitnessed support edge must receive a witness.
    def walk(free,touched,paid):
        need=touched&~paid
        if not need:return True
        q=min((D[i]&free for i in bits(need)),key=pc)
        for f in bits(q):
            if walk(free&~N[f],touched|(N[f]&S),paid|(N[f]&~D[f])):
                return True
        return False
    return any(walk(S&~N[f],N[f]&S,N[f]&~D[f])for f in bits(S))

def supports(E,stars,orders):
    N=incidence(E,stars)
    # Forbid a present edge with both better neighbours absent in any rank.
    rules=[set(Q[j] for Q in orders) for j in range(len(E))]
    def dfs(yes,no,left):
        if not left:
            if yes and not any(find_local(yes,D,N) for D in orders):
                yield yes
            return
        v=max(bits(left),key=lambda i:3*pc(stars[i]&no)+pc(stars[i]&yes))
        t=stars[v]
        for a in [0,t]+[t^(1<<j) for j in bits(t)]:
            if (a&no) or (t&~a&yes):continue
            y=yes|a
            b=no|(t^a)
            if any((p&~b)==0 for j in bits(y) for p in rules[j]):continue
            yield from dfs(y,b,left^(1<<v))
    return set(dfs(0,0,(1<<len(stars))-1))

def match_size(E,S):
    def rec(T):
        if not T:return 0
        j=next(bits(T))
        W=sum(1<<k for k in bits(T) if set(E[k]).isdisjoint(E[j]))
        return max(1+rec(W),rec(T^(1<<j)))
    return rec(S)

def is_bip(E,S):
    adj={}
    for j in bits(S):
        u,v=E[j]
        adj.setdefault(u,[]).append(v)
        adj.setdefault(v,[]).append(u)
    side={}
    for x in adj:
        if x in side:continue
        stack=[x]
        side[x]=0
        while stack:
            u=stack.pop()
            for v in adj[u]:
                if v in side:
                    if side[u]==side[v]:return False
                else:
                    side[v]=1-side[u]
                    stack.append(v)
    return True

def check18():
    E=[(0,7),(1,8),(2,9),(0,10),(3,10),(4,10),(0,11),(1,11),(2,11),
       (1,12),(3,12),(5,12),(2,13),(3,13),(6,13),(5,14),(6,14),(7,14),
       (4,15),(6,15),(8,15),(4,16),(5,16),(9,16),(7,17),(8,17),(9,17)]
    V=setup(E,18)
    ring=[7,14,5,16,9,2,11,0,10,4,15,6,13,3,12,1,8,17]
    assert len(set(ring))==18 and all(tuple(sorted(e)) in E for e in zip(ring,ring[1:]+ring[:1]))
    O=set(allranks(E,V))
    assert len(O)==12
    B=supports(E,V,O)
    U=(1<<27)-1
    assert Counter(map(pc,B))=={16:3,18:3,19:12,20:9,22:15,23:42,24:18}
    I={b for b in B if not any(h!=b and h&b==h for h in B)}
    assert Counter(map(pc,I))=={16:3,18:3,19:12,23:6}
    print("H18 bad and minimal",len(B),len(I))
    frac=[51810043,94597501,114851718,58691323,99611005,117309318]
    plus=[125828671,131891135,129417215]
    minus=[118931007,133988287]
    odd=plus+minus
    assert all(sum((z>>j)&1 for z in plus)-sum((z>>j)&1 for z in minus)==1 for j in range(27))
    assert all(z in B and not is_bip(E,z) and pc(z)<3*match_size(E,z)
               for z in frac+odd)
    assert all(sum((z>>j)&1 for z in frac)==4 for j in range(27))
    assert reduce(xor,odd)==U
    z=51810043
    assert z in I
    H={v:{sum(E[j])-v for j in bits(star&z)} for v,star in enumerate(V)}
    branch={v for v in H if len(H[v])==3}
    assert branch=={0,8,12,1,7,10} and sum(len(H[v])==2 for v in H)==7
    for a in (0,8,12):
        ends=set()
        for b in H[a]:
            x,y=a,b
            while y not in branch:
                x,y=y,next(iter(H[y]-{x}))
            ends.add(y)
        assert ends=={1,7,10}
    # All four pairwise disjoint nonempty complements.
    C=sorted(U^b for b in B)
    def packs(used,start,r):
        if r==0:
            yield pc(used)
            return
        for i in range(start,len(C)):
            if not used&C[i]:
                yield from packs(used|C[i],i+1,r-1)
    tab=Counter(packs(0,0,4))
    assert (sum(tab.values()),max(tab))==(32675,24)
    print("H18 LP, parity and integer checks passed")
check18()


def check20():
    digits="0123456789abcdefghij"
    codes=("89 ab cd ef gh ij 09 1h 2b 3f 4g 58 6e 7a "
           "0h 1i 2d 3c 4a 5g 6b 7j 0e 1c 28 3j 4f 5d 6i 79").split()
    E=[tuple(map(digits.index,e)) for e in codes]
    V=setup(E,20)
    # H minus the two shifted edges stays connected after deleting any vertex.
    for x in range(20):
        R=set(range(20))-{x}
        seen={min(R)}
        while True:
            more=seen|{a+b-u for a,b in E[2:] if x not in (a,b)
                       for u in (a,b) if u in seen}
            if more==seen:break
            seen=more
        assert seen==R
    L=[set(range(4))-{((v-8)//2)%4} for u,v in E]
    Q=[sum(1<<i for i,T in enumerate(L) if c in T) for c in range(4)]
    assert [pc(z) for z in Q]==[20,20,25,25]
    assert all(not is_bip(E,z) for z in Q)
    for i,wit in enumerate(["c1i6b2d","3cd5g4f","ji6e097","j3c1i"]):
        assert len(wit)%2==1 and len(wit)==len(set(wit))
        assert all(i in L[codes.index(''.join(sorted(t)))]
                   for t in zip(wit,wit[1:]+wit[:1]))
    for j,a in enumerate(["6i 7j 1c 0e 2b 4a 5d 3f",
                          "79 6e 2d 0h 58 1c 3f 4g",
                          "7a 6e 09 58 2b ij 3f 4g 1h",
                          "7a 09 2d 6b 58 ij 4g 1h 3c"]):
        assert all(j in L[codes.index(f)]for f in a.split())
        assert len(set(a.replace(" ","")))==2*len(a.split())
        assert 3*len(a.split())>pc(Q[j])
    w="7982d5gh0ef4ab6i1c3j"
    assert set(w)==set(digits) and len(w)==20
    out={}
    for a,b in zip(w,w[1:]+w[0]):
        out[digits.index(a)]=1<<codes.index(''.join(sorted(a+b)))
    M=((1<<30)-1)^sum(out.values())
    assert all(pc(v&M)==1 for v in V)
    D=preferences(E,V,M,out)
    N=incidence(E,V)
    # Every edge has a uniform endpoint.
    assert all(any(all(L[j]==L[i]for j in bits(V[v]))for v in e)
               for i,e in enumerate(E))
    steps=["0 5d","1 09 1h 28 3f 4g 6e cd","0 0e 2b 4f 7a 3c ij",
           "2 0h 1i 4a 6b 5g 7j 89 ef","3 1c 2d 3j 58 6i 79 ab gh"]
    psi={}
    for line in steps:
        t,*S=line.split()
        for a in S:
            i=codes.index(a)
            assert i not in psi and int(t) in L[i]
            psi[i]=int(t)
    assert len(psi)==30
    assert all(len({psi[j]for j in bits(v)})==3 for v in V)
    def cost(i,X):
        return {psi[j] for j in bits(X&N[i])}&L[i]
    def valid(X):
        return all(len(cost(i,X))<=pc(D[i]&X) for i in range(30) if not X>>i&1)
    A=0
    P=[0]
    for step in steps:
        t,*S=step.split()
        A|=sum(1<<codes.index(a) for a in S)
        assert valid(A)
        P.append(A)
    assert A==(1<<30)-1
    assert all(sum(psi[j] in L[i] for j in bits(N[i]^(1<<i)))>=3
               for i in bits(A))
    # Maximal simultaneous batches for the prescribed two-colour prefix.
    target=P[3]
    assert all(len(cost(i,target))<=2 for i in bits(A^target))
    X=0
    seq=[]
    while X!=target:
        old=X
        for t in [0,1]:
            B=sum(1<<i for i in bits(target^X) if psi[i]==t)
            while B:
                Y=X|B
                bad=[i for i in bits(A^Y) if len(cost(i,Y))>pc(D[i]&Y)]
                if not bad:break
                Z=B
                for i in bad:
                    assert t in cost(i,Y)-cost(i,X)
                    B&=~N[i]
                assert B!=Z
            if B:
                X|=B
                assert valid(X)
                seq.append((t,pc(B)))
                break
        assert X!=old
    assert seq==[(0,1),(1,7),(0,6)]
    print("H20 prefix found",seq,"five scheduled rounds verified")

check20()
print("PASS")
```
