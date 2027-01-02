# 双向插入的遗憾值，怎样从同一份起点读回完整染色

2026-12-27 · 双端遗憾与空边传播原任务 · 内部研究稿 V1

固定首尾、从两侧插入及借用退出博弈遗憾值的设想来自陈冯鹏宇。以下匹配判据、手证与程序由 AI 辅助完成。文末附完整 Python 代码，单份 Markdown 可独立复算。

**回答。** 可以让遗憾对联合概率线性，并在一部分图上用它迫使零遗憾分支存在。把必须同时决定的边放在同一张局部表里，先沿树拼好，再数树外还有几条边的两端意见不同。在这棵树产生的真实联合分布下，若该数的期望小于 1，就能取到完整解。预先固定一组互不相邻的候选边时，还有一个更强的结论，连概率取整的误差都能消掉。**尚未证明一般三列表输入必有满足条件的起点。**

| 要核查的问题 | 结论 |
|---|---|
| 只改变旧色或新色为同一个指定色的边，能否完全搜索 | §2 同一份起点上的充要判据。§3 严格增大已选集合，所有分支有限 |
| 固定一组互不相邻的候选边，能否用线性约束保证成功 | §4 正质量支持可以同时选用。最小未修好数无整数间隙，逐轮删除可求得 |
| 候选边之间允许冲突，怎样从两端插入 | §5 沿树传递概率，树外逐条检查。每个连通分量至多有一个独立圈时可精确判定 |
| 全图有匹配分布，每条旧边也有局部成功分布，单边概率吻合，够不够 | §6 五棱柱手证否定。即使候选边在原图中只排成一条路，仍会误判 |
| 普通三色见证起什么作用 | §7 无需预知列表解即可构造一批起点，另两行提供候选匹配。§8 明确还缺的存在性 |

## 1　先定两端，再处理同一份中间记录

在有限无自环多重图 $G$ 上按身份区分边，$L(i)$ 为静态列表。普通边染色的行号不是真色。取不相邻边 $e,h$，先定 $e=c,h=a$。左边读入一份 $G-h$ 的正常列表解 $X$，其中 $X(e)=c$。右边把 $h=a$ 作为必须实现的条件，沿两端把由它引起的变化往内传。整个过程中锁住 $e$。反向也可从 $G-e$ 的解开始，交换两端角色。任一方向读回的解都同时满足两个端色，删掉相应端边就得到原来两棵树在同一个中间点的见证。某侧没有起点时不能在该侧归一化。

给定一份 $X$ 时只考察下述受限变化。若在整棵左树上取所有合法起点，则该端色对能拼当且仅当有一份起点能通过。必要方向可直接删去完整解中的 $h$。这一方向没有提供找到好起点的证明。以下判据的用途在于能从**本来不能直接补边**的记录出发，独立证成某一格。未固定额外锚点时，删去锁边条件即可。第 6 节和第 7 节的行起点用另一种初值，分别注明。

### 查新与方法来源

本轮先查了 arXiv 的 list edge coloring / colouring、三正则、Kempe 换色、路径、预染延拓、概率与双向搜索，查过组合数学目录、[Palomar 近期登记](https://data.palomar-registry.org/recent.json)及关键词、GitHub 和相关稿件。核对了[一般离线 Lean 题面](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean)仍有占位，[Catlin 八点图入口源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)给出在线和静态分离。所查范围未发现解决一般静态目标或本轮存在性缺口的证明。OpenAlex 遇到 429，部分搜索有验证页或链接失效。未重编外部项目，不主张检索穷尽或方法新颖。

- [Otte，v1，页 9、11–12，§1.3、§§2.2–2.3](https://hexagonmath.org/pdf/2612.02039v1#page=9) 分开记录守约与偏离收益，二者到达尾部的权重可不同。其严格改进另用活跃均衡步和排除等号的条件。§3 分开记当前未解决数、最终失败质量与尚未停止的质量，不从平均守恒推下降。
- [Moustakas，v1，页 4–5，式 (2.4)–(2.6)、(3.3)–(3.4)](https://hexagonmath.org/pdf/2612.02177v1#page=4) 固定一段后，仿射续值可复合，偏离选择另取最大值，势函数还包括吸收奖励。§5 固定转移后先做线性传播，把能否选好起点和分支分开处理。
- [Cardozo，v1，页 15–16，附录 B 式 (15)–(16)](https://arxiv.org/pdf/2612.27767v1#page=15) 显式控制未吸收的尾部。§3 用新增边数限制未决质量，§5 用整数分歧的阈值把概率估计转成有限见证。三篇原文均对照本地 PDF，未使用博弈的存在性定理。
- [Kolman–Koutecký，有限树宽约束满足问题的扩展表述](https://arxiv.org/abs/1502.05361)提供按交界一致性拼接的背景。§5 直接证明本题所需的树上情形。未假定原图树宽有界。[Cranston–Rabern](https://arxiv.org/abs/1507.05600) 的双色可修复性提供比较，本文允许不同旧边采用不同替代色。

**在线检查**　先读取整套原表和一份起点，才能决定哪些边能改成指定色、哪些方案应删除。过程中能重染已用边，不能给 $G_8$ 在线三可涂策略。

**核定向检查**　证明只用匹配、同一记录的颜色和有限树上的条件概率，不假定线图存在预算内的核完美定向。

**DP 检查**　指定色须在两端同名，阻挡集用同一个真色定义，普通行的余偶圈还要交替使用同一对颜色。任意对应会破坏这些步骤。

## 2　同一份起点上的精确修补判据

固定真色 $a$。$X$ 在已染边上正常，可以有一条未染边 $h$，写 $H=\{h\}$，无空边则 $H=\varnothing$。要求 $a\in L(h)$（若有）。记

$$
 A=\{i:X(i)=a\},\qquad D=\{i\in A:a\notin L(i)\}.
$$

除 $D$ 和 $H$ 以外全部遵守原表。$A$ 是匹配。允许锁定一批已经合法的边 $P$，令 $N(i)$ 为与 $i$ 共端点的其他边集合。我们只允许每条发生变化的已染边旧色或新色至少一个是 $a$，空边须填 $a$。全程只比较初值与终值，多条边可同时改变。把可以新取 $a$ 的边记作

$$
 U=\{j\notin A\cup P:a\in L(j)\}.
$$

给一个匹配 $H\subseteq S\subseteq U$，准备让 $S$ 全部取 $a$。必须离开 $a$ 的旧边为

$$
 T(S)=D\cup\{i\in A:N(i)\cap S\ne\varnothing\}.
$$

对 $i\in A$ 定义可替换颜色

$$
 F_i(S)=(L(i)\setminus\{a\})\setminus
 \{X(j):j\in N(i)\setminus S,\ j\notin H\}.
$$

对锁住的旧边约定 $F_i(S)=\varnothing$，即不许它离开 $a$。令

$$
 R(S)=\sum_{i\in T(S)}[F_i(S)=\varnothing].
$$

**引理 1。** 在这一变化规则下存在完整修补，当且仅当存在上述匹配使 $R(S)=0$。

**证明。** 给定终值，取新变为 $a$ 的全部边作 $S$。它们互不相邻。每条 $T(S)$ 中的边必须改成另一原表色。其邻边没有其他旧 $a$ 边，且在 $S$ 外的已染邻边保持不变，所以该色属于 $F_i(S)$。反过来，先让 $S$ 取 $a$，保留 $A\setminus T(S)$，逐条给 $T(S)$ 选任一可替换色。因为 $A$ 本身是匹配，这些选择互不相扰。其余边保持原色，得到同一份正常列表解。证毕。

$R(S)$ 是当前计划还有几条旧边无色可换。它不表示最少剩余步数。$F_i(S)$ 随 $S$ 增大只会扩大，但新触及的旧边也可能变多。因此不能把 $R$ 当作每步必降的量。

## 3　由两端插入，直到读回或明确失败

从 $S=H$ 开始。若 $R(S)=0$ 就读回。否则按固定顺序挑一条未解决旧边 $i$。若它被锁住，此支失败。对每个 $b\in L(i)\setminus\{a\}$，计算

$$
 W_b=\{j\in N(i)\setminus S:X(j)=b\}.
$$

仅保留 $W_b\subseteq U$ 且 $S\cup W_b$ 仍为匹配的选择。把 $W_b$ 同时插入，重复计算。不同选择若到达同一个新集合可以合并。没有选择时该支失败。

**完整性。** 未解决意味着每个备选 $b$ 都有非空阻挡集。若某成功集合 $S^\star$ 包含当前 $S$，取 $b\in F_i(S^\star)$，则所有仍占 $b$ 的邻边都必须在 $S^\star$ 中。这个孩子不会被删。归纳可知任取处理顺序都保留至少一条通向成功的分支，只要这样的扩张原来存在。固定 $X,a,H,P$ 后，历史中没有锁死过某条旧边的具体替代色，所以同一个 $S$ 的后续条件完全一致。

**终止与两端。** 每次插入使 $|U|-|S|$ 严格下降，至多插入 $|U|-|H|$ 次。$W_b$ 在旧边两端各至多一条。未接触 $S$ 的初始违规可能同时向两端出发。已接触 $S$ 时，任何合法插入只能从尚未占用的一端出去，最多新触及一条旧边。已解决的旧边不会重新失去替代色。特别地，只有一条空边而 $D=\varnothing$ 时，$R$ 起始至多为二且不增。二度点旁直接补不成时，三条邻边恰好各占一个原表色，指定任何一个表色都只触及一条旧边，故 $R$ 至多为一。即使搜索全程都停在一，也不会有无限循环。状态数上界仍可达 $2^{|U|}$。

**概率。** 在当前可用的不同孩子中等概率选择，死端算失败。用 $m$ 表示到达质量，$p$ 表示从该状态出发的最后成功概率，$q$ 为上述转移。成功叶、失败叶分别赋 $p=1,0$。有

$$
 m_{t+1}(S')=\sum_S m_t(S)q(S,S'),\qquad
 p(S)=\sum_{S'}q(S,S')p(S')
$$

（后式限非终端，前式可令终端自留）。任一层的平均当前遗憾为 $\sum_S m_t(S)R(S)$。成功、失败、未决质量之和为一，达到深度上界后未决为零。每个合法孩子都有正概率，故 $p(H)>0$ 恰等价于受限修补存在，无需预先知道成功叶。不同动作顺序或取样法会改变数值。这个递推本身没有迫使 $p(H)>0$。

### 一个可直接保证成功的回路条件

令 $h=pv$，$p$ 度二，另一边 $x=pu$ 在一份删边解中取 $a\in L(h)$，$v$ 处未用 $a$，没有其他违规和锁边。在简单次三度图上假设能从 $u$ 沿一个简单圈走回 $u$，圈避开 $p,v$，依次为

$$
 j_0,i_1,j_1,\ldots,i_t,j_t,
$$

其中 $t\ge1$，$i_s$ 是旧 $a$ 边，$j_s$ 允许改成 $a$ 且旧色为 $b_s\ne a$。要求 $b_0,b_t\in L(x)$，且对每个 $s\ge1$，$b_s\in L(i_s)$，在 $i_s$ 接触 $j_{s-1}$ 的一端，除 $j_{s-1}$ 外没有另一条占 $b_s$ 的边。这正是沿圈前进时打算用下一条边的旧色所需的局部条件。

**结论。** 可以补回。因为 $j_0,j_t$ 在 $u$ 相邻，$b_0\ne b_t$。取最大的 $s$ 使 $b_{s-1}\ne b_s$。从反向选 $S=\{h,j_t,\ldots,j_s\}$。它是匹配，给 $x$ 用 $b_t$，给 $i_s,\ldots,i_t$ 都用 $b_t=b_s$。在 $i_s$ 的前端，$j_{s-1}$ 不占这色，另一邻边也不占。后续旧边两侧的同色阻挡都已选走。所选 $j$ 只触及这些旧边和 $x$，故由引理 1 成功。这里必须保留简单圈、避开两点和局部用色条件。若中途重复触及旧边或出口占了已经用过的点，不能照搬反向截取，也没有用未经证明的折返计数。

## 4　固定候选匹配时，线性约束可以直接读回

预先给定匹配 $B\subseteq U$，只允许 $S\subseteq B$。例如取普通分解的另一行与 $U$ 的交。这个限制不规定原普通行最终用了多少种真色。以下计算允许部分要求暂时未达成，故定义 $F_i$ 时始终略去初始空边。

### 4.1　从大到小删除

令 $S_0=B$。反复执行

$$
 S_{n+1}=S_n\setminus\bigcup_{i\in A:F_i(S_n)=\varnothing} N(i)
$$

直到不变，记结果为 $S_\infty$。每轮有变化就少至少一条候选边。令

$$
 \rho_B=|H\setminus S_\infty|+\sum_{i\in D}[F_i(S_\infty)=\varnothing].
$$

**引理 2。** $\rho_B$ 是在不引入任何新违规的前提下，未完成原要求数的最小值。原要求分别是填入每条空边、让每条违规旧边离开 $a$。存在使用 $B$ 的完整修补当且仅当 $\rho_B=0$。

**证明。** 任一可行的部分修补都要给接触其新选集合 $S$ 的旧边找到替代色。若 $S\subseteq S_n$，则 $F_i(S_n)=\varnothing$ 蕴含 $F_i(S)=\varnothing$，所以 $S$ 不包含本轮删除的任何边。归纳得 $S\subseteq S_\infty$。在稳定集合上，每条接触它的旧边都有替代色。对未接触的违规旧边，也把能换的全部换掉，彼此不干扰。换不了的保留原违规，没选入的空边保持空白。于是正好剩下 $\rho_B$ 项。任一子集能完成的要求都已在这里同时完成。证毕。

### 4.2　为什么可以使用小数

每条 $j\in U$ 设 $0\le z_j\le1$，表示新取 $a$ 的份额，$B$ 外固定为零。每条旧边 $i$ 和 $b\in L(i)\setminus\{a\}$ 设 $w_{ib}\ge0$，令 $t_i=\sum_b w_{ib}\le1$。锁住的旧边规定 $t_i=0$。对 $U$ 外的已染非 $a$ 边也写 $z_j=0$。施加

$$
 \begin{aligned}
 z_j &\le t_i &&(i\in A,\ j\in N(i)\cap U),\\
 w_{ib} &\le z_j &&(i\in A,\ j\in N(i),\ X(j)=b).
 \end{aligned}
$$

最小化线性遗憾

$$
 \mathcal L=\sum_{h\in H}(1-z_h)+\sum_{i\in D}(1-t_i).
$$

**引理 3。** 最小值正好为 $\rho_B$。取任意可行小数解，把所有正的 $z_j$ 同时变为 1，所有正的 $t_i$ 各选一个正的 $w_{ib}$ 用足 1，其他选项归零。仍可行，目标值不会增加。

**证明。** 正 $z_j$ 的支撑包含于同一个匹配。第一组约束保证受影响的旧边都有正 $t_i$。任何正的替代选项所需移走的全部邻边，由第二组约束同时处在这个支撑里。因此每条旧边独立任选正项就够。整数读回与 §4.1 的部分修补互相给出同样的代价，故最优值相等。证毕。

这只证明上述目标和非负加权版本没有整数间隙，不宣称整个多面体的每个顶点都整数。若手头只有一个可行小数点，甚至只要所有原要求都有正的完成份额，就能同时完成。候选不固定时，仍成立的充分条件是**这个点的全部正支撑互不相邻**。仅要求 $z$ 是若干匹配的凸组合无法使用该取整法，见 §6。

## 5　候选边相邻时，先接树，再核对树外的两端

### 5.1　用局部表保留真正需要的联合信息

把旧 $a$ 匹配的每条边 $i$ 收成一个点，仍记住它的两个原端点。未被 $A$ 覆盖的原顶点各自成为一个点。只保留 $U$ 中的边，得到多重图 $K$。每条候选边对应一个二进制选择，1 表示新取 $a$。若它与旧边平行，收缩后成为环，两个接口共用同一位，在本点一次处理。平行的不同候选边始终分开。

每个点 $v$ 的模式 $r$ 是对其关联候选边的完整零一赋值。以下要求只需读 $X,L$。

1. 每个原端点至多选一条。空边的位必须为 1。
2. 若 $v$ 来自旧边 $i$，当 $i\in D$ 或有位取 1 时，须有 $F_i(S_r)\ne\varnothing$。这里 $S_r$ 是本模式选中的边。$F_i$ 只看这些相邻位。若为锁边，此要求自动禁止迫使它离色的模式。
3. 同一候选边在两张模式表中必须取得相同的位。

前两条生成局部表，第三条负责拼接。三列表、最大度三时，每条旧边每端至多两条候选，故至多 $3\cdot3=9$ 个模式。未覆盖点至多四个。由引理 1，一套模式全部相容恰好给出一个成功集合。表中无需写入尚未知晓的整图扩张。

**树上的线性约束。** 在各点模式上放非负质量 $\mu_v(r)$，每点总量一。对每条连接两个不同点的候选边，要求两侧位为 1 的质量相同。若 $K$ 去掉局部环后为森林，这就足以得到真正的修补。任选正质量根模式。沿任一树边向下，父侧已选位在子侧有同样的正质量，因此可以选一个符合它的正质量子模式。各子树互不相交，递归即得全体相容。无需随机独立假设。反向由真实解取点质量即可。

**双端的实现。** 先去掉若干边的跨点一致要求，保留生成森林 $T$。删边的两个接口仍在各自的模式里，绝不能把接口直接抹去。沿树边从两侧反复删去在对面找不到同位模式的记录，直到稳定。若有空表，此起点在原规则下失败。否则树上可以从任一剩余模式开始。若想先固定两个端点，可先把端色、锁边和已选条件写入两边的表，再从两端往中间传递各自仍容许的模式，最后组合。若出于计算另固定了某条边的某一位，失败只排除这一位。

### 5.2　不查整图解就能算的线性阈值

每个树根从剩余模式均匀选择。向下给定父侧位后，在子点能接该位的剩余模式里均匀选择。这个取样过程给树上每份相容记录正质量。给定传统的双端分布也可以用同样的条件取样，只需保证树上的一致性。此处连通分量之间独立取样是主动构造。**候选边两端的位一般不独立。**

给一份树记录，定义遗憾

$$
 Z=\sum_{j=uv\notin T}[r_u(j)\ne r_v(j)],\qquad
 \Delta=\mathbb E Z=\sum_{j\notin T}\delta_j .
$$

求和略去在局部已核对的环。$\delta_j$ 是这一对位的联合分布中 $01$ 与 $10$ 的质量之和。对给定转移，沿 $u=v_0,\ldots,v_d=v$ 的唯一树路，设 $Q_{kl}$ 是从点 $k$ 的模式到相邻点 $l$ 模式的条件转移矩阵，$\mu_u$ 为传播所得边缘分布。若树路逆着根方向，按实际联合分布反向条件化，不能直接把条件矩阵转置。具体地，接边为 $e$，则

$$
 Q_{kl}(r,s)=
 \frac{[r(e)=s(e)]\mu_l(s)}
 {\sum_{s':s'(e)=r(e)}\mu_l(s')}.
$$

只用正质量的行。其依据是给定该位后，切开的两侧在此构造下独立。于是

$$
 J_j=\operatorname{diag}(\mu_u)\,Q_{v_0v_1}\cdots Q_{v_{d-1}v_d},
 \qquad \delta_j=\sum_{r,s}J_j(r,s)[r(j)\ne s(j)].
$$

也可从两端分别保留起始位 0 或 1 的质量向量，传到中点 $m$。若得到 $l_b(t)=\Pr(r_u(j)=b,r_m=t)$ 和 $r'_c(t)=\Pr(r_v(j)=c,r_m=t)$，对 $\mu_m(t)>0$ 的项累加 $l_b(t)r'_c(t)/\mu_m(t)$ 即得端位联合概率。相接使用给定中点模式下的独立性。矩阵固定时各步对输入质量线性，拼接两个可变向量是双线性的，求条件概率也有归一化。未把整个选树与选概率的问题称为线性规划。

**引理 4。** $\Pr(Z=0)\ge 1-\Delta$。特别地 $\Delta<1$ 时有一份完整修补。若每个连通分量至多有一条树外边，则逐分量检查 $\delta_j<1$ 是存在修补的充要条件，前提是上述局部表未清空且采用全支持取样。

**证明。** 逐枝有 $[Z\ge1]\le Z$。$Z=0$ 时所有边一致，按 §5.1 和引理 1 读回。只有一条树外边时 $Z$ 在该分量上为零一值，故成功率恰为 $1-\delta_j$。不同分量的成功记录可并用。证毕。

这还给出确定性选法。依次固定一个仍有正概率的模式，重新计算条件期望，选不超过原值的孩子。父值是孩子值的加权平均，所以若初值小于一，最后整数值只能为零。对于本文的均匀子模式取样，条件化时须保留原有路径权重，可在树上对子树权重求和，不能重新随意均匀抽样。

**直接的必要条件。** 在假想无解图的每一份起点和每个指定色上，若树表都未清空，任取上述森林和取样，必有 $\Delta\ge1$。若每个分量至多一个独立圈，必有一个分量的某条树外边两端在全部树记录中都相反。更一般地，可固定所有树外边的共同位再精确检查森林，最多 $2^{|E(K)|-|V(K)|+c}$ 种取法，$c$ 为连通分量数，此处先去掉局部环。这个界无需假设一般图有少量圈。

## 6　五棱柱上，什么信息可以丢，什么信息不能丢

沿用项目[交界递降稿 §4](LECC_TWO_COLOUR_DESCENT.md)的图和原表。每边的表从 $1234$ 去掉一个数字，按下列顺序记录。

~~~text
边序          01 12 23 34 40  56 67 78 89 95  05 16 27 38 49
原表漏色      33413 22221 22241
普通三色见证  23213 23213 11132
~~~

### 6.1　两端只剩一次核对

把漏色串暂改成 33413 44441 44441。取 $a=2$，改表解 $X=$ 14242 13212 32133。用原表计算，旧 2 边依次为 $23,40,78,95,16$，其中 $78,16$ 违规。按附录的树次序，只留 $01$ 的两端暂不要求一致。根为旧边 $23$。删除树上不相容模式后，各旧边的可能模式如下，表内写所选邻边。

| 旧边 | 剩余模式 |
|---|---|
| 23 | $\{12,38\}$ |
| 40 | $\varnothing$ 或 $\{01\}$ 或 $\{01,49\}$ |
| 78 | $\{38\}$ |
| 95 | $\varnothing$ 或 $\{49\}$，须与 40 在 49 上一致 |
| 16 | $\{12\}$ |

旧边 $16$ 一端永远不选 $01$。旧边 $40$ 的三个模式在给定父位后等概率，恰有一个也不选 $01$。故 $\Delta=2/3$，成功率为 $1/3$。取 $S=\{12,38\}$，旧边 $23,78,16$ 分别改成 $3,4,4$，得到 12342 13412 34123。固定只换 2 与 4 做不到，$16$ 只能换成 4，迫使 $12$ 取 2，继而 $23$ 必须离开 2，但原表不含 4。

改表的另一份解 14232 13232 32114 用相同树序时，$01$ 两端必然不同，$\Delta=1$ 且修补失败。按原表枚举共有 270 解，改表 198 解。其中 162 份可只交换 2 和 4 或无需变动，另有 20 份能通过本稿的规则，剩 16 份仍失败。这里比较固定起点。同期[分组选解稿](LECC_TWO_COLOUR_LIFT.md)在这张图上另有直接选解方法。

### 6.2　局部期望全为零仍可能没有全局修补

仍用上面的原表。令 $M=\{34,89,05,16,27\}$，它是所列普通见证的第一行。临时把 $M$ 全取 $2$，另两行避开 $2$，取

$$
 X=\text{41321 41323 22214}.
$$

这是正常赋色，行外全部遵表。$A=M$，$D=\{89,05,16,27\}$。可新取 2 的边 $U$ 恰沿一条简单路排列，依次是 $38,23,12,01,40,49,95$。给下列两个匹配各一半概率

$$
 S_0=\{01,23,49\},\qquad S_1=\{12,40,38,95\}.
$$

每条候选边的选中概率都是一半。再给每条旧边下列两个局部模式各一半概率。括号中是替代真色。

| 旧边 | 局部模式甲 | 局部模式乙 |
|---|---|---|
| 34 | $\{38,49\}$（4） | $\{23,40\}$（3） |
| 89 | $\{49\}$（4） | $\{95,38\}$（1） |
| 05 | $\{40\}$（1） | $\{01,95\}$（3） |
| 16 | $\{12\}$（3） | $\{01\}$（3） |
| 27 | $\{23\}$（4） | $\{12\}$（4） |

各行都遵守两端互斥，列出的替代色不会与留下的邻边冲突。每一位的局部边缘与上面的全局匹配分布完全一致。甚至同一个原顶点上的选择分布也一致，因为该点至多选一条，单边概率决定整个顶点的零选或单选分布。因而只要求这些局部概率的线性模型能取到零遗憾。

**却不存在一份同时成功的匹配。** 旧边 $89$ 要离开 2，只能选 $49$ 或 $38$。若想换成 3，还得选 $78$，而它不在 $U$。旧边 $05$ 只能靠 $40$ 或 $95$，换成 4 需要不在 $U$ 的 $56$。选择 $49$ 会同时挡住 $40,95$，故必须选 $38$。这又碰到旧边 $34$，其余表色 3 和 4 分别需要 $23$ 和 $49$。$23$ 与 $38$ 相邻，$49$ 已排除，矛盾。

还可以直接定位哪一项联合概率丢了。边 $34$ 的两个局部模式给出 $\Pr(38,49\text{ 同选})=1/2$，边 $89$ 的两个模式却给出同一事件的概率为零。单边概率完全一致也掩盖了这处矛盾。**局部模式未必来自同一份匹配分布。** 收缩旧行后，原来那条路产生了多个独立圈。这个例子没有否定更强的联合约束。

附录检查了全部 34 个候选匹配。保持这张图、原表、$M$ 和 $a$ 不变，余下两行避开 2 有 20 份起点，其中 13 份可修补。例如 14124 13124 22233 可改成 12124 13142 34433。按 §5 的固定树法，这一份 $\Delta=1$，成功率仍有 $9/32$，说明多圈时严格小于一仅是充分条件。上面的失败起点在同一树法下 $\Delta=71/36$，成功率为零。**这个例子只否定给定起点上用局部边缘保证修补的推断。**

## 7　普通分解与缺度点的实测

### 7.1　普通分解提供了什么

在三正则 Class-1 多重图上取一份普通三边染色，选一行 $M$ 和真色 $a$，先让整行临时取 $a$。余下两行是偶圈并，逐边去掉 $a$ 仍有至少两项。若同表可交替，否则取相邻异表，选其中一张独有的色开头，沿远离另一张的方向贪心，最后一张不含首色。平行二圈也可处理。因此不用预知完整原解就能制造起点。$D$ 恰为这行缺 $a$ 的位置。对另两行之一 $N$，取 $B=N\cap U$ 可用 §4。允许候选跨行时可用 §3 或 §5。最后旧行替代色没有总数限制，与[行用色稿 §§1–3](LECC_ROW_PALETTE.md)相容。

这给假想坏表一个联合必要条件。**对每个**普通分解、行 $M$、真色 $a$ 和**每份**余圈合法起点，取任何候选匹配都必须有 $\rho_B\ge1$。若只取另一普通行作候选，这个条件还可能漏掉跨行修补。

按[行用色稿 §4](LECC_ROW_PALETTE.md)的另一种极小性，在固定图和有限色域中对坏三表、普通行、真色取最小缺口 $r$，上面的偶圈构造给出 $r>0$。任取缺 $a$ 的一条行边 $i$，给它换入 $a$ 并删去一项。新表缺口降为 $r-1$，所以有解，且每份新解都在 $i$ 处用 $a$。这些起点满足 $D=\{i\}$，但 $A$ 未必是普通行。对此处每一份起点，若原表真的坏，则 §4 即使用任意预留匹配也必剩下这一项。**只要找到一个成功起点或一个 $\Delta<1$ 的树分布即可矛盾。** 本文没有假设这种极小性同时满足点数极小、缺度或交界计数最小，也没有取得所需的全称存在性。

### 7.2　固定普通行会漏掉的解

~~~text
G8 边序   01  12  20  03  14  25  36  46  56  37  47  57
原表     123 134 234 123 124 234 124 234 134 123 134 124
~~~

取 $M=\{01,25,36,47\}$，$a=1$。只有 $25$ 的表缺 1。余下是一个八圈，两种交替行分别为 $\{12,03,46,57\}$ 与 $\{20,14,56,37\}$。余圈避 1 有 15 份起点。12 份可借其中一个普通行修补，另 2 份需要跨行，1 份完全无法按指定色修补。

例如 134221143312 只有一份符合变化规则的终值 314123241312，新增 1 的边恰为 $\{12,03,56\}$，横跨两行。起点 143221143312 则完全失败。换成 132321143214，只需在第一种行里新增 $57$，可得 132324143231。这里固定的 $M,a$ 有一处缺口，未声称这张有解表达到坏表极小值。

### 7.3　缺度点旁的一个真实补回

用[普通分解续稿 §2](LECC_HOLE_DECOMPOSITION.md)的 13 点图，按下列顺序列边。用普通色串作见证。取 $p=8,h=58$，$8$ 度二，$5$ 度三。

~~~text
边序    16 02 34 05 47 12 36 15 67 04 58 78 (2,9) (3,10) (9,11) (11,10) (9,12) (12,10)
普通色  112212332313311223
初始解  1112222334-1331221
终值    113212233412311223
~~~

仅 $34,04$ 用表 $134$，其余用 $123$。图简单、无三角形，每点至多四色。初始解中 $78,05,15$ 正好各挡一色，不能直接补。指定 $h=1$，另可锁住不相邻的 $16=1$。选 $S=\{58,47,(3,10)\}$，旧 1 边 $78,34,(12,10)$ 分别转为 $2,3,3$。这三个新增位置同属所列普通见证的第一行。擦掉补回的 $58$，在同一套原表上得另一份删边解，此时 $78,05$ 跨端同取 2，正好实现原目标的跨端重复。**从这一份初值可以证明零遗憾存在。**

不另锁边时，按 §3 每次只在合法新增集合中均匀选择，第一步可走 $47$ 或 $67$，走 $47$ 后只有 $(3,10)$ 还能合法插入，走 $67$ 则失败，成功率 $1/2$。按 §5 的树取样成功率为 $1/80$。两种取样分布不同。任何只用目标色与一种其他色的修补均无法从这份起点成功，见附录逐解检查。

**同图原始同表对照。** 把表全部改回 $123$，初始解取 1112222333-1331221。这时即使允许先任选另一个中心色 $d$，每条变化的已染边旧色或新色为 $d$，最后再给空边任选合法颜色，也无法一步完成。附录比较了全部 24 份完整解。该图有普通三色见证且所有边同表，删任何一边都有解。这否定了从任意给定删边解出发的一次修补保证，保留了换起点的可能。

### 7.4　其余固定检查

以下四列按从左到右首次满足的条件互斥计数。每份删边解可以自行选一种补色。双色一栏允许任一第二色。最后一栏限本稿规定的变色方式。

| 图与空边 | 完整解 | 删边解 | 直接补 | 新增双色成功 | 新增多色成功 | 围绕补色仍失败 |
|---|---:|---:|---:|---:|---:|---:|
| 同表 $K_4$，23 | 6 | 6 | 6 | 0 | 0 | 0 |
| 同表 $G_8$，14 | 12 | 12 | 12 | 0 | 0 | 0 |
| §7.2 异表 $G_8$，14 | 263 | 322 | 225 | 92 | 4 | 1 |
| 13 点同表，58 | 24 | 72 | 24 | 12 | 0 | 36 |
| §7.3 13 点异表，58 | 144 | 296 | 144 | 108 | 36 | 8 |

异表 $G_8$ 的剩余起点 2143-3234142 若允许另选中心色 1，再给 14 填 4，可得 214143234312。13 点异表最后 8 份也能另选中心色，同表最后 36 份仍失败。

锁端测试另作。$K_4$ 全表 123 的 $01,23$ 只允许同色。全表 $G_8$ 的 $03,14$ 只允许异色。固定 $03=1$，删 $14$ 的四份起点中，目标 2 的占用位有两份 $00$、两份 $11$，目标 1 则全为 $11$。五边图 $01,12,23,34,15$ 固定 $01=3$ 后，令 $12,34$ 同取 1 或同取 2，与分别取 1、2 或 2、1，两组均匀分布的逐边边缘相同，直接补 $23=1$ 的成功率分别为 $1/2,0$。这项只看直接补。脚本也按身份检查了平行边。

## 8　停止位置与核验范围

原目标在二度点旁只需取得一份真实删边解，使三条邻边有一条用了空边表外色，或有一次表内跨端同色。以上例子确实能做到一次。对一般输入仍缺

$$
 \exists X\in\operatorname{Col}_L(G-h),\quad
 \exists a\in L(h),\quad
 \exists H\subseteq S\subseteq U(X,a)\text{ 为匹配},\quad R_X(S)=0 .
$$

这里不预先锁定不可用的端色。允许任意起点时，上式与完整解存在等价，因此本身没有缩小主问题。两次尝试分别卡在怎样选出可行的候选匹配，以及怎样让多条树外边在同一记录中同时一致。§6 否定单靠边缘一致的推理，§7 否定任取起点的加强。两者都未排除所有起点同时受阻的假想坏图。按原任务在这里停止，不扩算随机图阶。

手证为候选 B / V1，限定方法的反例 C / V1，固定数据 D / V1。未独立外审或 Lean 验收。没有解决三列表全称命题或一般 LECC。与 [B 组分块插值](../B_COMPONENT/B_POSITIVE_2026-12-26.md) 一样，最终需要同一份真实接线。这里用非负概率核对相容性，未解决该稿的全图非零性。

## 附录　完整代码

在项目根目录运行 `python A53/check_two_ended_repair.py`，或把下方代码单独保存后用 Python 3.11 运行。只用标准库，不加 `-O`。应以 OK 结束。直接枚举器按顶点已用色生成完整解，与逐步插入、预留匹配删除分别比较。树上另以有理数核对路径转移和树叶枚举。前者算 $\Delta$ 不需要完整解，枚举仅用作小图自查。不同检查共用图表输入，部分共用邻接和读回代码。程序没有独立审查手证或验证任意规模实例。

~~~python
"""Python 3.11, standard library. Run without -O. All edges have distinct indices."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product

def solutions(E, L, hole=None):
    # Full-colouring oracle, with per-vertex colour sets and no repair rules.
    used = defaultdict(set)
    z = ['-'] * len(E)
    def visit(i):
        if i == len(E):
            yield ''.join(z)
            return
        if i == hole:
            yield from visit(i+1)
            return
        u, v = E[i]
        for c in sorted(set(L[i]) - used[u] - used[v]):
            z[i] = c
            used[u].add(c)
            used[v].add(c)
            yield from visit(i+1)
            used[u].remove(c)
            used[v].remove(c)
            z[i] = '-'
    return list(visit(0))

def neighbours(E):
    return [{j for j, f in enumerate(E) if j != i and set(f) & set(e)}
            for i, e in enumerate(E)]

def repair(E, L, x, a, h=None, pins=()):
    adj = neighbours(E)
    I = set(range(len(E)))
    A = {i for i in I if x[i] == a}
    D = {i for i in A if a not in L[i]}
    H = {h} if h is not None else set()
    P = set(pins)
    U = {i for i in I - A - P if a in L[i]}
    assert H <= U and all(x[i] in L[i] for i in I-D-H)
    assert all(x[i] != x[j] for i in I for j in adj[i])
    def free(i, S):
        if i in P:
            return set()
        return set(L[i]) - {a} - {x[j] for j in adj[i]-S}
    def matching(S):
        return all(not adj[j] & S for j in S)
    def read(S):
        y = list(x)
        for j in S:
            y[j] = a
        for i in A:
            if i in D or adj[i] & S:
                if free(i, S):
                    y[i] = min(free(i, S))
                else:
                    assert i in D and not adj[i] & S
        assert all(y[j] == x[j] for j in P)
        return ''.join(y)
    @cache
    def walk(S):
        # Return exact success probability and one successful readout.
        B = {i for i in A if (i in D or adj[i] & S) and not free(i, S)}
        if not B:
            return Fraction(1), read(S)
        i = min(B)
        children = set()
        if i not in P:
            for b in set(L[i])-{a}:
                W = {j for j in adj[i]-S if x[j] == b}
                assert W
                if W <= U and matching(W | S):
                    children.add(S | W)
        if not children:
            return Fraction(0), None
        vals = [walk(T) for T in sorted(children, key=sorted)]
        return (sum(p for p, _ in vals)/len(vals),
                next((y for p, y in vals if p), None))
    def prune(N):
        # N need not contain h. Failure to include h costs one.
        S = U & set(N)
        assert matching(S)
        while True:
            kill = set()
            for i in A:
                if not free(i, S):
                    kill.update(S & adj[i])
            if not kill:
                break
            S -= kill
        loss = len(H-S) + sum(not free(i, S) for i in D)
        return S, loss, read(S)
    return walk(frozenset(H)), prune

def centered(x, y, a):
    return all(s == t or a in (s, t) for s, t in zip(x, y))

def direct_sets(x, F, a):
    return [frozenset(i for i, (s, t) in enumerate(zip(x, y))
                      if s != t and t == a)
            for y in F if centered(x, y, a)]

def rows(E):
    return {frozenset(i for i, c in enumerate(z) if c == '1')
            for z in solutions(E, ['123']*len(E))}

def holes(E, L, h, expected):
    F = set(solutions(E, L))
    X = solutions(E, L, h)
    R = [N for N in rows(E) if h in N]
    assert F and X and R
    cnt = Counter()
    for x in X:
        level = 3
        for a in L[h]:
            (p, y), prune = repair(E, L, x, a, h)
            W = [w for w in F if centered(x, w, a)]
            assert bool(W) == bool(p) and 0 <= p <= 1 and (not p or y in W)
            for N in R:
                S, loss, recovered = prune(N)
                fits = [w for w in W if all(s == t or s == a or i in N
                        for i, (s, t) in enumerate(zip(x, w)))]
                assert bool(fits) == (loss == 0)
                if not loss:
                    assert recovered in fits
            for w in W:
                changes = {c for s,t in zip(x,w) if s != t for c in (s,t)}-{'-'}
                level = min(level, len(changes)-1 if len(changes) < 3 else 2)
            if E == U and x == '1112222334-1331221' and a == '1':
                print('U mixed, probability and witness', p, y)
                assert p == Fraction(1, 2) and len(W) == 2
        cnt[level] += 1
        if level == 3:
            other = any(all(s == t or i == h or b in (s,t)
                            for i,(s,t) in enumerate(zip(x,w)))
                        for b in set().union(*map(set,L)) for w in F)
            cnt['other'] += int(other)
            if E == G and L == J:
                assert x == '2143-3234142'
                assert '214143234312' in F and other
    out = (len(F), len(X), *(cnt[i] for i in range(4)), cnt['other'])
    print('hole', E[h], out)
    assert expected is None or expected == out

def endpoints(E, e, h):
    L = ['123'] * len(E)
    F = solutions(E,L)
    X = solutions(E,L,h)
    Y = solutions(E,L,e)
    for c,b in product('123',repeat=2):
        A = [x for x in X if x[e] == c]
        B = [x for x in Y if x[h] == b]
        Z = [y for y in F if y[e] == c and y[h] == b]
        for V, i, j, a in ((A,h,e,b),(B,e,h,c)):
            ans = [repair(E,L,x,a,i,{j})[0] for x in V]
            assert all(y in Z for p,y in ans if p)
            assert bool(Z) == any(p for p,y in ans)
        if E == K:
            assert bool(Z) == (c == b)
        if E == G:
            assert bool(Z) == (c != b)
            if c == '1' and b in '12':
                bits = Counter(tuple(int(any(t == b and v in E[i]
                               for i,t in enumerate(x))) for v in E[h]) for x in A)
                assert bits == ({(0,0):2,(1,1):2} if b=='2' else {(1,1):4})
                print('pins', c, b, bits)

def prism():
    L, L1 = [[set('1234')-{c} for c in m]
             for m in ('334132222122241','334134444144441')]
    F, X = set(solutions(P,L)), solutions(P,L1)
    stats = [0,0,0]
    R = rows(P)
    for x in X:
        (p, y), prune = repair(P,L,x,'2')
        W = [w for w in F if centered(x,w,'2')]
        assert bool(p) == bool(W) and (not p or y in W)
        two = any(all(s == t or {s,t} == {'2','4'} for s,t in zip(x,w))
                  for w in W)
        stats[0 if two else 1 if W else 2] += 1
        for N in R:
            S, loss, z = prune(N)
            assert (not loss) == any(T <= N for T in direct_sets(x,W,'2'))
            if not loss:
                assert z in W
        if x == '142421321232133':
            assert not two and '123421341234123' in W
        if x == '142321323232114':
            assert not W
    print('prism',len(F),len(X),stats)
    assert (len(F),len(X),stats) == (270,198,[162,20,16])

def ordinary_start():
    M = {0,5,6,10}
    N = [n for n in rows(G) if not M & n]
    # Here the unselected edges form the third perfect matching.
    assert M in rows(G) and len(N)==2
    B = [{'1'} if i in M else set(t)-{'1'} for i,t in enumerate(J)]
    F = set(solutions(G,J))
    X = solutions(G,B)
    vals = [0,0,0]
    for x in X:
        (p,y), prune = repair(G,J,x,'1')
        W = direct_sets(x,F,'1')
        assert bool(p)==bool(W) and (not p or y in F)
        found = False
        for n in N:
            S, loss, z = prune(n)
            fits = [t for t in W if t <= n]
            assert (not loss)==bool(fits)
            if fits:
                assert S == set().union(*fits) and z in F
                found = True
        vals[0 if found else 1 if W else 2] += 1
        if x == '134221143312':
            assert W == [{1,3,8}] and not found
            assert '314123241312' in F
        if x == '143221143312':
            assert not W
    assert '132324143231' in F and '132321143214' in X
    print('ordinary start',len(X),vals)
    assert (len(X),vals)==(15,[12,2,1])

K = '01 02 03 12 13 23'.split()
G = '01 12 20 03 14 25 36 46 56 37 47 57'.split()
J = '123 134 234 123 124 234 124 234 134 123 134 124'.split()
P = '01 12 23 34 40 56 67 78 89 95 05 16 27 38 49'.split()
U = [tuple(map(int,e)) for e in '16 02 34 05 47 12 36 15 67 04 58 78'.split()]
U += [(2,9),(3,10),(9,11),(11,10),(9,12),(12,10)]
LU = ['123']*18
LU[2] = LU[9] = '134'


def gap():
    L = [set('1234')-{c} for c in '334132222122241']
    x,a = '413214132322214','2'
    A = {3,8,10,11,12}
    U = {0,1,2,4,9,13,14}
    assert A in rows(P)
    assert all(x[i]!=x[j] for i,t in enumerate(neighbours(P)) for j in t)
    assert all((c==a)==(i in A) and (i in A or c in L[i]) for i,c in enumerate(x))
    assert U == {j for j,c in enumerate(x) if c != a and a in L[j]}
    adj = neighbours(P)
    M0, M1 = {0,2,14}, {1,4,13,9}
    local = {3:({13,14},{2,4}),8:({14},{9,13}),
             10:({4},{0,9}),11:({1},{0}),12:({2},{1})}
    def good(i,S):
        return sorted(L[i]-{a}-{x[j] for j in adj[i]-S})
    def is_matching(S):
        return all(not adj[j]&S for j in S)
    assert is_matching(M0) and is_matching(M1) and set(local)==A
    for i,(R,T) in local.items():
        assert R|T == adj[i]&U and not R&T
        assert is_matching(R) and is_matching(T)
        assert good(i,R) and good(i,T)
        print(P[i],good(i,R),good(i,T))
    matchings = []
    for bits in product((0,1),repeat=len(U)):
        S = {j for j,b in zip(sorted(U),bits) if b}
        if is_matching(S):
            matchings.append(S)
            assert any((a not in L[i] or S & adj[i]) and not good(i,S) for i in A)
    assert len(matchings) == 34
    F = solutions(P,L)
    assert len(F)==270 and not direct_sets(x,F,a)
    assert repair(P,L,x,a)[0][0] == 0
    B = [{a} if i in A else z-{a} for i,z in enumerate(L)]
    X = solutions(P,B)
    assert x in X and '141241312422233' in X
    assert len(X) == 20 and sum(bool(direct_sets(w,F,a)) for w in X)==13
    assert '121241314234433' in F and centered('141241312422233','121241314234433',a)
    assert '232132321311132' in solutions(P,['123']*len(P))
    assert is_matching(M0) and M0|M1 == U and not M0&M1
    print('local marginals',len(matchings),'global repairs',0)


def tree_bound(E,L,x,a,h=None):
    """Local zero-loss patterns, arc consistency, one tree per component."""
    I = set(range(len(E)))
    A = {i for i in I if x[i]==a}
    U = {j for j in I-A if a in L[j]}
    adj = neighbours(E)
    owner = {v:i for i in A for v in E[i]}
    inc = {i:set() for i in A}
    pair = {}
    for j in sorted(U):
        uv = tuple(owner.get(v,('v',v)) for v in E[j])
        pair[j] = uv
        for node in uv:
            inc.setdefault(node,set()).add(j)
    choices = {}
    for i,J0 in inc.items():
        choices[i] = []
        for bits in product((0,1),repeat=len(J0)):
            R = {j for j,b in zip(sorted(J0),bits) if b}
            if h in J0 and h not in R:
                continue
            # Only enforce conflicts at vertices represented by i.
            vs = E[i] if i in A else [i[1]]
            if any(sum(v in E[j] for j in R)>1 for v in vs):
                continue
            if i in A and (R or a not in L[i]):
                if not set(L[i])-{a}-{x[j] for j in adj[i]-R}:
                    continue
            choices[i].append(R)
    tree = set()
    unseen = set(inc)
    order = []
    for root in inc:
        if root not in unseen:
            continue
        unseen.remove(root)
        queue = [(root,None,None)]
        for i,par,e in queue:
            order.append((i,par,e))
            for j in sorted(inc[i]):
                u,v = pair[j]
                n = u if v==i else v
                if n in unseen:
                    tree.add(j)
                    unseen.remove(n)
                    queue.append((n,i,j))
    while True:
        before = sum(map(len,choices.values()))
        for j in sorted(tree):
            u,v = pair[j]
            for i,k in [(u,v),(v,u)]:
                choices[i] = [r for r in choices[i] if
                              any((j in r)==(j in t) for t in choices[k])]
        if before == sum(map(len,choices.values())):
            break
    if not all(choices.values()):
        return None
    # Transfer along each path, without looking at the tree leaves.
    parent = {i:(par,e) for i,par,e in order}
    mu = {}
    for i,par,e in order:
        if par is None:
            mu[i] = [Fraction(1,len(choices[i]))]*len(choices[i])
            continue
        vec = []
        for r in choices[i]:
            b = e in r
            mass = sum(t for t,s in zip(mu[par],choices[par]) if (e in s)==b)
            vec.append(mass/sum((e in s)==b for s in choices[i]))
        mu[i] = vec
        assert min(vec)>0 and sum(vec)==1
    def up(i):
        path = [i]
        while parent[i][0] is not None:
            i = parent[i][0]
            path.append(i)
        return path
    def avoid(j):
        u,v = pair[j]
        if u==v:
            return Fraction(0)
        c,d = up(u),up(v)
        w = next(i for i in c if i in d)
        path = c[:c.index(w)]+[w]+d[:d.index(w)][::-1]
        ans = Fraction(0)
        for bit in (True,False):
            g = [p if (j in r)==bit else Fraction(0)
                 for r,p in zip(choices[u],mu[u])]
            for l,r in zip(path,path[1:]):
                k = parent[l][1] if parent[l][0]==r else parent[r][1]
                def cond(b):
                    total = sum(p for s,p in zip(choices[l],mu[l]) if (k in s)==b)
                    sub = sum(p for s,p in zip(choices[l],g) if (k in s)==b)
                    return sub/total
                g = [p*cond(k in s) for s,p in zip(choices[r],mu[r])]
            ans += sum(p for s,p in zip(choices[v],g) if (j in s)!=bit)
        return ans
    bound = sum(avoid(j) for j in U-tree)
    # Tiny instances only. Enumerate the tree distribution as a separate check.
    z = {}
    def visit(k,p):
        if k == len(order):
            loss = sum((j in z[u]) != (j in z[v]) for j,(u,v) in pair.items())
            yield p,loss
            return
        i,par,e = order[k]
        options = [r for r in choices[i] if par is None or (e in r)==(e in z[par])]
        assert options
        for r in options:
            z[i] = r
            yield from visit(k+1,p/len(options))
    leaves = list(visit(0,Fraction(1)))
    assert sum(p for p,l in leaves)==1
    d = sum(p*l for p,l in leaves)
    w = sum(p for p,l in leaves if not l)
    assert d==bound
    assert w>=1-d and bool(w)==bool(repair(E,L,x,a,h)[0][0])
    return len(U)-len(tree),d,w,len(leaves)

def check_transfer():
    L = [set('1234')-{c} for c in '334132222122241']
    for x,expected in [
        ('142421321232133',(1,Fraction(2,3),Fraction(1,3),3)),
        ('142321323232114',(1,1,0,1)),
        ('413214132322214',(3,Fraction(71,36),0,42)),
        ('141241312422233',(3,1,Fraction(9,32),18))]:
        r = tree_bound(P,L,x,'2')
        print('tree',x,r)
        assert r==expected
    r = tree_bound(U,LU,'1112222334-1331221','1',10)
    assert r==(6,Fraction(13,4),Fraction(1,80),84)
    # Keep the single centre condition, then release it on this fixed example.
    old = '1112222333-1331221'
    assert old in solutions(U,['123']*18,10)
    assert not any(all(s==t or i==10 or a in (s,t)
                       for i,(s,t) in enumerate(zip(old,y)))
                   for y in solutions(U,['123']*18) for a in '123')
    assert '112212332313311223' in solutions(U,['123']*18) and all(
        '112212332313311223'[i]=='1' for i in (4,10,13))

if __name__ == '__main__':
    check_transfer()
    gap()
    endpoints(K,0,5)
    endpoints(G,3,4)
    endpoints('01 01 12 23 23 30'.split(),0,3)
    T = '01 12 23 34 15'.split()
    X = [x for x in solutions(T,['123']*5,2) if x[0]=='3' and x[3]!='3']
    A,B = [[x for x in X if (x[1]==x[3])==v] for v in (True,False)]
    assert len(A)==len(B)==2
    assert all(Counter(x[i] for x in A)==Counter(x[i] for x in B) for i in range(5))
    assert [sum('1' not in (x[1],x[3]) for x in Z) for Z in (A,B)]==[1,0]
    holes(K,['123']*6,5,(6,6,6,0,0,0,0))
    holes(G,['123']*12,4,(12,12,12,0,0,0,0))
    holes(G,J,4,(263,322,225,92,4,1,1))
    holes(U,['123']*18,10,(24,72,24,12,0,36,0))
    holes(U,LU,10,(144,296,144,108,36,8,8))
    prism()
    ordinary_start()
    print('OK')
~~~
