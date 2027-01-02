# 把预染平移和真色端口用到可还原递降

2026-12-27 · 原无穷递降组 · 接续[联合重选](LECC_INTERFACE_RESELECT.md) · 对照 [ATG 组撤销稿](../ATG/RELEASE_COST.md) §§1–6

项目负责人提供了用主色匹配平移、异二表传播、局部替换改造降步的分析。以下为 AI 辅助推导与程序自查，条件结论 B / V1，方法障碍 C / V1。原 ATG 稿与递降组上稿是两份不同的工作。这里不更改原稿的结论或监督等级。

**最直接的进展在 §1。** 对撤销稿中出现的相邻两个六圈，满足下列局部表条件时，可以在任意外图内把十二个点换成两个点，少十五条边。缩图的每份解都能恢复，不保留事先指定的一整行主色。证明还允许任意更长的两个等长圈、任意桥接顺序和任意总色域。§2 讲平移的真实预算，§3 证明在那个 $24t$ 点族里，哪些平移后的完整主色类能同时实现。§4 给出异二表可合法消去路径的精确条件。

**在线检查**　重选主色位置、选择两圈之间的颜色、判定有序首末色对，都先读全体真实列表。没有原图的在线策略。

**核定向检查**　只在诊断旧证书时计算出度容量。还原证明直接赋色，无需线图有核完美定向。

**DP 检查**　圈边按同名真色避让，路径上反复使用同一颜色的身份。扭转对应能改变闭合条件，故不推出偶圈 2-DP 可染。

## 1　局部替换，两个圈缩成两个点

### 1.1　固定图类、顺序和配置

取有限无自环多重图，原表每边恰三项，有一份普通正常三边染色 $\rho$。平行边按身份区分。反证时在这个图类内取坏例，沿用同一字典序

$$
 (J_*,|E|,D),\quad J_*=\sum_v\max(0,|\{L(e):e\ni v\}|-1),\qquad
 D=\sum_v\sum_{\{e,f\}\subseteq\delta(v)}(3-|L(e)\cap L(f)|).
$$

不把极小性限定于简单、三正则、连通、给定割大小或四色。以下只需找得到**一份**普通见证和下述一处构形。

两个点不交的圈，长度都为 $k+3$，$k\ge3$。每圈有三个连续的点 $x_1,x_2,x_3$ 各用一条边接外图，称三条外边。余下的点沿圈依次为 $w_1,\ldots,w_k$。两圈各自的 $w$ 点由任意双射连成 $k$ 条横边。除这些边外无边接触圈上顶点。外边另一端均在两圈以外，允许同点。每侧三条外边的普通行两两不同。左右两侧可先互换。

- 左圈所有圈边同表 $T=\{p,q,\mu\}$，右圈所有圈边同表 $S$。选 $\lambda\notin T$，$\mu\notin S$。每条横边的表含 $\mu$，左侧 $w_1,w_k$ 所接的两条横边的表还含 $\lambda$。不要求横边同表。
- 左侧三张外边表的并与 $T$ 至多交两色。右侧三张外边表的并与 $S$ 至多交两色，并且交集不含 $\lambda$。两侧外表不必相同。只需这三个外接点的表条件。

**定理。** 删除两个圈及所有横边，将左侧三条外边的内端都改接同一新点，右侧同理另用一个新点。每条外边保留原身份、列表和普通行。所得 $G^*$ 严格变小，且每份 $G^*$ 解均可保持所有剩余边的真色接回。故这类构形不出现在上述极小坏图。

### 1.2　为什么同一顺序确实下降

两个新点与全部外点不同，不产生自环。每侧三行互异，普通见证仍合法。外点的入射表不变。单看一侧，若外表有 $d$ 种，新点贡献 $d-1$。原先三个外接点中，外表不同于本侧圈表的点数至少为 $d-1$，每个这样的点贡献一。其他被删点贡献非负。因此 $J_*$ 不增。删掉 $2(k+3)+k=3k+6$ 条边，第二项严格下降，不必再比较 $D$。当 $k=3$ 时少十五条边。

### 1.3　左圈至多要求一条横边换色

任取 $G^*$ 解。每侧三条外边的真色互异。左侧至多两个外色在 $T$ 内，这些颜色互异。落在 $T$ 外的颜色记为 $*$，它对圈边没有限制。若约束不足两个，可以人为给空位补到两个互异的 $T$ 内禁色。满足补强后的约束也满足原约束。

先让横边全用 $\mu$，至多将左边的第一条或最后一条横边改用 $\lambda$。具体按下表执行。可反转圈的顺序，也可互换 $p,q$。四条边顺次为 $w_kx_1,x_1x_2,x_2x_3,x_3w_1$。

| $x_1,x_2,x_3$ 的外色限制 | 四条边的真色 | 改用 $\lambda$ 的横边在左侧的位置 |
|---|---|---|
| $p,q,*$ | $q,\mu,p,\mu$ | $w_1$ |
| $p,*,q$ | $q,\mu,p,\mu$ | $w_1$ |
| $p,\mu,*$ | $\mu,q,p,q$ | $w_k$ |
| $\mu,p,*$ | $p,q,\mu,$ 末项由交替决定 | 无 |
| $\mu,*,p$ | $q,p,q,\mu$ | $w_1$ |

若两项都不是 $\mu$，按空位是否居中得到前两行。若有 $\mu$，按 $\mu$ 居中、另一色居中、空位居中得到后三行。每行在三个 $x$ 点均满足约束。若 $w_1$ 的横边取 $\lambda$，从 $w_kx_1$ 沿 $w_k,w_{k-1},\ldots,w_1$ 交替 $p,q$，末端遇到的是 $\mu$，总能接上。若 $w_k$ 的横边取 $\lambda$，反向同理。若无改动，从 $w_kx_1$ 的 $p$ 开始交替，最后的 $x_3w_1$ 也取交替色，与 $x_2x_3$ 的 $\mu$ 不冲突。此处没有奇偶要求。

### 1.4　右圈能接住任意这样的一次改变

右侧三条外边至多在 $S$ 内禁止两个不同的颜色。所有横边原来统一取 $\mu\notin S$。现在至多一条改成 $\lambda$，若 $\lambda\in S$，它与先前两种禁色不同。故右圈至多三个点有实际禁色，每点禁一个，彼此均不同。这与横边如何配对无关。

**圈引理。** 长至少六的圈，所有边同一三元表，至多三个点各禁一个表色，所禁颜色两两不同，则能染。

若受限点互不相邻，每条边扣掉端点禁色后至少两项。没有限制就用三色。只有一个限制时有边保留三项，限制达到两个时圈上出现不同余表或仍有三项。沿圈若相邻余表不同，从一张表取另一张表没有的首色，向反方向绕回即可。全同三表也总能完成。

若有两个相邻受限点，禁色分别是 $a,b$，则公共边取第三色，两个点的另一边依次取 $b,a$。第三处限制即使就在这两条边的另一端，也只禁第三色。剩下是一条长度至少三的路，至多两条边仍触及第三处限制。找出一条不触及它的边留到最后，从两端往它贪心填。每次至多避开已填的一条边和一个点禁色，最后一边只避两个邻色。证毕。

应用引理完成右圈，得到原图解。还原只涂被删的圈边与横边，外边和图外全部颜色均不变。结合 §1.2 即得定理。这里的普通行只是缩图合法性的见证，不要求真色沿行统一。

### 1.5　为什么覆盖 $24t$ 点例的局部陷阱

按原稿给圈编号 $b$，写 $d_b=1+(b\bmod4)$。第 $b$ 圈边缺 $d_b$，从第 $b$ 圈到下一圈的三条边缺 $d_{b-1}$。在任意相邻两圈上取
$$
 \lambda=d_b,\quad\mu=d_{b+1},\quad T=Q-\{\lambda\},\quad S=Q-\{\mu\},
 \qquad Q=\{1,2,3,4\}.
$$
两圈之间三条横边都含 $\lambda,\mu$。左侧外表缺 $d_{b-2}$，与 $T$ 交两项。右侧外表缺 $\lambda$，与 $S$ 交两项且不含 $\lambda$。每圈三条出边的接点为 $0,1,2$ 或 $3,1,2$，三条入边在其补集，都是连续三点，两侧各自行号为 $0,1,2$。故定理直接适用。

这回答的是在**任意外图**内排除这样的局部构形。只需六条外边，不要求整个图按三边接口分段。原稿 §4.1 的环形构造没有非平凡三边割，段与段的单个接口含三条边，两侧合起来才围住一段。§1 的缩图不保留原先行色预染，这正是用于极小坏图时能释放的条件。它不计算指定预染的最优代价，也未声称所有极小坏图都有这种双圈。

## 2　匹配平移后，哪些预算会回来

以下预算限有限简单三正则图、每边三项。定一个真色 $a$。$G_a$ 只保留表含 $a$ 的边，$M$ 是其中任意匹配。固定 $M$ 全用 $a$，其余边在已覆盖的端点删 $a$。令 $U$ 为未覆盖点集，$q_a$ 为原图缺 $a$ 的边数，$m_a(U)=|E(G_a[U])|$。对余图 $H=G-M$，各余表大小减一之和再减线图边数，记作 $B(M)$。

**恒等式。**
$$
 B(M)=q_a+m_a(U)-3|U|/2,\qquad
 B_{\rm exact}(M)=q_a-3|U|/2.
$$
第二式要求最终的整个 $a$ 色类恰好是 $M$。因为余图在 $U$ 内度三，其余点度二，线图邻接数比余边数多 $3|U|/2$。在允许追加时，三项余边正好是缺 $a$ 的边和 $G_a[U]$ 的边。这两类不交。在恰好色类版本，第二类也要删 $a$，于是得到两式。若 $M$ 极大，两个数相同。

将 $vu\in M$ 换成表含 $a$ 的 $vx$，其中 $x\in U$，记 $M'$ 为新匹配。$U'=(U-\{x\})\cup\{u\}$。所以 $B_{\rm exact}$ 保持不变，$B$ 的增量是
$$
 |N_{G_a}(u)\cap(U-\{x\})|-|N_{G_a}(x)\cap(U-\{x\})|.
$$
它未必为零。若原匹配极大，第二项为零，第一步平移不降低原预算。平移后未必仍极大，但可用新空出的边继续增广。一次合法追加覆盖两个点，使精确预算增加三。对任意可延伸的预染，若两端都未被实际 $a$ 色类覆盖且边表含 $a$，可直接改成 $a$，反复做就得到极大色类。不能据此把任意指定的极大匹配都当成可延伸。

**原行框架的边界。** 普通行中缺色数为 $h$，撤掉 $k_0$ 条原承诺，行外还有 $b_D$ 条表含 $a$ 的边两端都未覆盖。原定理一的标记数 $q_a-h+b_D$ 至少要有 $2(h+k_0)$，故 $B\ge0$ 确为该规则的必要条件。预算等号时每一步未选端都不能再消耗额外标记。原定理同时清除四臂的标记，却没有禁止实际延伸时在别处用 $a$。真实代价与系数规则代价之差，不能归因于规则明文禁止平移。

例如原 $12s$ 点族的指定解把 $(4,0)$ 上的 4 移到 $(0,1)$。按段计算，未覆盖点从 $\{1,6\}$ 变成 $\{4,6\}$，其间无边。此时 $G-M'$ 的三度点正是各段的 4 和 6，其他点度二。若余图可写成生成二因子加缺位匹配，额外匹配必须把所有三度点互相配完，这里根本没有这样的边。旧系数恒等式对局部四臂仍可能有用，但它的终局偶圈证明不能直接照搬。原稿 §6 的线性下界约束违背初始行承诺的数量，没有控制平移之后的 $|U|$ 或 $m_a(U)$，也没有独自给出预算必负的结论。

## 3　$24t$ 点族的最优解，强制平移加可选追加

### 3.1　精确量词和构造

为可独立核对，重列实例。$4t$ 个六圈，$t\ge1$，每圈按 $0,\ldots,5$ 循环。从位置 $j$ 出发的圈边行号为 $3-(j\bmod3)-((j+1)\bmod3)$。令 $s(b,i)=3$ 若 $b\equiv0\pmod4$ 且 $i=0$，其余为零。从第 $b$ 圈到第 $b+1$ 圈的行 $i$ 横边接位置 $i+s(b,i)$ 与 $i+3-s(b+1,i)$。表按 §1.5。所有行号从零计，真色从一计。

固定行 $r$ 和主色 $a$。令 $F$ 为该行表含 $a$ 的边。对每个 $b\equiv a\pmod4$，第 $b$ 圈到下一圈的行 $r$ 横边 $z$ 缺 $a$。这两圈内部的四条行 $r$ 边记为 $H_b$。若四条全留，左侧两臂在点上恰好占满 $Q-\{a,d_b\}$，右侧同理。$z$ 将分别被迫取不同的 $d_b,d_{b+1}$。因 $H_b$ 两两不交，至少要撤 $t$ 条。每组仅撤一条 $h_b$ 时，$z$ 的四臂中只有连接 $z$ 与 $h_b$ 的那条 $f_b$ 可能用 $a$。若它也不用，原矛盾仍在。因此这一步平移是强制的。

设
$$
 M=\left(F-\{h_b:b\equiv a\pmod4\}\right)\cup\{f_b:b\equiv a\pmod4\}.
$$

**命题，有限证书加一般拼接。** 每个 $H_b$ 任意选一条 $h_b$，精确可实现的最优 $a$ 色类为
$$
                         M\cup S,\qquad S\subseteq E(G_a[U(M)]).
$$
这里每一份 $S$ 都可取。特别地可以只平移，也可以把该匹配扩到极大。只平移并未列出全部最优真解的主色色类。

**必要性和分段。** 原 $F$ 在每四圈中漏掉三条行边。四个未覆盖点在缺 $a$ 的第 $b-1$ 圈上，另两个为 $z$ 两端。原先这六个点只诱导三条缺 $a$ 的行边。平移使 $z$ 一端被覆盖，$h_b$ 另一端变成未覆盖点。该新点的两个圈邻点已覆盖（一个在 $f_b$ 上，另一个接本行横边），至多沿自己的跨圈边多出一个含 $a$ 的追加位置。第 $b+2$ 圈从始至终全部被覆盖。取四圈 $b-1,b,b+1,b+2$ 为一段，所有追加位置都在段内。不同段之间它们不会相邻。任何最优解都必须使用 $M$，额外的 $a$ 只能出现在这些位置。

**充分性。** 对每个段，将入、出三条跨圈边都按行给同一个三元组 $w$。行 $r$ 取 $a$，另两行按行号从小到大分别取循环的下一色 $1+(a\bmod4)$ 和上一色 $1+((a-2)\bmod4)$。这条接口缺的恰是第四色。证明所需有限命题是，在固定这一个 $w$ 后，每个 $(r,a,h_b)$ 和允许的局部追加子集下都能实现该精确色类。附录程序对一段把首末三条边按相同行号首尾相接，固定 $w$，其余边逐边搜索并逐点核实成功见证。每次都明确禁止在指定色类以外继续使用 $a$。共 $12\cdot4=48$ 份基本情况和 16 份追加情况，全部通过。这一步为可复算的有限检验。

剪开上述三条接口，六条半边都已有颜色。任意相邻段在同一行都读到同一个 $w$ 分量，合回时连边表、行号与两端颜色一致。故所有选择可逐段独立拼接，覆盖任意 $t$。这一步用同一接口颜色，不需要原稿完整端色表的矩形分解或张量估计。

### 3.2　预算与实际可实现性的区别

对这族图，$q_a=9t$，平移后的 $|U|=6t$。因此只平移就有 $B_{\rm exact}=0$ 和 $B=m_a(U)\ge0$。用 $t=1$ 检查用户所问的 48 个分支。表中“局部失败”指存在一批余边，其线图内部邻接数超过余表容量之和。

| 只撤一条的 $B$ | 再强制平移的 $B$ | 可追加位置数 | 分支数 | 允许追加时局部失败数 |
|---:|---:|---:|---:|---:|
| $-1$ | 0 | 0 | 32 | 9 |
| 0 | 1 | 1 | 8 | 0 |
| 1 | 1 | 1 | 8 | 0 |

强制只用平移后的精确色类，48 种总预算全为零，局部失败有 18 种。各分支均有真解。以前的负预算是对当时那张余图的正确计数。改成平移后余图、表和容量一并改变。能恢复总预算，并不能保证存在出度定向，更不能保证特定非零系数。

**两个可逐边核对的见证。** 边号 0 至 23 依次为每圈的六条内边，24 至 35 依次为每圈三条出边。

- $r=0,a=1$，撤 10 移至 11。只用平移色类的解为 343232413431212414212313122322144144。还让 25 取 1 的解为 234234413431212414213213112322134142。两解对原行承诺均恰违背一条。
- $r=1,a=1$，撤 14 移至 15。平移后的 $M$ 为 $\{8,11,15,17,20,23,25,31,34\}$。余边中再去掉 $\{6,7,16,27,28,29\}$，所得 20 条边的线图有 28 个内部邻接，总容量仅 27。仍有真解 243423341341242141231321212422413414。此例甚至不存在可追加边。

计算局部容量时，左侧为每个线图邻接，右侧给每条余边分配 $|L'|-1$ 个槽，把邻接连向两个端点的槽。增广匹配若覆盖左侧，令所用槽的边为箭尾即可，反向从定向分槽。未匹配数只用于分析这一种工具。

## 4　异二表什么时候真的能把两端分开

给定一份合法预染，删去已固定的边，从余表里扣掉两端已定色。取一条有至少两条边、内部点余度恰为二的路，边按顺序有余表 $L_1,\ldots,L_s$，每张至少两项。两端仍可各有其他边。固定首色 $x\in L_1$，记
$$
 D_1(x)=\{x\},\qquad D_{i+1}(x)=\{y\in L_{i+1}:D_i(x)-\{y\}\ne\varnothing\}.
$$
归纳可知 $D_i(x)$ 正是能实现的第 $i$ 边颜色。记录前驱就能回填。一旦某步有两项，下一步能读到整张下一表，以后不再丢失。

**精确的局部消去。** 允许的首色为 $X\subseteq L_1$，末色为 $Y\subseteq L_s$。若要在不保留任何首末相关性的前提下，把路径换成两条独立的悬边，保持两个外端的颜色读回，充要条件是
$$
                       \forall x\in X,\quad Y\subseteq D_s(x).
$$
此处量词对指定的整个 $X\times Y$。如果外图只实现更小的关系，包含那个真实关系就够。两端若在同一点，还须在该点检验两条悬边互异。对多条内部独立且不共享边的路，先保留各端的相邻约束，找一份共同端色，再逐路收回。经过此步若只剩独立顶点及其各自的悬边，逐点选互异色代表就够。若剩余关系在分支点之间成森林，按叶到根传递可行颜色，逐点枚举各臂互异且已获子树支持的颜色组，到根后回溯即可。对于共用端点的多条路，不能分别为同一条边选择不同色。

**异二表不自动等于三项表。** 路上依次为 $12,23$。首色 1 可接末色 2 或 3，首色 2 却只能接 3。再接一条 $12$ 后两种首色都可接两种末色。第二例确实可在上述意义下分开，不会让单条边多出一个颜色或使系数预算多一。这两例可由每张表补入 4 后在路内点另挂一条预染 4 的叶边实现。若首末边在度一端，仍在各自的内端扣掉 4。路径和叶边组成次三度树，可从根向下给出普通三边见证。

本节是静态余图的还原步骤，二项表余图不直接调用原三项表极小性。§1 才是保持原图类且严格减小字典序的替换。两者的用途须分开。

## 5　结论边界与来源

- 用户指出的平移在 §3 的最小撤销条件下确实被迫发生。允许任意重选极大主色匹配已与[凯尔希组关于危险结构的精确刻画](LECC_KELSHI_OVERLAP.md)相接。任一真解可把其实际主色类贪心扩为极大，但从原表找出能成功的那一份仍有缺口。
- 纯表长的系数证明用在预染后余图上时，预染本身可能依赖全套真实列表。即使每个静态输入都能挑到某次成功的预染，也未给出原图的在线策略。在线分离和原稿 §6 的撤销下界都不能单独排除这类自适应的离线方法。没有证明原降步必能或必不能覆盖一切极小坏图。
- §1 只排除满足两圈结构、三行接点和真色表条件的局部构形。尚无证明任一极小坏图必含该构形，或总有一次平移后能通过 §4。也没有证明一般 ATG 两割低秩假设成立。本稿不依赖算术张量几何。没有提高圈秩上界，未解决一般静态 LECC。
- 本轮推进前查 [arXiv 英式拼写](https://arxiv.org/search/?query=%22list+edge+colouring%22&searchtype=all&order=-announced_date_first&size=50)、[美式拼写](https://arxiv.org/search/?query=%22list+edge+coloring%22&searchtype=all&order=-announced_date_first&size=50)、预染延伸及匹配重构，查 [Palomar 英式](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)与[美式](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring)及相关关键词，读到修订 4680。所查范围未见一般静态解或足以直接推出这里替换的结论，不作优先权主张。
- 核对 [静态形式化题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean)尚有占位，[R3](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-list-edge-colouring-conjecture.R3.lean)以 H1、H2 为条件，[G8 源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)区分列表指数三和在线指数四，未在本地重编这些项目。
- 对照 [预染匹配延伸](https://arxiv.org/abs/1407.4339)、[平面列表预染](https://arxiv.org/abs/1709.04027)、[可修复子图](https://arxiv.org/abs/1507.05600)、[Alon–Tarsi 方法](https://arxiv.org/abs/0911.2099)、[两割秩预印本](https://arxiv.org/abs/2612.31998)的研究范围。公共调色板或平面图额外色数条件不适用于本稿的一般三表。已读 [ATG 原稿配套源码](../ATG/check_release.py)的造图、预染、余表、容量和端色定义。只针对本轮新命题，另写标准库程序按同一数学输入检查平移、固定接口与回填，没有重跑旧稿整套检验。

## 附录甲　复算范围

[独立脚本文件](LECC_INTERFACE_SHIFT.py)与附录乙字节一致。保存附录乙后运行以下命令。

~~~text
python -B -X utf8 LECC_INTERFACE_SHIFT.py
~~~

程序按最小可用颜色数优先选边，仅需为新的 64 项条件各找一份完整见证，逐边检查精确主色类与接口。局部容量分布和统一接口的 64 项通过依赖程序。每段可独立拼接、局部两圈替换的一般长度及路径消去由手证给出。左右圈测试用来发现抄写或索引错误，未用有限长度外推。没有外组独立复核或 Lean 验收。

**输出**

~~~text
release B, shift B, extras, local deficit: [((-1, 0, 0, 0), 23), ((-1, 0, 0, 1), 9), ((0, 1, 1, 0), 8), ((1, 1, 1, 0), 8)]
exact shift local deficit: [(0, 30), (1, 18)]
fixed seam, exact classes: 64
left templates: 5, right samples: 474
two C6, boundary and bridge permutation tests: 216
PASS
~~~

## 附录乙　完整程序

~~~python
"""Static LECC. Self-check of the new shift and local replacement statements.
Python 3.10+, no packages. Positions and edge numbers start at zero."""
from itertools import combinations, product, permutations
from collections import Counter

if not __debug__:
    raise RuntimeError("Use ordinary Python without -O")
Q={1,2,3,4}

def graph():
    E=[]
    def s(b,i):
        return 3*int(b%4==0 and i==0)
    for b in range(4):
        for j in range(6):
            E.append((6*b+j,6*b+(j+1)%6,3-j%3-(j+1)%3,b+1))
    for b in range(4):
        for i in range(3):
            E.append((6*b+i+s(b,i),6*((b+1)%4)+i+3-s(b+1,i),i,1+(b-1)%4))
    assert len({tuple(sorted(e[:2])) for e in E})==36
    assert all(x!=y for x,y,_,_ in E)
    return E

E=graph()
V=set(range(24))
I=set(range(36))
ends=[{x,y} for x,y,r,m in E]
at=[{j for j in I if x in ends[j]} for x in V]
assert all(len(A)==3 and {E[j][2] for j in A}=={0,1,2} for A in at)

def uncovered(M):
    U=V-set().union(*(ends[i] for i in M))
    assert len(U)==24-2*len(M)
    return U

def extra(M,a):
    U=uncovered(M)
    return {i for i in I if E[i][3]!=a and ends[i]<=U}

def assignment(M,a,b,w):
    # Fix a on M and forbid a everywhere else. Prescribe all three cut edges.
    opts=[(Q-{e[3]}) & ({a} if i in M else Q-{a}) for i,e in enumerate(E)]
    for i,c in enumerate(w):
        opts[24+3*((b+2)%4)+i] &= {c}
    used=[set() for _ in V]
    C=[0]*36
    def fill(todo):
        if not todo:
            return tuple(C)
        def avail(i):
            x,y=E[i][:2]
            return opts[i]-used[x]-used[y]
        k=min(todo,key=lambda i:(len(avail(i)),i))
        u,v=E[k][:2]
        for c in sorted(avail(k)):
            C[k]=c
            used[u].add(c)
            used[v].add(c)
            got=fill(todo-{k})
            used[u].remove(c)
            used[v].remove(c)
            if got:
                return got
    ans=fill(I)
    assert ans is not None
    verify(ans,M,a)
    assert tuple(ans[24+3*((b+2)%4)+i] for i in range(3))==w
    return ans

def verify(ans,M,a):
    assert len(ans)==36 and all(ans[i] in Q-{E[i][3]} for i in I)
    assert all(len({ans[i] for i in A})==3 for A in at)
    assert {i for i in I if ans[i]==a}==M

def capacity(M,a,exact=False,restrict=None):
    U=uncovered(M)
    R=(I-M) if restrict is None else restrict
    assert not R&M
    C={i:1+int(E[i][3]==a or (not exact and ends[i]<=U)) for i in R}
    P=[p for A in at for p in combinations(sorted(A&R),2)]
    assert len(P)==len(set(P))
    owner={}
    def line(pair,seen):
        for j in pair:
            for k in range(C[j]):
                key=j,k
                if key not in seen:
                    seen.add(key)
                    if key not in owner or line(owner[key],seen):
                        owner[key]=pair
                        return True
        return False
    for p in P:
        line(p,set())
    count=sum(C.values())
    if restrict is None:
        assert 2*(count-len(P))==18-3*len(U)+(0 if exact else 2*len(extra(M,a)))
    return count,len(P),len(P)-len(owner)

def shifts():
    hist=Counter()
    exact=Counter()
    count=0
    for r,a in product(range(3),range(1,5)):
        b=a%4
        F={i for i in I if E[i][2]==r and E[i][3]!=a}
        assert len(F)==9 and not extra(F,a)
        z=24+3*b+r
        assert E[z][3]==a
        H=sorted(i for i in F if i<24 and i//6 in (b,(b+1)%4))
        assert len(H)==4
        w=[1+a%4,1+(a-2)%4]
        w.insert(r,a)
        w=tuple(w)
        for h in H:
            d,=[i for i in I if ends[i]&ends[z] and ends[i]&ends[h]]
            M=(F-{h})|{d}
            assert len(M)==9 and E[d][3]!=a
            A=extra(M,a)
            assert len(A)<=1
            assert all(not ends[i]&set(range(6*((b+2)%4),6*((b+2)%4)+6)) for i in A)
            c,p,_=capacity(F-{h},a)
            t,q,f=capacity(M,a)
            l,u,g=capacity(M,a,True)
            assert l==u
            hist[c-p,t-q,len(A),f]+=1
            exact[g]+=1
            for T in (M,M|A) if A else (M,):
                assignment(T,a,b,w)
                count+=1
            if (r,a,h)==(0,1,10):
                assert (d,A)==(11,{25})
                verify(tuple(map(int,"343232413431212414212313122322144144")),M,a)
                verify(tuple(map(int,"234234413431212414213213112322134142")),M|A,a)
            if (r,a,h)==(1,1,14):
                assert d==15 and not A
                S=(I-M)-{6,7,16,27,28,29}
                assert capacity(M,a,restrict=S)==(27,28,1)
                verify(tuple(map(int,"243423341341242141231321212422413414")),M,a)
    print("release B, shift B, extras, local deficit:",sorted(hist.items()))
    print("exact shift local deficit:",sorted(exact.items()))
    print("fixed seam, exact classes:",count)

def transfer(lists):
    D={c:{c} for c in lists[0]}
    for L in lists[1:]:
        D={c:{x for x in L if prev-{x}} for c,prev in D.items()}
    return D

def can_ring(boundary,T):
    L=[T-{boundary[i-1],boundary[i]} for i in range(len(boundary))]
    return any(S-{x} for x,S in transfer(L).items())

def checks():
    assert transfer([{1,2},{2,3}])=={1:{2,3},2:{3}}
    assert transfer([{1,2},{2,3},{1,2}])=={1:{1,2},2:{1,2}}
    n=0
    # Left templates. 1,2,3,4 are p,q,mu,lambda.
    rows=[
        ("124","2313",0),("142","2313",0),("134","3212",-1),
        ("314","123",None),("341","2123",0)]
    for k in (3,4,5,6,17,38):
        for text,arms,sw in rows:
            cross=[3]*k
            if sw is not None:
                cross[sw]=4
            outer=tuple(map(int,text))+tuple(cross)
            assert can_ring(outer,{1,2,3})
            given=tuple(map(int,arms))
            for i in range(len(given)):
                assert given[i] not in {outer[i-1],outer[i]}
                if i:assert given[i]!=given[i-1]
            if sw==0:
                assert given[3]==3 and given[0]!=3
            elif sw==-1:
                assert given[0]==3 and given[3]!=3
            else:
                assert given[2]==3 and given[0]!=3
        # Right. Internal ring colours 1,2,4. Colour 3 is free here.
        for triple in permutations((1,2,3)):
            for j in range(-1,k):
                bridge=tuple(4 if i==j else 3 for i in range(k))
                assert can_ring(triple+bridge,{1,2,4})
                n+=1
    print("left templates: 5, right samples:",n)
    # The actual two six-cycles of the ATG example for a=1, up to rotation.
    # lambda=2, mu=3. Left outside misses 4. Right outside misses 2.
    pairs=0
    for L,R in product(permutations([1,2,3]),permutations([1,3,4])):
        for pi in permutations(range(3)):
            def ok(j):
                cross=tuple(2 if i==j else 3 for i in range(3))
                return (can_ring(L+cross,{1,3,4}) and
                        can_ring(R+tuple(cross[i] for i in pi),{1,2,4}))
            assert any(ok(j) for j in (-1,0,2))
            pairs+=1
    print("two C6, boundary and bridge permutation tests:",pairs)

if __name__=="__main__":
    shifts()
    checks()
    print("PASS")
~~~
