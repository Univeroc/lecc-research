# 第④步　所有合法根色安排怎样约束同一对外图解

2026-12-30 · [总计划](LECC_PROOF_BLUEPRINT_2026-12-30.md#map) · [第②步](LECC_STAR_SCREEN_SUMMARY.md) · [删臂所得的真实解](LECC_STAR_SCREEN.md#circuit) · [原任务](../PROJECT_STATUS.md) · [手证及 Lean](#checks)

**结论先读。** 所有合法安排都失败是坏性给出的全称条件。极小性另外给出严格小图上的真实解。把根色安排也纳入比较，就能要求同一个分歧集同时服从[源汇数限制](#hall)和[式 (6)](#mix)。允许每臂另取见证时，可改用[逐臂最小值](LECC_ROOT_AGREEMENT.md#family)。只要最小分量是一棵树且恰收两项请求，**每项请求的树内延伸都必须唯一**，这条限制只用一组根色。详见[证明](LECC_ROOT_UNIQUE.md#unique)和[交给⑤的任务表](#next)。

**总目标尚未闭合。** [满三角形](LECC_ROOT_TRIANGLE.md)、[两行偶路](LECC_ROOT_EVEN_PATH.md#rows)、[有侧枝的路](LECC_ROOT_BRANCHES.md#terminal)给出部分排除。[改变共同外侧](LECC_ROOT_UNIQUE.md#release)可以违反唯一性，尚未证明一定能做到。[图论与 Lean 各自的核验范围](#checks)分开记录。

<a id="plan"></a>
## 先规定怎样才算通过这一步

这里的①至⑤只给定理 2 处分支排序。原[定理 4](LECC_PROOF_BLUEPRINT_2026-12-30.md#d4)仍要求在两端口块上找到一份循环外的完整解。这条分支若走通，可提前反证，无需先构造那个块。

| 位置 | 输入 | 至少要交出什么 | 下游能省什么或何时停止 |
|---|---|---|---|
| ① 选反例 | 1c、2a 或 2b | 在缺度根的短表星类中重新取最少边坏例。需要时再最大化平行边对数 | 只继承此处定义的极小性 |
| ② 先查局部 | ①、原表和普通行 | [单点删项](LECC_STAR_SCREEN.md#general)、[共同剩色集](LECC_STAR_SCREEN.md#common)、[缩图](LECC_STAR_SCREEN_CUTS.md#exclude)能直接排除的范围 | 成功即去 11。失败时，局部记录还没有真实解作证 |
| ③ 取得真实解 | ① 的严格小图权限 | 删一臂得到外图的一份解和其余臂的互异代表。在一个邻点指定避色可另取一份外图解 | 已足够进入④。沿[占色边删边](LECC_STAR_SCREEN.md#circuit)保留共同外侧是另一选择 |
| ④ 同时改变根色安排 | ③ 给出解的存在性。① 的坏性另行输入 | 对一对选定的真解，给出更换根色安排以后仍必须同时成立的限制。要覆盖只给一种安排的情形 | 不以同一删边先有两种安排为前提。只得出固定一格有路，退回[旧稿 §7.9](../A53/P0_FIRST_OBSTRUCTION.md) |
| ⑤ ★ 排除剩余结构 | ④、普通行、原表、仍可用的小图权限 | 在同一个输入上推出真实矛盾、构造合法改色或完成可读回的严格缩图。若用最短解对，构造更近且仍能共同供色的两份解也足够 | 必须覆盖所有余例才去 11。把「存在全图解」改写成距离为零没有推进 |

②是提前排除，可以跳过。④不要求先证明[旧计划的 U1–U3](LECC_D4_DEPENDENCIES_2026-12-30.md#upper)。③的两种取解权限必须同时来自同一张原图和原表，但取到的两个函数可以不同。

**在线检查**　看完全部静态表再选择解对和比较对象。  
**核定向检查**　下面的有向图只记录两份真解间的换色冲突。对一般线图不作核完美定向假设。  
**DP 检查**　动态规划保留每条实边的身份与全局真色相等关系。任意对应的 DP 边染色不保证后者。

<a id="inputs"></a>
## 1　先取到两份能比较的真解

固定 $k\ge3$，沿用[第②步 §1](LECC_STAR_SCREEN.md#input)。有限连通无自环多重图 $G$ 有普通正常 $k$ 边染色。缺度根 $p$ 的 $d$ 条边 $s_i=pq_i$ 各有 $k-1$ 项短表 $A_i$，其中 $1\le d<k$。其余实边各有 $k$ 项表 $L$。平行边分别有身份，允许 $q_i=q_j$。令 $H=G-p$，$F_v$ 为 $H$ 中接触 $v$ 的实边集。$\Omega$ 是原表下 $H$ 的全部正常列表解。写

$$
R_i(\tau)=A_i\setminus \tau(F_{q_i}),\qquad
\Lambda=\{\lambda:[d]\to \textstyle\bigcup_i A_i:
  \lambda\text{ 单射},\ \lambda_i\in A_i\}.
$$

把「第 $i$ 臂要颜色 $c$」记作请求 $(i,c)$。$\tau$ 能供应它当且仅当 $c\in R_i(\tau)$。$\Lambda$ 只要求根处合法。由于 $d\le k-1$，按任意次序选就能得到其中的元素。

**坏性。** 原图没有列表解，等价于

$$
\forall\tau\in\Omega\quad\forall\lambda\in\Lambda
\quad\exists i\qquad \lambda_i\notin R_i(\tau).
\tag{1}
$$

这个全称结论对每个坏实例都成立。挡住的臂可以随解和安排而变。

**极小性。** 假定按边数最小的短表星坏例存在。可令 $d\ge2$，并且 $H$ 有边。[小图权限](LECC_D4_DEPENDENCIES_2026-12-30.md#root)给出两个事实。任取一臂 $i$，可解 $G-s_i$。任取一臂的外端 $q_i$ 和真色 $c$，可在 $H$ 上另取一解在 $q_i$ 避开 $c$。后一项只在一个点缩表。其余有边分量各在切口的缺度点任意缩表。每一分量都严格少边，孤点没有要求。若 $d=1$，第二项已可接回。

**两份解共同供色。** 设
$$
U_i(\alpha,\beta)=R_i(\alpha)\cup R_i(\beta).
$$
若这些并集有覆盖各臂的互异代表，称这两份解能共同供色。每臂可以挑不同的来源。这个条件不要求两份解相容，也不准把它们逐边随意拼接。

**引理 1。** 存在能共同供色的两份解，允许两份相同。确实，先给 $G-s_i$ 取任意一份解，在 $H$ 上的限制记为 $\alpha$。其余 $d-1$ 条臂已取互异颜色，因而 $A_i$ 中至少还有 $k-d$ 种未用颜色。挑一种 $c$，再在 $q_i$ 避开 $c$ 得到 $\beta$。其余臂由 $\alpha$ 供应，第 $i$ 臂由 $\beta$ 供应。这里没有先在两处同时避色，也没有挑选有利的第一份解。$\square$

<a id="minimum"></a>
### 比较时什么可以改

在同一 $H$、同一原表下，对所有能共同供色的解对取

$$
m=\min_{\alpha,\beta\in\Omega\,:\, U(\alpha,\beta)\ \text{有互异代表}}
   |\{e\in E(H):\alpha(e)\ne\beta(e)\}|.
\tag{2}
$$

下文固定一对达到 $m$ 的解，记分歧边集为 $D$，简记 $U_i=U_i(\alpha,\beta)$。**任何一份解、根色安排和每条臂的供应方都可以在比较时重选。** 达到最小值后，不能假设第一份解还能单独供应 $d-1$ 条臂，也不能把引理 1 中特定的删臂见证叠到它身上。

由 (1) 得 $m>0$。反之若有原图解，限制到 $H$ 后取两次就有 $m=0$。因此单写出 (2) 没有降低原问题难度。真正可用的是，任何距离小于 $m$ 的解对，其并集对**每一种** $\lambda\in\Lambda$ 都失败，即使新的 $\lambda$ 以前从未被考虑过。只对某个预选的 $\lambda$ 取最小，不能作此推论。

<a id="sides"></a>
## 2　每个端部都要阻断所有能共同供应的安排

在 $D$ 上画弧 $f\to g$，当且仅当 $f,g$ 是共端的不同实边且 $\beta(f)=\alpha(g)$。记 $\gamma_X$ 在 $X\subseteq D$ 上用 $\beta$，在其余边上用 $\alpha$。与[旧稿 §7.9](../A53/P0_FIRST_OBSTRUCTION.md)一样，$\gamma_X$ 合法当且仅当 $X$ 前向闭，即没有从 $X$ 指向 $D\setminus X$ 的弧。两侧内部各自正常，跨侧冲突恰好给出出弧，分歧集外的共同边不会引入冲突。允许长度零的可达关系。

**引理 2。** 对任意两个前向闭集 $X,Y$，只要 $X\triangle Y\ne D$，$U(\gamma_X,\gamma_Y)$ 便无互异代表。因为两解恰在对称差上分歧，其数目小于 $m$。特别地，非空 $X$ 可与 $Y=D$ 比，真子集 $X$ 可与 $Y=\varnothing$ 比。

称 $c\in R_i(\alpha)\setminus R_i(\beta)$ 为只由 $\alpha$ 供应的请求 $(i,c)$。它在 $\beta$ 中恰有一条占色边 $b(i,c)$，属于 $F_{q_i}\cap D$。只由 $\beta$ 供应时，记相应的 $\alpha$ 占色边为 $a(i,c)$。两解都能供应的请求不作标记。

对强连通分量缩点。汇分量没有出弧，源分量没有入弧。对每个汇 $Z$ 和每个源 $P$ 分别记

$$
\begin{aligned}
K_Z(i)&=\{c\in R_i(\alpha)\setminus R_i(\beta): b(i,c)\in Z\},\\
J_P(i)&=\{c\in R_i(\beta)\setminus R_i(\alpha): a(i,c)\in P\}.
\end{aligned}
$$

<a id="hall"></a>
### 定理 3　同一解对上的 Hall 条件

从 $U$ 中逐臂删去任一组 $K_Z$，剩下的表就没有互异代表。逐臂删去任一组 $J_P$ 也一样。特别地，**每一种** $U$ 上的互异代表都要使用每个汇的一项 $K_Z$、每个源的一项 $J_P$。若源、汇数分别为 $s,t$，忽略弧方向后的连通分量数为 $w$，则

$$
2w\le s+t\le d. \tag{3}
$$

**证明。** $Z$ 非空且前向闭，故 $\gamma_Z,\beta$ 不能共同供色。原来由 $\beta$ 供应的一切请求仍在。只由 $\alpha$ 供应的请求恰在其唯一 $\beta$ 占色边被换入时消失。因此
$$
U_i\setminus K_Z(i)\ \subseteq\ R_i(\gamma_Z)\cup R_i(\beta).
\tag{4}
$$
右侧没有互异代表，左侧当然也没有。源分量则用前向闭的 $D\setminus P$，比较 $\alpha,\gamma_{D\setminus P}$。这证明两组结论。

式 (4) 只用包含。若一个颜色在两份解中分别占据同一点的两条不同边，混合时可能让它在这两条边上都消失，从而成为新请求。即使发生这种情况，右侧本身仍失败。不能先丢掉新请求再断言两边相等。

现取 $U$ 上任意一组互异代表。若未使用某一组被删项，就能在删后继续使用这组代表，矛盾。不同汇的请求彼此不交，因为占色边唯一。源侧同理。两个方向要求的供应方相反，故也不交。一臂只取一色，所以 $s+t\le d$。每个弱连通分量至少有一源一汇，孤立的强连通分量在两边各记一次，要求的两项仍然不同。$\square$

**可指定一批臂复查。** 对每个汇 $Z$，由 Hall 定理存在非空 $I_Z\subseteq[d]$，使
$$
\left|\bigcup_{i\in I_Z}(U_i\setminus K_Z(i))\right|<|I_Z|.
\tag{5}
$$
所以在 $I_Z$ 上至少有 $|\bigcup_{i\in I_Z} U_i|-|I_Z|+1$ 种颜色从这一批臂的并集中完全消失。每一种在 $I_Z$ 中原有的全部位置都必须落入 $K_Z$。对源有对称式。这里数消失的真色，不是把同色多次出现分别计数。

**两臂和三臂。** $d=2,3$ 时 $w=1$。$d=2$ 更有唯一源和唯一汇。任何能参加某个异名格的请求都只能由一侧供应。由 $\alpha$ 独供的这些请求，其 $\beta$ 占色边全在同一个汇。反向全在同一个源。若同时只能供应一个异名格，这部分退化为旧稿的单格结论。不得默认存在第二个格。

<a id="mix"></a>
## 3　包括原先两边都没有空出的颜色

固定任意两份正常外图解。本节的判定公式在它们尚未达到最小距离时也成立。指定 $\lambda\in\Lambda$，再把各臂分给两份待造的混合解，记分配为 $\pi:[d]\to\{1,2\}$。原来的两份解仍记 $\alpha,\beta$。

要在第 $j$ 份混合中供应 $(i,\lambda_i)$，其中 $\pi(i)=j$，只需看 $q_i$ 处两种占色边。

- 如果同一条边在两解中都取 $\lambda_i$，本次安排不可能。
- 若有 $\alpha$ 占色边，必须切换该边。把它加入第 $j$ 份的必换集合。
- 若有 $\beta$ 占色边，必须保留该边的 $\alpha$ 色。把它加入第 $j$ 份的必留集合。
- 没有相应占色边就不加条件。两条不同的占色边可以同时加条件，恰好处理了混合能新空出的颜色。

以 $P_j$ 记必换集合的全部后继，以 $N_j$ 记必留集合的全部前驱。均包含起点。前者前向闭，后者后向闭。

**最小分歧公式。** 排除共同占色边后，指定的 $(\lambda,\pi)$ 可由两份混合共同供应，当且仅当
$$
P_1\cap N_1=P_2\cap N_2=\varnothing.
$$
在可行时，能取得的最小分歧边数恰为
$$
\boxed{\quad
|(P_1\cap N_2)\cup(P_2\cap N_1)|.
\quad}\tag{6}
$$

**证明。** 合法切换集 $X_j$ 必含 $P_j$ 且避开 $N_j$。故同侧不得冲突，交叉两项中的每条边必在两份解中取相反选择。反过来，取
$$
X_1=P_1\cup(P_2\setminus N_1),\qquad
X_2=P_2\cup(P_1\setminus N_2).
$$
每个 $X_j$ 前向闭，因为后向闭集的补集前向闭。它们包含该换的边，避开该留的边。逐点看，$X_1\setminus X_2=P_1\cap N_2$，另一差集对称。这就达到下界。$\square$

**对最短解对的约束。** 每个可行的 $(\lambda,\pi)$ 都要使式 (6) 括号内的集合等于 $D$。即每条分歧边都落在一条从一份混合的必换边到另一份的必留边的有向路上，允许零长路。这里“路上”允许把两段可达路径接成有向游走。若只关心强连通分量，缩点后就是一条有向路径。

**新请求不能参加任何成功的两份混合。** 若两份混合能共同供色，式 (2) 迫使它们在 $D$ 上处处相反。沿任一弧，两种相反选择都前向闭，所以同一个弱连通分量必须整体保留或整体互换。这不会改变 $U$。确实，若同一颜色被两份原解在同一点的两条不同边占住，后者之间必有一条弧，因而一起互换。若只被一份原解占住，互换后仍只占一份。两份都没用或占在共同边上的情况也不变。反向，按任意弱连通分量整体互换得到的两份混合均合法且保留 $U$。所以某颜色新空出时，即使允许为其余臂重选颜色，也不能把这项新请求放进由两份混合共同供应的完整安排。

**动态规划能确切判断什么。** 按臂逐个加入请求，保留已选真色集和 $P_1,N_1,P_2,N_2$。同一色不能重用，新增的必换、必留边直接并入各自的闭包。同侧相交则删去该分支。具有相同记录的前缀可合并，因为后续冲突和式 (6) 只读这些记录。末层取式 (6) 最小值，用上式读出两份混合。要还原根色选择时另存前驱。该方法不声称多项式规模。得到零就有全图解，严格变小则给出更近的一对。未能减小仅指这两份解的逐边二选一已无改进。

<a id="pin"></a>
## 4　放开其余表色后，两个臂可以分开检查

固定式 (2) 的最短解对。任取一批边 $M\subseteq E(H)$，只须 $|M|\le m$。另选一份 $E(H)\setminus M$ 的共同取色 $\rho$，不必等于原来两份解的限制。在 $M$ 中选一条实边 $e$，指定它在两份解中都用同一个 $z\in L(e)$。其余 $M$ 内边可分别用全表。

**固定边引理。** 符合这些条件的任意两份真实外图解都不能共同供色。它们至多在 $|M|-1<m$ 条边上不同。特别地，可以取 $M=D$。若 $|M|<m$，连指定 $e$ 也不用。

$d=2$ 时定义
$$
T_i(\rho,e,z)=\{c\in A_i:\ \exists\tau\in\Omega,\
 \tau|_{E(H)\setminus M}=\rho,\ \tau(e)=z,\ c\in R_i(\tau)\}.
$$

这里两个集合的存在见证允许完全不同。对所有上述 $M,\rho,e,z$，必须有

$$
\boxed{\quad T_1=\varnothing\quad\text{或}\quad T_2=\varnothing
\quad\text{或}\quad T_1=T_2=\{c\}\ \text{对某个 }c.\quad}\tag{7}
$$

若有 $a\in T_1,b\in T_2$ 且 $a\ne b$，分别取实现这两个单项的两份解，就违反固定边引理。反之两个非空集合间没有异名格，只能都是同一单元素集。

**这比要求先求一份共同解少了什么。** 要反驳 (7)，可以在同一外侧和同一条边同一颜色下，分别给出两种单端避色。内部其他边无需共用。若 $M$ 小，完全不必先求整张图上的可用颜色集合。例如 $M$ 是一颗星的一部分，给定 $\rho$ 后，先检查它正常且合表，并确认外面没有占用所请求的颜色。再从 $M$ 每张表删去相邻外边已用的颜色，在触及 $q_i$ 的边上另删所请求的颜色。把 $e$ 的余表与 $\{z\}$ 相交。此时判断 $c\in T_i$ 恰是对这些表作一次互异代表检验。每次只处理一项请求。不能把该方法的方便性推广到一般形状的 $M$。

**限制。** 不能假定任意 $\rho$ 都有扩展。若 $M$ 逼近整个 $H$，判定 (7) 中的单端可行性依旧可能很难。$d>2$ 时从每个 $T_i$ 各取独立见证可能需要三份或更多解，不能用固定边引理 直接禁止它们的并集有互异代表。可以固定其余 $d-2$ 臂的互异色及供应方，再分别检查两组带这些要求的扩展，最后两臂各归一组。式 (7) 这时适用于删去已用根色后的两组候选。

<a id="limit"></a>
## 5　为什么不能反复混合就宣告结束

**固定一格会漏掉什么。** [旧稿 §7.9 的外图](../A53/P0_FIRST_OBSTRUCTION.md)里，指定异名格不可行，反向安排却可行。按其中 $st,sw,tw$ 的次序，旧解 $(c,d,b)$ 已经能在 $s$ 避开 $b$、在 $t$ 避开 $a$，这里 $d$ 只是色名。因此用它检查 (2) 时，允许更换根色安排后连混合都不需要。不能把该例说成换了安排也无法缩短。

**即使分歧集内恢复全表也可能不够。** 对任意 $k\ge3$，取 $k$ 元表 $P$ 和不同的 $a,b,z\in P$。取偶数 $n\ge4$。$H$ 有上下两条路 $u_1\ldots u_n$ 和 $v_1\ldots v_n$，每个 $u_jv_j$ 之间接 $k-2$ 条平行边。根边为 $pu_1,pu_n$，短表同为 $P\setminus\{z\}$。其余表全是 $P$。两外端之间没有直边。

- 在每束竖边上固定使用 $P\setminus\{a,b\}$，每色一次。下路固定交替使用 $a,b$。上路分别从 $a$ 和 $b$ 开始交替，得到 $\alpha,\beta$。因路长 $n-1$ 为奇数，每份解在两个外端空出的短表色相同。合起来却支持 $(a,b)$ 和 $(b,a)$。
- 分歧集是上路的全部 $n-1$ 条边。相邻边间有双向弧，故整个分歧图强连通。保持原共同外侧时，即使把上路各表全部开放，竖边也使每条上路边只能用 $a,b$，所以仍只有这两份解。分歧数可以任意大，两种根色安排均无法接回。
- 现在让两条路采用**同一个**色序列，前三条依次为 $b,z,a$，余下按 $b,a$ 成对接上。每个内点所见的两个横向颜色不同，竖边束就取 $P$ 内其余 $k-2$ 色。在两端的竖边束仍取 $P\setminus\{a,b\}$。左端缺 $a$，右端缺 $b$，两臂可以接回。这份解也给出普通 $k$ 行。

故不能以「给定一对解后，只需重染其分歧边」作为⑤的普遍保证。此族可染，式 (2) 的全局最小值是零。没有声称它满足极小反例的其他限制。

更一般地，逐边二选一永远不能使用两份解在某条边上都没用过的第三色。如果式 (6) 不能再下降，需改用式 (7) 一类允许全表的方法，或直接缩图。即使没有更近的两份混合，也不能认定在整个 $\Omega$ 中已达到式 (2) 的最小值。

<a id="next"></a>
## 6　交给⑤的具体任务

**④到⑤的另一种比较。** 从定理 1 的全长表坏例可[直接删边](LECC_ROOT_SWITCHES.md#full)。若要保证至少两条供色边，则在[定理 2a](LECC_PROOF_BLUEPRINT_2026-12-30.md#d2)取得的全长表图里，固定缺度点旁的一条空边，以另一端为根，按[式 (45)](LECC_ROOT_SWITCHES.md#fixed)比较。不能继承短表星的单点避色权限。★ 仍需排除所有试探受阻或只替换共同剩色。两份解的办法另有[有圈分量的逐边检验](LECC_ROOT_CYCLES.md#rows)。

**④交出了什么。** 从原来所有合法安排都失败，得到两份解比较时对所有安排同时生效的限制。对任意根度也能逐臂取见证。现在已经不用假设「同一删边先给出两个安排」，也不用预设所有臂的单端见证都能由两份解同时提供。**⑤仍需一条一般排除理由。** 把下面各条作为可选的证明步骤，未经核实的前提不能带到下一行。

| 先分清输入 | 可以直接检查什么 | 成功时原论证删掉哪一步 | 失败仍可能是什么 |
|---|---|---|---|
| 两臂且外端不同 | [重数上限](LECC_ROOT_TRIANGLE.md#choice)和[普通两行](LECC_ROOT_EVEN_PATH.md#rows) | 外端间有 $k-2$ 条边可直接缩图。同一偶路余表上有两个分别可行的异名格就能接回 | 未取得这种外侧，或只剩一个格，需核 (12) |
| 任意根度，任一可用的共同外侧 | [逐臂最小值 $r$ 与分量](LECC_ROOT_AGREEMENT.md#split)，[删行后的一种来源](LECC_ROOT_AGREEMENT.md#row) | 一组互异代表使某分量只收至多一项，就可以固定这个分量。每个分量都如此就全染 | 有分量要承受两项以上，或找不到满足 (11) 的行 |
| 已达到 $r$，某组代表的两项恰落在同一树分量 | [单端唯一性](LECC_ROOT_UNIQUE.md#unique)和[余表次序](LECC_ROOT_UNIQUE.md#prefix) | 任一请求有两份树内延伸就能严格缩小 $r$。只需一组根色 | 每项都唯一，或该分量有圈，或每组代表都给它至少三项 |
| 两臂的最短对，外端不在分歧集的圈上 | [端点度数和候选色](LECC_ROOT_BRANCHES.md#terminal) | 任一端度数超过二、两端都分支等情形都排除 | 内部仍可有圈。端点本身在圈上时不能借用度数界 |
| 两臂，分歧集为树，有两种顺序 | [两份解与完整二元余表](LECC_ROOT_BRANCHES.md#binary)，[接点限制](LECC_ROOT_BRANCHES.md#count) | 任意一张余表有第三色就矛盾 | 恰好两色可能真的锁住给定外侧，见[第 5 节](#limit) |
| 两臂，分歧集为树，只有一组安排也可 | [在原来相同的边上释放颜色](LECC_ROOT_UNIQUE.md#release) | 保住两份树内见证，只重选共同外侧。若一次放出 (26) 所禁的真色，就排除了原最短对 | 两份原见证也许不能都保留。必须允许更换见证，或给出别的严格下降 |

**可代回主稿的段落。** 在第③步已经取得真实单端见证后，取逐臂共同外侧使得未固定的实边数 $r$ 最少。对所有互异根色安排，由坏性有 $r>0$。按共端且余表有交分块。每组可供应的互异代表必须至少给每块两项请求。若有一块恰收两项且其原实边构成树，则两项各自的树内见证唯一，并且每个接点的子表都满足 (26)。〔此处须说明为何某种安排或某次重选必能违反这些限制，或怎样处理全部剩余结构。〕一旦得到更小的可用集合，即与 $r$ 的定义矛盾。若直接得到同一份外图解可接回，也就排除坏例。

**下一步的优先级。** 我优先检查能否用一次严格小图取解或普通行的替换来**改变共同外侧**。判据是要在原表上释放一个已证必须被占的真色，或换一批实边获得更小的可用集合。第 5 节已说明，反复研究任意给定解对内部的两色交换不够。若新办法只给某个指定外侧的更多必要条件，必须说明具体排除了哪些原来允许的输入。两臂不覆盖任意根度，树也不覆盖有圈分量。未有这样的归约时，不能去[定理 11](LECC_PROOF_BLUEPRINT_2026-12-30.md#d11)。

<a id="checks"></a>
## 7　哪些步骤有形式化证据

[本轮审查记录](../AUDIT_LOG.md)列明假设到原图的读回。以下各文件可在 Lean 4.14.0 及同版 Mathlib 环境中逐个检查。核验时把警告视为错误，七份源文件共列出 49 项公理依赖，至多为 `propext`、`Classical.choice`、`Quot.sound`。数学推导和形式化均由同一作者完成，尚无独立复核。

| 源文件 | 已核范围 | 仍由手证衔接 |
|---|---|---|
| [本稿，10 项](LECC_ALL_ROOT_ASSIGNMENTS.lean) | `initial`、`pin`、`mix_iff`、`closedHit`、`endBound`、`noNew`、`twoArmPin`、`feasible`、`forced`、`attain` | 极小图给取解权限、强连通分量、根色请求化为必换与必留、式 (6) 的规划读回 |
| [任意根度，6 项](LECC_ROOT_AGREEMENT.lean) | `splice`、`oneIsEnough`、`agreeOnReady`、`delay`、`twoCopies`、`twoLost` | 余表分量的构造、普通行和低阶权限 |
| [三角形，3 项](LECC_ROOT_TRIANGLE.lean) | `properFail`、`fullFail`、`extend` | 两种小图权限、平行边、虚边和普通见证的恢复 |
| [偶路，5 项](LECC_ROOT_EVEN_PATH.lean) | `forced`、`obstructs`、`alternating`、`evenBlocked`、`oneWorks` | 两条普通行对应的真实路和外侧兼容 |
| [分歧树，8 项](LECC_ROOT_BRANCHES.lean) | `linked_trans`、`partner`、`complementary`、`no_third`、`strict_pairs`、`prescribe`、`occupied`、`binary` | 从树到接点投影、端点度数和全部子枝的拼接 |
| [单端唯一性，9 项](LECC_ROOT_UNIQUE.lean) | `sameImage`、`witness`、`sameSide`、`samePosition`、`outside`、`incoming`、`forced`、`Shape.sealedAt`、`Shape.uniqueSide` | (22) 的原图来源、树实现 `Shape.Interface`、链序与共同外侧的改色 |
| [有圈分量，8 项](LECC_ROOT_CYCLES.lean) | `safe_plus`、`joint`、`forward`、`uniqueChange`、`readSegment`、`cap2`、`capMany`、`twoRounds` | 图上分段、拼接、森林唯一延伸及式 (33) |

[换色比较](LECC_ROOT_SWITCHES.md)为手证。编译有圈分量前须先将 `LECC_ROOT_UNIQUE.lean` 编译到搜索路径的同名 `.olean`。

这里没有以 Lean 验收一般规格，也没有对具体图做枚举或求解器搜索。

<a id="sources"></a>
## 8　查新、先例与适用范围

2026-12-30 检索 [arXiv 美式](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20coloring%22) 与 [英式](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20colouring%22)、[Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20coloring) 与 [英式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20colouring)（修订 4680）、Crossref 和 GitHub。另查预染延拓、两端请求、换色、树、增广路、列表的灵活性和匹配。OpenAlex 部分请求返回 429。部分 arXiv 树相关组合查询超时或限流，改用[站内搜索](https://arxiv.org/search/?query=list+edge+colouring+trees&searchtype=all)及后续成功请求。有关学位论文页面访问受限。没有找到可核实的一般静态证明或直接给出⑤所缺保证的定理，检索不穷尽。

- [完全图族预印本](https://arxiv.org/abs/2608.22895)的主张只覆盖特殊族。[平面图预染延拓](https://arxiv.org/abs/1709.04027)、[多重图上 Vizing 型预染延拓](https://arxiv.org/abs/2204.01074)和[树宽三的结果](https://arxiv.org/abs/1504.05252)有图类、色盘或表长条件。Casselgren 与 Petros 已发表的 [Edge Precoloring Extension of Trees II](https://doi.org/10.7151/dmgt.2461) 讨论统一色盘的预染与避色，核对了原文摘要和问题设定。这里每条树边有自己的余表。
- [换一条边的重构问题](https://arxiv.org/abs/1609.00109)、[顶点列表重构](https://arxiv.org/abs/2505.08020)、[Kempe 等价](https://arxiv.org/abs/2211.16728)和[动态图改色代价](https://arxiv.org/abs/2602.09497)使用的改色过程或余量不同。本稿只比较最终两份正常解，不要求用连续合法单边移动相连。[带请求的列表染色](https://arxiv.org/abs/2412.15927)、[平面图灵活性](https://arxiv.org/abs/2004.10917)及[带需求的路径延拓](https://arxiv.org/abs/2509.18936)不直接给出这里的同时可行性。未用[超图 Hall 条件](https://arxiv.org/abs/2608.10193)替代普通匹配定理。
- 实际用到的是 [Hall 定理](https://doi.org/10.1112/jlms/s1-10.37.26)及 [Mathlib 有限版](https://github.com/leanprover-community/mathlib4/blob/v4.14.0/Mathlib/Combinatorics/Hall/Finite.lean)。[在线反例源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/main/OnlineListEdgeColouring/Main.lean)、[Galvin 的二部情形](https://github.com/jtraverso/galvin-dinitz/blob/main/GalvinMultigraph/Local/Main.lean)、[DP 对应染色](https://arxiv.org/abs/1705.04883)分别限定了三种可移植范围。所读 [OMA 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean) 含占位，所读 [R3 归约](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-list-edge-colouring-conjecture.R3.lean) 仍有前提。未重新编译这些外部项目。
- 项目内比对[旧三色稿 §7.9](../A53/P0_FIRST_OBSTRUCTION.md)、[分歧图混合](../A53/mix_scc.md)、[双覆盖的分歧](../A53/LECC_COVER_SYNC.md)、[删行的禁配](LECC_ROW_CONFLICTS.md)及[第②步记录](LECC_STAR_SCREEN.md#checks)。固定一格的可达性及单端避色已有先例。本文重点是允许整组根色改选后的共同限制，并核对哪些步骤仍须交出新的外侧。
