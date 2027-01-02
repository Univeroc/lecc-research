# 第⑤步　多组根边同时转移、严格缩图和局部占色的上限

2026-12-31 · [目标规格](GeneralListEdgeColoringSpec.lean) · [证明计划](LECC_PROOF_BLUEPRINT_2026-12-30.md#d2) · [旧单点推论](LECC_STAR_SCREEN.md#actual) · [全部根色安排](LECC_ALL_ROOT_ASSIGNMENTS.md#next) · [固定树内两解的限制](LECC_ROOT_UNIQUE.md#release)

**一般静态 LECC 仍未证明。** [定理 7](#batch)给出严格少边的充分条件。一次移走多组根边，能利用其余单删时被占的普通行。一个四行例子分开了单删和多删。[定理 8](#limit)证明，当外端互异、满度且相邻长表各自包含相应短表时，这个判据对所有移动方式都失效。剩下的问题是局部的占色能否延伸到同一份外图解，见[缺口与量词](#gap)。另有[新增边避色](#probe)及[满度点拆分](#split)两项局部结果。手证自查，十三个局部 Lean 定理已编译，未作独立复核。[核验与附录](#validation)包含两份源码的全文。

**在线检查**　先读取全部静态表，再选缩图和测试颜色。  
**核定向检查**　普通行仅证明小图仍有普通见证，不假定一般线图存在核完美定向。  
**DP 检查**　新边两端必须用同一真色，所有占色与避色要求都按原色名读回。任意对应染色不能直接沿用。

## 1　极小性和可加的边

固定最小失败参数 $k\ge3$。由[计划中的 2a](LECC_PROOF_BLUEPRINT_2026-12-30.md#d2)可进入 $U_k$ 分支。这里将入口作为前提，以下的少边证明只需假设存在 $U_k$ 坏例。在这些坏例中重新按实边数取最小 $n$，图、根、表同时允许变化。图连通，无环边，平行实边有身份，给定普通正常 $k$ 边染色。根 $p$ 的 $d$ 臂 $s_i=pq_i$ 各有表 $A_i$ 长 $k-1$，$1\le d<k$。$H=G-p$ 各边表长 $k$。不继承原全长表坏例的少边性，也不预选最小分歧对。

写 $F_v$ 为 $H$ 中接触 $v$ 的边集，$C_v(\tau)=\tau(F_v)$。对每份正常合表的 $H$ 解 $\tau$，剩表 $A_i\setminus C_{q_i}(\tau)$ 不可能有互异代表。这是坏性。取解还需要严格小图。

**引理 1。** 在 $H$ 的一个缺度点 $u$ 的每张关联表至多删一项，所得限制记为 $D$，允许全不删。另添 $t<d$ 条边，可加点，要求无环边、有普通 $k$ 行，且含 $u$ 的分量在 $u$ 仍缺度，其他有边分量各有一个缺度点。新边给任意 $k$ 元表，接触 $u$ 时可直接给 $k-1$ 元表。则有一份满足 $D$ 的原 $H$ 解也能延伸到所有新增边。

证明只需逐分量任选上述缺度根，必要时把关联表再任意缩至 $k-1$ 项，调用 $n-d+t<n$。孤点忽略。若 $D$ 为空且没有短表，只要求各有边分量有某个缺度点。特别地，$t=0$ 时，$H$ 的每个分量有原根割口，自动满足条件。凡使用固定普通行添边时，仅需检查两端在该行都空、同一行新边构成匹配。也容许重选整个普通见证。若 $d=1$，在唯一外端避开任选的一个短表色就能接回，故下文可取 $d\ge2$。

<a id="probe"></a>
## 2　把必占色转成同一份解上的避色

记 $\Omega_D$ 为满足 $D$ 的所有 $H$ 解。设准备添加若干实边 $g_j=v_jw_j$，遵守引理 1。若已知

$$
B_j\subseteq\bigcap_{\tau\in\Omega_D}\big(C_{v_j}(\tau)\cup C_{w_j}(\tau)\big),
\qquad |B_j|<\ell_j,
$$

其中 $\ell_j$ 是新表允许的长度，通常为 $k$，接触指定根 $u$ 时可用 $k-1$。给 $g_j$ 配 $B_j$ 再加任意 $\ell_j-|B_j|$ 个互异的表外候选 $X_j$，这里表外指 $X_j\cap B_j=\varnothing$。则

$$
\exists\tau\in\Omega_D\quad\exists (x_j)_j\qquad
x_j\in X_j\setminus(C_{v_j}(\tau)\cup C_{w_j}(\tau)),
\quad x_j\ne x_h\ \text{若 }g_j\sim g_h.
\tag{1}
$$

取引理 1 的扩展解即可。每个 $B_j$ 的色在限制回 $H$ 后已被至少一端使用。允许这一端随颜色和真解变化。也可按添加顺序使用条件，前面若干条边已保证的限制可以参与证明下一条边的必占集，最后仍只调用一次少边性。

若存在 $\ell_j$ 种在两端并集中必占的颜色，直接把它们给一条新边即可矛盾。单边时，更精确地，定义

$$
J_D(v,w)=\{x:\forall\tau\in\Omega_D,\ x\in C_v(\tau)\cup C_w(\tau)\}.
$$

只要能按引理 1 加这条边，就有 $|J_D(v,w)|\le\ell-1$。达到上界时，对每一个 $x\notin J_D(v,w)$ 都可另外取一份解同时避开它。多条边时，式 (1) 同时给出这些要求，与逐条应用单边界不同。

<a id="two"></a>
## 3　两臂时，允许重选整份外图解的读回

令 $d=2$，$u=q_1\ne v=q_2$，$A=A_1,B=A_2$。选 $a\in A\setminus B$，对 $u$ 的每条表删去 $a$（如果存在）。于是对每份 $\tau\in\Omega_D$，
$$
C_v(\tau)=B .
\tag{2}
$$
因为若有 $b\in B$ 可用，原根直接取 $(a,b)$。又 $|F_v|\le k-1=|B|$。这也是[旧定理四](LECC_STAR_SCREEN.md#actual)的第一种情况。如果 $D$ 能保证每解在 $u$ 空出至少两种 $A$ 色，同样得到 (2)。

**定理 2。** 在上述两种保证 (2) 的删法之一成立时，设 $w\ne u,v$，若 $H+vw$ 有普通 $k$ 行，则对任一 $x\notin B$ 都存在同一份 $\tau\in\Omega_D$ 使 $v,w$ 同时不用 $x$。因此 $H$ 中不可能已有一条 $vw$ 边 $f$。允许新边平行于原边。

证明如下。$u$ 仍缺度。$v$ 在 $H$ 度为 $k-1$。若 $v$ 所在分量不含 $u$，则 $u,v$ 分属不同分量，可以各自按小图权限避开一对异名请求并拼回，已矛盾。所以 $u,v$ 在同一分量，且 $H$ 连通。新边给 $B\cup\{x\}$，由 (1) 得断言。若已有 $f$，选 $x\in L(f)\setminus B$，将 $f$ 改成 $x$，其旧色 $b\in B$ 现在空出，根边用 $a,b$。若 $D$ 保证两色可用，就从中挑与 $b$ 不同者。只有这最后一步改原解，未要求上一轮的树内见证继续存在。$\square$

若可添加的边就是 $vu$ 且添加后 $u$ 仍缺度，则新边可直接用短表 $B$，与 (2) 矛盾。这里 $u$ 满度后即不可这样使用。

**向远处延伸。** 对 $x\notin B$ 设
$$
S_x=\{z\ne u,v:\exists f=vz\text{ 于 }H,\ x\in L(f)\}.
$$
在满足 (2) 的每份解上，$S_x$ 的所有点都必须被不经过 $v$ 的 $x$ 色匹配覆盖，否则如上可改一条边。于是对每个 $w$ 满足定理 2 的普通行条件，在删除 $v,w$ 且只保留删项后仍含 $x$ 的边时，仍须有一份匹配覆盖 $S_x$。这给出只读图表的排除。旧判据只删除 $v$，此处可以使必经的另一个匹配端点也被删去。不同 $w$ 可有不同见证。

<a id="bundle"></a>
## 4　同表两臂也可检验，允许各平行边异表

仍取 $d=2$，$u\ne v$，现在任意选 $a\in A$，只令 $D$ 在 $u$ 避开 $a$。写 $P=B\setminus\{a\}$。所有 $\tau\in\Omega_D$ 都满足 $P\subseteq C_v(\tau)$。非同表可直接用第 3 节，以下处理 $a\in B$，故 $|P|=k-2$。

对 $w\ne u,v$，要求 $H+vw$ 有普通 $k$ 行。令 $\mathcal F$ 为 $H$ 中所有 $vw$ 实边，$m=|\mathcal F|$。对 $z\notin P$ 令 $h(z)$ 为 $\mathcal F$ 中表含 $z$ 的实边条数。定义
$$
U=\{z\notin P:h(z)\ge2\}.
$$

**定理 3。** 若 $|F_v|=k-2$，则每个 $h(z)$ 均为零，故 $m=0$。若 $|F_v|=k-1$，则 $|U|\le1$。此外，在 $|U|=1$ 时，对每一个 $z\notin P\cup U$，都有一份 $\tau\in\Omega_D$ 在 $v,w$ 同时避开 $z$。若 $h(z)=1$，这样的解中唯一列 $z$ 的 $vw$ 边必须使用 $P$ 外色。

**证明。** 对任意 $\tau\in\Omega_D$，若 $v,w$ 同时空出 $z\notin P$，则每条列有 $z$ 的 $vw$ 边，均可单独改取 $z$。这项修改保留 $D$，故这条边的旧色不能属于 $P$，否则得到一份不再占满 $P$ 的解。对同一份 $\tau$ 作这些分别的比较，得到
$$
\left|\bigcup_{z\notin P\cup C_v(\tau)\cup C_w(\tau)}
   \{f\in\mathcal F:z\in L(f)\}\right|\le |F_v|-|P|.
\tag{3}
$$
右端为零或一。于是 $J_D(v,w)$ 包含 $P$ 和所有 $h(z)>|F_v|-|P|$ 的 $z\notin P$，套用第 2 节的 $k-1$ 界。如果 $|F_v|=k-2$ 且存在一条 $f$，仅它就贡献至少两个 $P$ 外色，已超过上限。若 $|U|=1$ 且 $|F_v|=k-1$，已有 $k-1$ 个必占色，得到其余结论。$\square$

特别地，$A=B$ 时，若某个 $a\in A$ 出现在两条 $vw$ 实边的表上，同时某个 $B$ 外色也出现至少两次，就有严格少边的读回。它不要求这两个颜色来自同一对表。两条同表平行边总满足排除条件，因为这张 $k$ 元表至少有两项不在 $P$。

**一个带余量的版本。** 由 $H+vw$ 取扩展，用新色 $z$ 替换一条旧边 $f$ 时，只需要有办法把它原来的颜色释放。若先对 $\mathcal F$ 作一次内部换位，$z$ 能替换的位置还会增加。具体地，在每一份解中，保持束外不动，把每条旧边原色作为一个有身份的位置。若 $L(f)$ 含 $g$ 的旧色，画 $f\to g$。从所有列 $z$ 的边逆向可达的每一条 $f$，都可以沿一条简单有向路依次改用下一个旧色，末条用 $z$，恰好释放 $f$ 的旧色。故 (3) 的左侧还可替换为这个并集的全部前驱数。无需将不同路径同时实施。

<a id="all"></a>
## 5　任意根度，实际合并所有可删副本

在引理 1 的条件下新增 $t<d$ 条边，每条为某条旧边 $f$ 的平行副本，表包含于该旧边在约束 $D$ 下的表。可对一条旧边多次复制。同一束中各条原实边仍保有单独身份。取扩展解 $\sigma$。每个原实边 $f$ 连同它的副本组成一组 $G_f$，色集记为 $Z_f$。在每组内任选一个副本或原件的颜色给 $f$，都得到 $\Omega_D$ 中的一份解。不同组可以独立选择，因为这些颜色本来就出自同一个正常解。额外短表若令副本列表无法包含于原表，须另证可解码，不在此规则内。

对每个根请求 $(i,c)$，$c\in A_i$，若 $\sigma$ 在 $q_i$ 未用 $c$，这项无需删边。否则它对应唯一一条取 $c$ 的边，记所属组为 $G_f$。令 $b_f=|G_f|-1$。一组互异根色 $\lambda$ 能用这种办法接回，**当且仅当**每组收到的请求数至多 $b_f$。因为一组最终须留下一个颜色，而所有被要求释放的颜色互异。每组任选一个未被要求释放的颜色就给出一份共同解。这也处理了平行根臂以及两个请求触及同一实边两端的情况。

若每个出现在根短表中的颜色 $c$ 在所有可请求它的位置上，或者都不受限制，或者都由同一组阻挡，可以把颜色先接到相应组，再从组按容量接到终点，配合源到臂、臂到颜色以及颜色容量一，求一次整数流。一般情形直接遍历所有互异代表，逐一检查容量，不能把颜色经过哪个组和来自哪一臂分开。这个计算只检验给定扩展解的读回。

**一条不需要真解在手的排除。** 假定 $d$ 条根臂全接同一点 $q$。由[原平行根边论证](LECC_STAR_SCREEN.md#parallel)，未被直接排除时，$|F_q|=k-d$ 且短表均为同一个 $A$，$|A|=k-1$。此时每一份原 $H$ 解在 $q$ 仅用 $A$ 内颜色。若能向 $H$ 加 $d-1$ 条原 $q$ 边的平行副本并保有普通 $k$ 行，则严格少边反证。确实，以 $q$ 为新根，它的度恰为 $k-1$，在全部旧边和副本上都删去同一个任选的 $a\in A$，原本没有时任删一项，同组用同一删法。由极小性可染。$q$ 处 $k-1$ 个互异颜色至少有一个不属于 $A$，保留它所在组的这个取值，其余组任意保留一项。限制回 $H$ 后，$A$ 中至少空出 $d$ 色，根边可全配。

这项排除有一条重要的上限。旧稿已证明该平行情形中每个 $q$ 的邻点在 $H$ 满度，故不能直接新增这些平行副本。第 5 节的最后一项单独不记为新增排除。下文检查如何不借用真实的空行。

<a id="remote"></a>
## 6　满度邻点不接新边，改在远处兑现一组约束

仍考虑全平行根臂。令 $m=k-d=|F_q|$。任给 $a\in A$，记 $K=A\setminus\{a\}$，$|K|=k-2$。选 $d-1$ 个位置 $w_j\ne q$，允许重合，条件为 $H$ 加上这些 $qw_j$ 实边后仍有普通 $k$ 行。位置可以离 $q$ 任意远，不要求它们是 $H$ 的邻点。给每个位置选一个 $x_j\notin A$。

**定理 4。** 在坏性假设下，存在同一份 $H$ 解 $\tau$ 和非空位置集 $I\subseteq[d-1]$，使得

1. $C_q(\tau)\subseteq K$。
2. $j\in I$ 的 $x_j$ 互异，且每个相应 $w_j$ 在 $\tau$ 中都避开 $x_j$。
3. $j\notin I$ 可同时取得互异代表，代表来自 $K\setminus(C_q(\tau)\cup C_{w_j}(\tau))$。

**证明。** 在加边图上以 $q$ 为缺度根，旧边在 $q$ 统一删去 $a$，没有则任删一项。新边用短表 $K\cup\{x_j\}$。新图恰有 $n-1$ 条边，$q$ 度 $k-1$，$H$ 连通，故有解。保留旧边得 $\tau$。坏性迫使旧 $q$ 边仅用 $A$，删项后仅用 $K$。由于 $q$ 共需 $k-1$ 种颜色，新边至少一条取各自的 $x_j$，集合记为 $I$。余下新边就是第三项要求的匹配。$\square$

**共同颜色的加强。** 若 $x_j=x$ 对全部 $j$ 成立，则 $I=\{j_0\}$，其余 $d-2$ 个位置恰好用遍 $K\setminus C_q(\tau)$。所以对于任何测试位置族，都存在同一份避 $a$ 的 $H$ 解和一个位置 $j_0$，该点避 $x$，其余点按位置分别空出全部未用的 $K$ 色。若位置都在同一个点 $t$，则
$$
a\notin C_q(\tau),\qquad x\notin C_t(\tau),\qquad C_t(\tau)\cap K\subseteq C_q(\tau).
\tag{4}
$$
取任意新的 $x$ 或 $a$ 时解都可改变。单独在 $t$ 避色原本就是旧权限，不把它算作改进。

**怎样只读列表和普通行得到否决。** 对 $x\notin A$ 定义
$$
S_x=\{v:\exists f=qv,\ x\in L(f)\}.
$$
每份原 $H$ 解的 $x$ 色边都不经过 $q$，却必须覆盖 $S_x$，否则单改一条边为 $x$ 就能配完全部根臂。对于定理 4 的同色输入，可以先枚举 $q$ 的旧边互异取色 $c_f\in K\cap L(f)$，再枚举 $j_0$ 及将 $K\setminus\{c_f:f\in F_q\}$ 双射给剩余位置的全部方式。对每一项同时检查

- 不经 $q,w_{j_0}$ 的 $x$ 色匹配覆盖 $S_x$。
- 对各 $j\ne j_0$，如果分给该处的真色为 $b$，则对应匹配不经过 $w_j$。对每种 $b\in K$ 必须同时保留已指定的 $q$ 边。
- 可加上更多必占点。例如一个点有 $h$ 条相关边，扣去上述已经禁用的色后，若这批边的色并集恰有 $h$ 项，则每项都必须在该点出现。更一般地，单独删某色后没有互异代表也足以断定该色必占。
- 各个被选的色匹配不能用到同一条实边。只要求覆盖已证必占点，无需先把所有边染完。

如果每种枚举都被必要条件排除，则原图可染。因为小图解存在，若限制回 $H$ 后 $q$ 已用了 $A$ 外色就可直接接回，否则从该解得到上述枚举记录，失败的必要条件中凡依靠 $S_x$ 的那一步均可用单边释放读回。只由正常性推出的条件在真实记录上不会失败。保留一项记录仍不足以证明能从整图得到它。

**普通行不必从原见证逐项读出。** 例如 $H$ 阶数为偶数时，任一在 $q$ 空的普通行在外面还有一个空点，因每行覆盖偶数个点。任选 $d-1$ 条这样的行，每条行可各挑一处。因此此时定理 4 保证有可用的位置族，而且对每种选法都成立。若 $H$ 为奇数阶且所有行都恰缺一个点，那么 $|E(H)|=k(|V(H)|-1)/2$，加任何一条内部实边都超过普通匹配容量。需另想办法处理这类输入。


<a id="split"></a>
## 7　先删表项再拆点，满度点也能给出空行

**定理 5。** 第 5 节全平行情形可作如下加强。先选 $a\in A$，在 $q$ 每张旧表删去 $a$，没有则任选一项，得到 $k-1$ 项的表，其余表不变。对 $q$ 以外的任意点 $w$，允许把关联边分组，要求不同组的边在**删后**没有公共表色。将 $w$ 按这些组分成不同点。一处或多处可同时操作。若拆点后可加 $d-1$ 条 $q$ 边副本并保有普通 $k$ 行，则原图可以严格少边读回。这里副本复制原件在拆点后的两个端点，以及已经缩短的表。

证明如下。拆点不改变实边数，原普通见证仍合法。新增后以 $q$ 为缺度根，度为 $k-1$。不含 $q$ 的任何有边分量都含有一个真拆点留下的部分点，故有缺度点可任意缩表调用 $U_k$。图共 $n-1$ 条边。$q$ 处必须出现 $A$ 外色，保留该边所属组的这个颜色，其余组任取，去掉副本。全部原件仍合删后的表，故可还原所有拆点而不发生同色冲突。最后接回 $d$ 条臂。这个证明不要求拆点在原长表下已经可行。

还有一个可检验的推广。对每个拟加副本，若原边为 $qv$，其删后表在 $A$ 外含 $x$，可以给副本用 $K\cup\{x\}$，并将其外端放在某个点 $w$，只要求每一条旧的、接触 $v$ 且删后仍允许 $x$ 的非 $q$ 边也接触 $w$。此时若旧 $q$ 边已有 $A$ 外色，直接丢掉所有新增边。否则必有一条新增边取了指定的 $x$。删新增边后，把对应旧 $qv$ 改成 $x$。$q$ 原来无 $x$，$v$ 的可能冲突刚由该条新增边排除。再还原拆点。此法只保护要改的那个颜色，不要求新边与原边全表相同。还要保证 $x$ 在旧 $qv$ 的删后表中，如本段前提所述。缩图的普通行、无环边、各分量缺度仍须核实。

### 一份可直接复算的实例

取 $k=5,d=2$，根臂均为 $pq$，短表均为 $A=\{1,2,3,4\}$。$H$ 的顶点为 $q,0,1,2,3,4$。下表各列为普通行，同行中的数字串表示两个端点，行号不是真色。

| 行 0 | 行 1 | 行 2 | 行 3 | 行 4 |
|---|---|---|---|---|
| $q0$ | $q1$ | $q2$ | $01$ | $03$ |
| $14$ | $02$ | $13$ | $24$ | $12$ |
| $23$ | $34$ | $04$ | $pq$ | $pq$ |

令 $P=\{1,2,3,4,5\}$，$Q=\{2,3,4,5,10\}$，$R=\{1,6,7,8,9\}$。接触 3 的边用 $R$，边 $01,02,04$ 用 $Q$，其余 $H$ 边用 $P$。$q$ 的三个外邻点均满度。$5$ 色匹配 $04,12$ 能同时覆盖三个邻点。按
$$
(q0,q1,q2,01,02,03,04,12,13,14,23,24,34)
$$
的顺序，$(1,2,3,3,4,8,5,5,7,1,1,2,6)$ 是一份不能原样接根的真实 $H$ 解。旧平行根臂[式 (2a)](LECC_STAR_SCREEN.md#parallel)中 $X=\{5\}$ 是唯一非空选择。各邻点都有三条非 $q$ 边同时含 5 和 $A$ 中除 1 以外的三色，故 $Y$ 含 2、3、4 中任何一色时 $|D_v|\ge3$，足以通过。$Y\subseteq\{1\}$ 时另一侧的两个位置已经足够。

在 $q$ 各表删 1 后，可在 0 处分离 $03$，该边的 0 端改为 $s$。原来 $03$ 与 $q0$ 仍有公共色 1，不能直接按原表分开。行 4 改为 $s3,12,q0'$，新增一条 $q0$ 副本。令 $q0,q1,q2,q0'$ 取 $2,3,4,5$，其余按上面顺序从 $01$ 起取 $10,3,8,4,5,7,1,1,2,6$。这是一份具体小图解。保留 $q0'$ 的 5 给 $q0$，还原 $s$ 到 0，两条根边取 $1,2$。**任一**小图解都能按定理 5 读回。此例检验满度邻点和 (2a) 不能单独挡掉这种方法，不声称它通过全部项目旧判据。用 Python 检查了普通行、(2a) 的所有 $Y$，并寻得上列两个取值，不用计算证明定理 5。


<a id="shift"></a>
## 8　任意根度的直接缩图，将邻星的一部分转到根

不要求全部臂平行，也不要求只剩两项请求。选一邻点 $u$，令 $J$ 是全部 $pu$ 臂，$r=|J|$，$P_0$ 是其余 $d-r$ 臂，$F=F_u$。取 $X\subseteq F$，置 $Y=F\setminus X$。删 $J$，把 $X$ 各边在 $u$ 的端点移到 $p$，另一端保持。要求

1. $|P_0|+|X|< k$，新图有普通 $k$ 行。可直接检查原行在 $P_0\cup X$ 上是否互异，也可重选。没有自环，因为 $F$ 中没有接触 $p$ 的边。
2. $X$ 各边的表缩成 $k-1$ 项 $B_f$，其他边沿用原表。若 $f\in X,g\in Y$ 在新图中不再共端，要求 $B_f\cap L(g)=\varnothing$。若其另一端相同，它们在新图中仍相邻，不用这项检查。
3. 对每个非空 $I\subseteq J$，记 $U_I=\bigcup_{i\in I}A_i$。在 $U_I$ 与 $P_0\cup F$ 间按删后的表项作二部图，记最大匹配数为 $\nu_I$。要求
$$
\nu_I\le |U_I|-|I| .
\tag{5}
$$

**定理 6。** 三项成立时可严格缩小。小图有 $n-r$ 条边，$p$ 作缺度根。若有不含 $p$ 的有边分量，它必含 $u$，而 $u$ 已缺度。若 $p$ 孤立，在 $u$ 缩表即可。小图解在 $X$ 保持取色并移回 $u$，由第 2 项仍正常。此时 $U_I$ 中在 $p,u$ 至少一端被用的不同颜色至多 $\nu_I$，因为每色选一个实际占据位置即得匹配。故每个 $I$ 的可用并集至少有 $|I|$ 种颜色，由 Hall 定理同时补回 $J$。$\square$

**单臂的直接形式。** 若 $pu$ 仅一条，取 $a\in A_i$，其余臂的表及 $Y$ 表中均无 $a$，且 $X$ 的删法能同时消去 $a$ 与第 2 项要求的跨组冲突，则直接用 $a$ 即可。不需要先取得一份碰巧在 $p$ 避开 $a$ 的删臂解。只要实际移走的是 $F$ 的真子集，就没有把 $p,u$ 整体收成一点。若 $X=\varnothing$，则须与原来的直接删臂判据去重。

**更灵活的读回。** 第 2、3 项可以一起换成一个有限匹配判据。保留小图中不属于 $F$ 的所有取色。对每条原 $f=uz\in F$，从 $L(f)$ 中删去 $z$ 已保留的相邻色，得 $T_f$。对 $i\in J$，从 $A_i$ 删去 $P_0$ 的取色得 $T_i$。要求 $(T_e:e\in F\cup J)$ 有互异代表。这恰好决定能否保留这些边界、同时重选整个 $u$ 星。即使 $X$ 和 $Y$ 原色相撞，也只须完成一次匹配。

要预先证明所有小图解都能读回，只需枚举小图中 $P_0\cup F$ 和所有接触 $F$ 远端的边在小图表下的正常局部取色，逐份检查上述匹配。已转到 $p$ 的 $X$ 仍必须参与小图局部取色，测试原图匹配时才把这部分占位撤掉。枚举失败的局部状态未必能扩展，不据此声称有反例。若只靠表和行作无条件排除，则用 (5) 即可。

<a id="batch"></a>
## 9　同时删多组根臂，按原端点检验全部安排

**定理 7。** 选择任意非空根臂集 $J$，允许端点相同或不同。记 $s=|J|$。删掉 $J$，从 $H$ 选若干边 $X$，每条只移动其一个端点到 $p$，可从不同邻星移动。其他所有边不动。给 $X$ 的表各删一色，其余原表不变，记存留边的这些表为 $B_e$。要求

- $|X|\le k-d+s-1$，新图有普通 $k$ 行。用原行时只需剩余根边与 $X$ 的行号全异。允许新平行边。
- 每一对原来相邻而移动后不相邻的存留边，删后表不交。能通过其他方法确保它们必异色时也可直接使用该保证。
- 对各非空 $I\subseteq J$，作下面的真色计数。

对 $i\in I$，$T_i$ 是所有在**原图**接触 $p$ 或 $q_i$ 的存留边。$U_I=\bigcup_{i\in I}A_i$。称 $Z\subseteq U_I$ 可被占满，若能给每个 $z\in Z$ 选一份存留实边集合 $M_z$，满足

1. 每一 $M_z$ 在原图中是匹配，每条被选的 $e$ 有 $z\in B_e$。
2. 不同色的 $M_z$ 边不交。
3. 对每个 $i\in I$ 和每个 $z\in Z\cap A_i$，有 $M_z\cap T_i\ne\varnothing$。

要求
$$
\max\{|Z|:Z\subseteq U_I\text{ 可被占满}\}\le |U_I|-|I| .
\tag{6}
$$
这只检查可能挡住 $I$ 的一批边，无须把匹配延伸到整图。必要时可再要求 $M_z$ 同时也是移动后图的匹配。若所有被删臂的外端相同，给每个颜色留一条位置就够。删去该端的整束根臂时恰回到 (5)。

**证明。** 新图边数 $n-s$，根仍缺度。若 $p$ 孤立或另有有边分量，每个不含 $p$ 的有边分量必有原来接触被删边、或因移动失去关联边的点。因原图连通而新加的关联只接向 $p$，这些点缺度。故小图可解。按原身份移回实边后正常性由第二项保证。对每个 $I$，若真色 $z$ 消失于 $I$ 各臂的剩表并集，则其全部实际占色边在每个原先列 $z$ 的被查臂旁都有占位。由同一份小图解收集这些颜色的实际位置就满足 1–3。故消失色数由 (6) 控制，Hall 给出 $J$ 上的同一组互异代表。所有剩余根臂继续用小图解的取值。$\square$

**不枚举 $Z$ 时的直接检验。** 如果预选 $J$ 上一组互异 $\lambda_i\in A_i$，使删项后 $\lambda_i$ 在 $T_i$ 的所有表里都消失，就已保证 (6)，因为每个 $I$ 至少留下 $|I|$ 种永远无法占满的颜色。一条实边若同时需要删除两种不同颜色，这套选法不可用。保留的根臂不能再缩短。若这些保护色不能预选，(6) 仍允许根据小图解重配。

### 只动一束无法通过 (5)，多束一起能通过 (6)

取 $k=4,d=3$，三臂 $pu,pv,pw$ 的普通行为 $1,2,3$，短表分别为 $123,234,345$。下面用连写的个位数表示集合。三点 $u,v,w$ 到 $x,y,z$ 全部相连，普通行和表为

| 起点 | 到 $x,y,z$ 的行 | 到 $x,y,z$ 的表 |
|---|---|---|
| $u$ | $4,3,2$ | $1678,\{2,3,9,10\},1678$ |
| $v$ | $3,1,4$ | 均为 $3467$ |
| $w$ | $2,4,1$ | 均为 $3456$ |

再加 $x',y',z'$ 三点成三角形，$xx',yy',zz'$ 分别用行 $1,2,3$，每条三角边用对面接线的行，六张表任选四元表。此时原普通行合法，去根后非二部。

只删一条根臂，$X$ 最多有一条边。对于 $pu$，即使动一条，仍有一张 $u$ 边表列 1，余两根边可分别在关联图中匹配 2 和 3。对于 $pv$，可用两条余根边匹配 2 和 3，另有原 $v$ 边列 4。对于 $pw$，可用两余臂匹配 3 和 4，另有原 $w$ 边列 5。因此三种单删的 (5) 都失败，这一结论容许普通行重选。

同时删 $pu,pv$，将 $ux,uz$ 的 $u$ 端移到 $p$，各删色 1。新根三边普通行为 $4,2,3$，两张删后表均是 $678$，与不再相邻的 $uy$ 表不交。移回后 $pu$ 可以取 1，$pv$ 可以取 2，因为 $pw$ 列表不含 1 或 2，$v$ 的三张表均不含 2。$uy$ 可能用了 2，不阻挡 $pv$。这个例子说明只记全局用色并集会漏掉实际下降。缩图后的每一份解都能这样读回。

[局部枚举](LECC_ROOT_DESCENT_check.py)还核对了原始单点删项方法的区别。三颗邻星共九条边，按真实邻接与各自列表枚举，共有 3874 个无法原样接回的局部记录。逐个指定 $u,v,w$ 上三条表各删一项，共各 64 种删法，每种删法漏掉的坏记录数最小值分别为 844、794、52。故不能靠那类单点删项把所有局部记录直接变好。记录是否能延伸到外面六条边不作为前提。这里只分开两个判据，未声称排除所有旧方法。


<a id="limit"></a>
## 10　对所有删臂集合同时成立的上限

**定理 8。** 假设 $d\ge2$，外端 $q_i$ 互异，都在 $G$ 中满度，并且
$$
\forall i\quad\forall f\in F_{q_i},\qquad A_i\subseteq L(f).
\tag{7}
$$
那么第 9 节中，**不论如何选非空 $J$，不论如何选 $X$、移动哪一端、删哪一色及重选普通行**，只要保留 $|X|\le k-d+|J|-1$ 的预算，(6) 就一定失败。该结论不假设坏性，不假设可染性。

证明分两步。

1. 必有一个 $i\in J$，使 $F_{q_i}$ 中至少一条边不属于 $X$。若 $|J|=1$，则 $|X|\le k-d\le k-2$，而 $|F_{q_i}|=k-1$。若 $|J|\ge2$，两处 $F_{q_i},F_{q_j}$ 不可能相同。相同意味着全部 $k-1$ 条边都平行连接这两点，这两点在 $H$ 缺同一普通行，原来的 $s_i,s_j$ 在 $p$ 就不能异行。因此仅两处的并集就至少有 $k$ 条边，超过 $|X|$。
2. 取这一个 $i$。$A_i$ 中每个单色在那个未缩表的位置都有资格。任意两个或更多颜色合计能去全部 $k-1$ 个位置，因为每张旧表包含 $A_i$，现在至多少一项。Hall 定理给出由 $A_i$ 到 $F_{q_i}$ 的单射。于是对 $I=\{i\}$ 可以取 $Z=A_i$，每种颜色只需一条匹配边，甚至在移动后图中也自动形成该色的匹配。式 (6) 的右端只有 $|A_i|-1$，矛盾。$\square$

**为什么这个限制重要。** 它排除的是通过第 9 节的局部占位上界来普遍证明⑤的可能性。它不保证这 $k-1$ 个指定位置能同时在某份小图解里取到所需颜色。如果只加强每色内部的匹配条件，单色只用一条实边仍会通过。

例如 $k=5$，从顶点 $t,0,1,2,3,4$ 的完全图删 $t0,t1$ 得到 $H$。原来第 $j$ 行是 $tj$、$(j-1)(j+1)$、$(j-2)(j+2)$，数字模五。用 $p0,p1$ 分别补进行 0 和 1。长表全为五种行色，短表同为去掉行色 4 的四元集。原普通见证本身可染，同时满足 (7)。这说明第 8 定理真能挡住整套局部判据。不能把它解释成已经构造极小坏图。第 8 定理也允许各条 $L(f)$ 在 $A_i$ 以外的那一色彼此不同，或其他边完全异表。

<a id="gap"></a>
## 11　交回主对话的结论和缺口

| 已核内容 | 取得的输出 | 仍不允许推断的事 |
|---|---|---|
| [必占色与新增边](#probe)、[两臂](#two)和[同表情形](#bundle) | 真实的同时避色，或可直接接回的单边替换 | 添边须有普通见证，不能对满度点直接添边 |
| [多副本](#all)、[远处避色](#remote)与[删项后拆点](#split) | 某些外邻点满度的情况仍能构造严格少边图 | 不能保证任何输入都有所需空行或拆分 |
| [多组转移](#batch) | 一次少边取解后，任意小图解可合并全部指定根臂。实例如实分开单删与多删 | 未证明一般极小坏例中有可通过的选择 |
| [普遍上限](#limit) | (7) 下对所有 $J,X$ 都否定 (6) | 不否定更换外侧、重染更多边或原图可染 |

**尚缺的量词。** 对每一个假想的最少边 $U_k$ 坏例，在前述排除均失败的条件下，需要独立保证下列任一输出，或给出别的矛盾。

- 存在一张严格小图 $G'$，其普通行、所有表长和缺度根可核对。给出一个不先使用原图解的读回规则，使每一份 $G'$ 解能读回原图。若只对部分解有规则，必须另外证明至少能取得一份满足该规则的解。在 (7) 下若用转移，需控制单色匹配同时延伸的条件，或者撤销小图上更多位置，不能继续要求 (6)。
- 或者，固定同一 $H$ 和原表，令 $\Omega$ 为所有外图真解。对全体能共同供应某一互异根色安排的解对取最小分歧数 $m_*$，其存在性由[旧引理 1](LECC_ALL_ROOT_ASSIGNMENTS.md#inputs)给出。对达到该值且 $m_*>0$ 的输入，需要构造 $\alpha',\beta'\in\Omega$ 和同一组互异 $\lambda_i\in A_i$，满足
$$
|\{f:\alpha'(f)\ne\beta'(f)\}|<m_*,
\qquad
\forall i,\quad
\lambda_i\notin C_{q_i}(\alpha')\ \text{或}\ 
\lambda_i\notin C_{q_i}(\beta').
$$
不要求新解沿用旧分歧树，也不允许每个 $i$ 各取两份不同的解。第 2 节若只得到若干个不同 $\Omega_D$ 中各自的解，不能据此得到这对函数。

本稿的下降主要走第一种输出。没有证明 (7) 在极小坏例中不可能，也没有证明在 (7) 以外总有一次成功的转移。一般静态猜想及其 Lean 目标仍未闭合。仅用新编号继续分拆 (6) 的局部失败不能补足这个缺口。

<a id="validation"></a>
## 12　核验范围、文献和源码

**检索。** 2026-12-31 查了 arXiv [coloring](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20coloring%22&sortBy=submittedDate&sortOrder=descending&max_results=15) 与 [colouring](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20colouring%22&sortBy=submittedDate&sortOrder=descending&max_results=15)、Palomar [美式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20coloring)与[英式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20colouring)（修订 4680）、GitHub 仓库及相关源文件。补查 precolo(u)ring extension、vertex splitting、Kempe、Hall matching extension。组合检索中部分结果无关，未找到可核实的一般证明或直接解决第⑤步的定理，未作穷尽声明。

- [Galvin 定理](https://doi.org/10.1006/jctb.1995.1011)的[Lean 实现](https://github.com/jtraverso/galvin-dinitz/blob/main/GalvinMultigraph/Local/Main.lean)需要二部端点。已查[在线分离源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/main/OnlineListEdgeColouring/Main.lean)中 G8 的静态、在线结论，与[对应染色原文摘要](https://arxiv.org/abs/1705.04883)中的正则图下界。没有把这些不同问题的结论套到本稿。
- [平面图预染延拓](https://arxiv.org/abs/1709.04027)需要平面性和表长余量。[列表 Kempe 交换](https://arxiv.org/abs/2110.06191)有平面和度条件。[三连通度表预印本](https://arxiv.org/abs/2610.35701)要求表长至少为点度，线图一般不满足。[完全图族预印本](https://arxiv.org/abs/2608.22895)只主张特殊族。以上按作者摘要核对范围。另读[不同关联三列表](https://github.com/david44hello/paper_list_edge_colouring_local_restrictions)与[二部或单圈色支撑](https://github.com/david44hello/paper_list_edge_colouring_colour_supports)的作者说明，未独立验证其证明。
- [OMA 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean)所读版本有占位，[R3](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-list-edge-colouring-conjecture.R3.lean)依赖 H1、H2。外部项目本轮未重编。实际使用了 [Mathlib 的有限 Hall 定理源码](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/Combinatorics/Hall/Finite.lean)，本机版本 4.35.0，Mathlib 提交前缀 56a0058。

**本机形式化。** [Lean 源文件](LECC_ROOT_DESCENT.lean)用 Lean 4.35.0 和已编译的对应 Mathlib、警告视为错误进行检查。十三个列出的定理均通过，所打印的公理依赖仅为 propext、Classical.choice、Quot.sound。用匹配版本 Mathlib 可执行下方命令，路径按实际位置填写。

~~~text
lake env lean -DwarningAsError=true LECC_ROOT_DESCENT.lean
python -B LECC_ROOT_DESCENT_check.py
~~~

| Lean 名称 | 检查范围 |
|---|---|
| hitOnRight、forceProbe、freeOld、readProbe | 右端必占、新增边迫色、从同一份真解改一条实边并释放旧色 |
| outOfCore、twoPositions | 定理 3 中可以分别改色的位置不能占必占色，及至多一处例外时的矛盾 |
| decode、fillAll | 多组独立选色的安全性、远处新增边仅一个用公共额外色且用尽其余色 |
| protectBundle、shiftReadBack | (5) 的匹配预算到 Hall 读回，以及带无序端点的同时补边 |
| batchReadBack | (6) 的多组读回。输入给定新图解、表包含、邻接恢复和计数界，输出原图加全部被删臂的联合正常列表解 |
| singletonBarrier、incidentBarrier | 以单臂匹配否定 (6)，每张表至多缺一项且至少一张未缩时的 Hall 证明 |

新增的 Legal 用与[规格](GeneralListEdgeColoringSpec.lean)相同的无序端点和独立实边，直接把合表与正常性放在一起。没有形式化从一般反设取得极小图、所有小图的行与缺度核对、各应用的图构造及第 8 定理第 1 步。未证明 TargetWithWitness。[复算脚本](LECC_ROOT_DESCENT_check.py)只覆盖正文的两个实例。下附两个文件的完整内容，便于只传递一份 Markdown。


## 附录　LECC_ROOT_DESCENT.lean

~~~lean
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2

/-!
Local descent statements.  No assumed graph theorem.
A small-graph witness and its quantitative conditions are explicit inputs.
-/
namespace LECC.RootDescent
open Finset
open scoped Classical

variable {E V I C : Type}

def Touch (ends : E → Sym2 V) (v : V) (e : E) : Prop := v ∈ ends e

def Legal (ends : E → Sym2 V) (L : E → Finset C) (τ : E → C) : Prop :=
  (∀ e, τ e ∈ L e) ∧ ∀ (e f : E), e ≠ f →
    ∀ v, Touch ends v e → Touch ends v f → τ e ≠ τ f

def Free (ends : E → Sym2 V) (τ : E → C) (v : V) (x : C) : Prop :=
  ∀ e, Touch ends v e → τ e ≠ x

def Covers (ends : E → Sym2 V) (τ : E → C) (v : V) (P : Finset C) : Prop :=
  ∀ x ∈ P, ∃ e, Touch ends v e ∧ τ e = x

variable {ends : E → Sym2 V} {L : E → Finset C} {τ : E → C}
variable {u v w : V} {a x : C} {A B : Finset C}

theorem hitOnRight (ha : Free ends τ u a)
    (bad : ∀ b ∈ B, b ≠ a → ¬ (Free ends τ u a ∧ Free ends τ v b)) :
    Covers ends τ v (B.erase a) := by
  intro b hb
  obtain ⟨h1, h2⟩ := mem_erase.mp hb
  by_contra! absent
  exact bad b h2 h1 ⟨ha, absent⟩

theorem forceProbe (Q : Finset C) (z : C)
    (probe : z ∈ insert x Q)
    (freeV : Free ends τ v z) (freeW : Free ends τ w z)
    (blocked : ∀ c ∈ Q, ¬ (Free ends τ v c ∧ Free ends τ w c)) :
    Free ends τ v x ∧ Free ends τ w x := by
  rcases mem_insert.mp probe with e | h
  · subst z
    exact ⟨freeV, freeW⟩
  · exact False.elim (blocked _ h ⟨freeV, freeW⟩)

/-- Replace an old edge by a colour that the probe made simultaneously free.
    Its old colour is released in the SAME solution. -/
theorem freeOld (ok : Legal ends L τ) (ha : Free ends τ u a)
    (f : E) (hf : ends f = s(v,w)) (hu : ¬Touch ends u f)
    (hx : x ∈ L f) (hv : Free ends τ v x) (hw : Free ends τ w x) :
    ∃ σ, Legal ends L σ ∧ Free ends σ u a ∧ Free ends σ v (τ f) := by
  let σ := fun e => if e = f then x else τ e
  have safe : ∀ y, Touch ends y f → Free ends τ y x := by
    intro y hy
    change y ∈ ends f at hy
    rw [hf, Sym2.mem_iff] at hy
    rcases hy with rfl | rfl
    · exact hv
    · exact hw
  refine ⟨σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro e
    by_cases h : e = f
    · subst e; simpa [σ] using hx
    · simpa [σ, h] using ok.1 e
  · intro i j hij y hi hj
    by_cases h : i = f
    · subst i
      simpa [σ, Ne.symm hij] using (safe y hi j hj).symm
    by_cases g : j = f
    · subst j
      simpa [σ, h] using safe y hj i hi
    simpa [σ, h, g] using ok.2 i j hij y hi hj
  · intro e he
    have ne : e ≠ f := fun eq => hu (eq ▸ he)
    simpa [σ, ne] using ha e he
  · intro e he
    have hvf : Touch ends v f := by simp [Touch, hf]
    by_cases h : e = f
    · subst e
      simpa [σ] using (hv f hvf).symm
    simpa [σ, h] using ok.2 e f h v he hvf

/-- Once the opposite list is saturated, a parallel edge can be read back. -/
theorem readProbe (ok : Legal ends L τ) (ha : Free ends τ u a)
    (occupied : Covers ends τ v B) (onlyB : ∀ e, Touch ends v e → τ e ∈ B)
    (outside : a ∉ B) (f : E) (hf : ends f = s(v,w)) (hu : ¬ Touch ends u f)
    (hx : x ∈ L f) (z : C) (hz : z ∈ insert x B)
    (hv : Free ends τ v z) (hw : Free ends τ w z) :
    ∃ b ∈ B, b ≠ a ∧ ∃ σ, Legal ends L σ ∧ Free ends σ u a ∧ Free ends σ v b := by
  have mem : τ f ∈ B := onlyB f (by simp [Touch, hf])
  have fr := forceProbe B z hz hv hw (fun c hc hc' => by
    obtain ⟨e, he, eq⟩ := occupied c hc
    exact hc'.1 e he eq)
  refine ⟨τ f, mem, fun eq => outside (eq ▸ mem), ?_⟩
  exact freeOld ok ha f hf hu hx fr.1 fr.2

#print axioms hitOnRight
#print axioms forceProbe
#print axioms freeOld
#print axioms readProbe

end LECC.RootDescent

namespace LECC.RootDescent
open Finset
open scoped Classical

variable {E V C I J : Type}
variable {ends : E → Sym2 V} {L : E → Finset C} {τ : E → C}
variable {u v w : V} {a x : C} {P : Finset C}

/-- Every old colour of a replaceable parallel edge must fall outside P.
    The universal statement is applied to a newly constructed legal solution. -/
theorem outOfCore (ok : Legal ends L τ) (ha : Free ends τ u a)
    (must : ∀ σ, Legal ends L σ → Free ends σ u a → Covers ends σ v P)
    (f : E) (hf : ends f = s(v,w)) (hu : ¬Touch ends u f)
    (hx : x ∈ L f) (hv : Free ends τ v x) (hw : Free ends τ w x) :
    τ f ∉ P := by
  intro mem
  obtain ⟨σ, hs, hu', hf'⟩ := freeOld ok ha f hf hu hx hv hw
  obtain ⟨e, he, eq⟩ := must σ hs hu' _ mem
  exact hf' e he eq

/-- A set of colours listed on at least two parallel edges cannot be used
    by the extra probe if at most one old edge lies outside P. -/
theorem twoPositions (ok : Legal ends L τ) (ha : Free ends τ u a)
    (must : ∀ σ, Legal ends L σ → Free ends σ u a → Covers ends σ v P)
    (few : ∀ i j, Touch ends v i → Touch ends v j → τ i ∉ P → τ j ∉ P → i = j)
    (B : Finset C)
    (double : ∀ z ∈ B, z ∉ P →
      ∃ i j, i ≠ j ∧ ends i = s(v,w) ∧ ends j = s(v,w) ∧
        ¬ Touch ends u i ∧ ¬ Touch ends u j ∧ z ∈ L i ∧ z ∈ L j)
    (hz : x ∈ B) (hv : Free ends τ v x) (hw : Free ends τ w x) : False := by
  have hp : x ∉ P := by
    intro h
    obtain ⟨e, he, eq⟩ := must τ ok ha x h
    exact hv e he eq
  obtain ⟨i,j,ne,ei,ej,ui,uj,mi,mj⟩ := double x hz hp
  exact ne (few i j (by simp [Touch, ei]) (by simp [Touch, ej])
    (outOfCore ok ha must i ei ui mi hv hw)
    (outOfCore ok ha must j ej uj mj hv hw))

/-- A simultaneous decoding, from overlapping colour requests to a single
    legal solution. Sets D e name the colours one has to omit on that edge. -/
theorem decode (choices D : E → Finset C) (req : I → C) (q : I → V)
    (inside : ∀ e, choices e ⊆ L e)
    (separate : ∀ e f, e ≠ f → ∀ y, Touch ends y e → Touch ends y f →
      Disjoint (choices e) (choices f))
    (forbid : ∀ i e, Touch ends (q i) e → req i ∈ choices e → req i ∈ D e)
    (room : ∀ e, (D e).card < (choices e).card) :
    ∃ σ, Legal ends L σ ∧ ∀ i, Free ends σ (q i) (req i) := by
  have ex : ∀ e, ∃ z, z ∈ choices e ∧ z ∉ D e := by
    intro e
    by_contra! h
    have sub : choices e ⊆ D e := fun z hz => h z hz
    exact (Nat.not_le.mpr (room e)) (card_le_card sub)
  choose σ hσ using ex
  refine ⟨σ, ⟨fun e => inside e (hσ e).1, ?_⟩, ?_⟩
  · intro e f ef y ey fy eq
    exact disjoint_left.mp (separate e f ef y ey fy)
      (hσ e).1 (eq.symm ▸ (hσ f).1 : σ e ∈ choices f)
  · intro i e he eq
    have mem : req i ∈ choices e := eq ▸ (hσ e).1
    exact (hσ e).2 (eq.symm ▸ forbid i e he mem)

/-- The spare colour is used exactly once and the other probes use up
    the entire complement of the old colours inside K. -/
theorem fillAll (old : Finset C) (probes : Finset J) (K : Finset C) (x : C)
    (h : old ⊆ K) (hx : x ∉ K) (z : J → C)
    (range : ∀ j ∈ probes, z j ∈ insert x K)
    (distinct : Set.InjOn z probes) (fresh : ∀ j ∈ probes, z j ∉ old)
    (total : old.card + probes.card = K.card + 1) :
    (∃! j, j ∈ probes ∧ z j = x) ∧
    ∀ b ∈ K, b ∉ old → ∃ j ∈ probes, z j = b ∧ z j ≠ x := by
  have sep : Disjoint old (probes.image z) := by
    rw [disjoint_left]
    intro b hb hb'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb'
    exact fresh j hj hb
  have all : old ∪ probes.image z = insert x K := by
    apply eq_of_subset_of_card_le
    · intro b hb
      rcases mem_union.mp hb with ho|hp
      · exact mem_insert_of_mem (h ho)
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      exact range j hj
    · rw [card_union_of_disjoint sep, card_image_of_injOn distinct,
        card_insert_of_notMem hx, total]
  have hit : ∀ b ∈ insert x K, b ∉ old → ∃ j ∈ probes, z j = b := by
    intro b hb hn
    rw [← all, mem_union] at hb
    exact mem_image.mp (hb.resolve_left hn)
  constructor
  · obtain ⟨j,hj,hz⟩ := hit x (mem_insert_self _ _) (fun g => hx (h g))
    refine ⟨j, ⟨hj,hz⟩, ?_⟩
    intro i hi
    exact distinct hi.1 hj (hi.2.trans hz.symm)
  · intro b hb hn
    obtain ⟨j,hj,hz⟩ := hit b (mem_insert_of_mem hb) hn
    exact ⟨j,hj,hz,fun he => hx ((hz.symm.trans he) ▸ hb)⟩

#print axioms outOfCore
#print axioms twoPositions
#print axioms decode
#print axioms fillAll
end LECC.RootDescent

namespace LECC.RootDescent
open Finset
open scoped Classical

variable {E V C I : Type} [Finite I]

/-- No matching from a subset of the colour union to distinct surviving
    positions consumes too many colours. This has no particular solution
    or prescribed ordinary colouring among its parameters. -/
def Budget (A : I → Finset C) (B : E → Finset C) (T : Finset E) : Prop :=
  ∀ S : Finset I, ∀ U : Finset C, U ⊆ S.biUnion A →
    (∃ f : (↑U : Set C) → E, Function.Injective f ∧
      ∀ z, f z ∈ T ∧ z.val ∈ B (f z)) →
    S.card + U.card ≤ (S.biUnion A).card

theorem protectBundle {A : I → Finset C} {B : E → Finset C} {T : Finset E}
    (lim : Budget A B T) (τ : E → C) (ok : ∀ e, τ e ∈ B e) :
    ∃ r : I → C, Function.Injective r ∧
      ∀ i, r i ∈ A i ∧ ∀ e ∈ T, τ e ≠ r i := by
  let used := T.image τ
  let R := fun i => A i \ used
  have hall : ∀ S : Finset I, S.card ≤ (S.biUnion R).card := by
    intro S
    let U := S.biUnion A ∩ used
    have choices : ∀ z : (↑U : Set C), ∃ e, e ∈ T ∧ τ e = z.val := by
      intro z
      exact mem_image.mp (mem_inter.mp z.prop).2
    choose f hf using choices
    have mono : Function.Injective f := by
      intro b c he
      apply Subtype.ext
      exact (hf b).2.symm.trans ((congrArg τ he).trans (hf c).2)
    have h := lim S U inter_subset_left
      ⟨f, mono, fun z => ⟨(hf z).1, (hf z).2 ▸ ok (f z)⟩⟩
    have eq : S.biUnion R = S.biUnion A \ used := by
      ext z
      simp [R, mem_biUnion]
      constructor
      · rintro ⟨a,ha,hz,hn⟩
        exact ⟨⟨a,ha,hz⟩,hn⟩
      · rintro ⟨⟨a,ha,hz⟩,hn⟩
        exact ⟨a,ha,hz,hn⟩
    rw [eq]
    exact Nat.le_of_add_le_add_right
      (h.trans_eq (card_sdiff_add_card_inter (S.biUnion A) used).symm)
  obtain ⟨r,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp hall
  refine ⟨r, inj, fun i => ⟨(mem_sdiff.mp (mem i)).1, ?_⟩⟩
  intro e he eq
  exact (mem_sdiff.mp (mem i)).2 (mem_image.mpr ⟨e,he,eq⟩)

/-- Reinsert ALL removed arms at once, after separating a portion of an
    incident star. Only new adjacencies lost in the smaller instance
    need the disjointness certificate. -/
theorem shiftReadBack (old new : E → Sym2 V) (L B : E → Finset C)
    (p u : V) (A : I → Finset C) (T : Finset E)
    (atEnd : ∀ e, Touch old p e ∨ Touch old u e → e ∈ T)
    (sub : ∀ e, B e ⊆ L e)
    (restore : ∀ e f, e ≠ f → ∀ y, Touch old y e → Touch old y f →
      (∃ z, Touch new z e ∧ Touch new z f) ∨ Disjoint (B e) (B f))
    (lim : Budget A B T) (small : ∃ τ, Legal new B τ) :
    ∃ σ, Legal (Sum.elim old (fun _ : I => s(p,u))) (Sum.elim L A) σ := by
  obtain ⟨τ, ht⟩ := small
  obtain ⟨r, inj, hr⟩ := protectBundle lim τ ht.1
  have pin : ∀ (e : E) (i : I) y, Touch old y e → y ∈ s(p,u) → τ e ≠ r i := by
    intro e i y hy hp
    apply (hr i).2 e
    apply atEnd
    rw [Sym2.mem_iff] at hp
    rcases hp with rfl | rfl
    · exact Or.inl hy
    · exact Or.inr hy
  refine ⟨Sum.elim τ r, ⟨?_, ?_⟩⟩
  · rintro (e|i)
    · exact sub e (ht.1 e)
    · exact (hr i).1
  · rintro (e|i) (f|j) h y he hf
    · have ne : e ≠ f := fun eq => h (congrArg Sum.inl eq)
      rcases restore e f ne y he hf with ⟨z,hz,hy⟩ | disj
      · exact ht.2 e f ne z hz hy
      · change τ e ≠ τ f
        intro eq
        exact disjoint_left.mp disj (ht.1 e) (eq.symm ▸ ht.1 f : τ e ∈ B f)
    · exact pin e j y he hf
    · exact (pin f i y hf he).symm
    · exact fun eq => h (congrArg Sum.inr (inj eq))

#print axioms protectBundle
#print axioms shiftReadBack
end LECC.RootDescent

namespace LECC.RootDescent
open Finset
open scoped Classical

variable {E V C I : Type} [Finite I]

/-- For any set S of removed arms and any set U of colours, cover each
    required occurrence of those colours by vertex-disjoint positions of
    that colour.  Positions cannot do double duty across different colours. -/
def CanBlock (old : E → Sym2 V) (B : E → Finset C) (A : I → Finset C)
    (p : V) (q : I → V) (S : Finset I) (U : Finset C) : Prop :=
  ∃ M : C → E → Prop,
    (∀ c e, M c e → c ∈ B e) ∧
    (∀ c b e, M c e → M b e → c = b) ∧
    (∀ c e f, M c e → M c f → ∀ y, Touch old y e → Touch old y f → e = f) ∧
    ∀ i ∈ S, ∀ c ∈ U, c ∈ A i →
      ∃ e, M c e ∧ (Touch old p e ∨ Touch old (q i) e)

def JointBudget (old : E → Sym2 V) (B : E → Finset C) (A : I → Finset C)
    (p : V) (q : I → V) : Prop :=
  ∀ (S : Finset I) (U : Finset C), U ⊆ S.biUnion A →
    CanBlock old B A p q S U → S.card + U.card ≤ (S.biUnion A).card

theorem batchReadBack (old new : E → Sym2 V) (L B : E → Finset C)
    (p : V) (q : I → V) (A : I → Finset C)
    (sub : ∀ e, B e ⊆ L e)
    (restore : ∀ e f, e ≠ f → ∀ y, Touch old y e → Touch old y f →
      (∃ z, Touch new z e ∧ Touch new z f) ∨ Disjoint (B e) (B f))
    (lim : JointBudget old B A p q) (small : ∃ τ, Legal new B τ) :
    ∃ σ, Legal (Sum.elim old (fun i => s(p,q i))) (Sum.elim L A) σ := by
  obtain ⟨τ, ht⟩ := small
  have prev : Legal old B τ := by
    refine ⟨ht.1, ?_⟩
    intro e f ef y ey fy
    rcases restore e f ef y ey fy with ⟨z, ez, fz⟩ | sep
    · exact ht.2 e f ef z ez fz
    · intro eq
      exact disjoint_left.mp sep (ht.1 e) (eq.symm ▸ ht.1 f : τ e ∈ B f)
  let sees (i : I) (e : E) := Touch old p e ∨ Touch old (q i) e
  let R := fun i => (A i).filter fun c => ∀ e, sees i e → τ e ≠ c
  have hall : ∀ S : Finset I, S.card ≤ (S.biUnion R).card := by
    intro S
    let U := S.biUnion A \ S.biUnion R
    have blocked : CanBlock old B A p q S U := by
      refine ⟨fun c e => τ e = c, ?_, ?_, ?_, ?_⟩
      · intro c e he
        exact he ▸ ht.1 e
      · intro c b e h g
        exact h.symm.trans g
      · intro c e f he hf y ey fy
        by_contra ne
        exact prev.2 e f ne y ey fy (he.trans hf.symm)
      · intro i hi c hc hca
        by_contra! hn
        apply (mem_sdiff.mp hc).2
        refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hca,?_⟩⟩
        intro e hseen eq
        exact hseen.elim (hn e eq).1 (hn e eq).2
    have h := lim S U sdiff_subset blocked
    have su : S.biUnion R ⊆ S.biUnion A := by
      intro c hc
      obtain ⟨i,hi,hc⟩ := mem_biUnion.mp hc
      exact mem_biUnion.mpr ⟨i,hi,(mem_filter.mp hc).1⟩
    have eq : U.card + (S.biUnion R).card = (S.biUnion A).card :=
      card_sdiff_add_card_eq_card su
    omega
  obtain ⟨r,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp hall
  have pin : ∀ e i y, Touch old y e → y ∈ s(p,q i) → τ e ≠ r i := by
    intro e i y he hy
    apply (mem_filter.mp (mem i)).2 e
    rw [Sym2.mem_iff] at hy
    rcases hy with eq|eq
    · exact Or.inl (eq ▸ he)
    · exact Or.inr (eq ▸ he)
  refine ⟨Sum.elim τ r, ⟨?_,?_⟩⟩
  · rintro (e|i)
    · exact sub e (ht.1 e)
    · exact (mem_filter.mp (mem i)).1
  · rintro (e|i) (f|j) h y he hf
    · exact prev.2 e f (fun eq => h (congrArg Sum.inl eq)) y he hf
    · exact pin e j y he hf
    · exact (pin f i y hf he).symm
    · exact fun eq => h (congrArg Sum.inr (inj eq))

#print axioms batchReadBack
end LECC.RootDescent

namespace LECC.RootDescent
open Finset
open scoped Classical

variable {E V C I : Type}

/-- A local matching saturating a single removed arm refutes JointBudget.
    It is not asserted to extend to a legal colouring. -/
theorem singletonBarrier (old : E → Sym2 V) (B : E → Finset C) (A : I → Finset C)
    (p : V) (q : I → V) (i : I)
    (pick : (↑(A i) : Set C) → E) (inj : Function.Injective pick)
    (listed : ∀ z, z.val ∈ B (pick z)) (sees : ∀ z, Touch old (q i) (pick z)) :
    ¬ JointBudget old B A p q := by
  intro lim
  have b : CanBlock old B A p q {i} (A i) := by
    let M (c : C) (e : E) := ∃ z, z.val = c ∧ pick z = e
    refine ⟨M,?_,?_,?_,?_⟩
    · rintro c e ⟨z,rfl,rfl⟩
      exact listed z
    · rintro c d e ⟨z,rfl,rfl⟩ ⟨t,rfl,h⟩
      exact congrArg Subtype.val (inj h.symm)
    · rintro c e f ⟨z,rfl,rfl⟩ ⟨t,eq,rfl⟩ y _ _
      exact congrArg pick (Subtype.ext eq.symm)
    · intro j hj c hc _
      have h : j = i := mem_singleton.mp hj
      subst j
      exact ⟨pick ⟨c,hc⟩, ⟨⟨c,hc⟩,rfl,rfl⟩, Or.inr (sees _)⟩
  have h := lim {i} (A i) (by simp) b
  simp at h
  omega

/-- Every position loses at most one entry and one position is untouched.
    Then the entire set of requested colours admits an injection to positions. -/
theorem incidentBarrier (old : E → Sym2 V) (B : E → Finset C) (A : I → Finset C)
    (p : V) (q : I → V) (i : I) (F : Finset E)
    (cnt : (A i).card ≤ F.card) (atQ : ∀ e ∈ F, Touch old (q i) e)
    (wide : ∀ e ∈ F, ∀ c ∈ A i, ∀ d ∈ A i, c ≠ d → c ∈ B e ∨ d ∈ B e)
    (full : ∃ e ∈ F, A i ⊆ B e) :
    ¬ JointBudget old B A p q := by
  let N : (↑(A i) : Set C) → Finset E := fun z => F.filter fun e => z.val ∈ B e
  have hall : ∀ S : Finset (↑(A i) : Set C), S.card ≤ (S.biUnion N).card := by
    intro S
    by_cases many : 1 < S.card
    · obtain ⟨c,hc,d,hd,ne⟩ := one_lt_card.mp many
      have h : F ⊆ S.biUnion N := by
        intro e he
        rcases wide e he c.val c.prop d.val d.prop (fun eq => ne (Subtype.ext eq))
          with h1|h2
        · exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨he,h1⟩⟩
        · exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨he,h2⟩⟩
      have size : S.card ≤ (A i).card := by
        rw [← card_image_of_injective S Subtype.val_injective]
        apply card_le_card
        intro x hx
        obtain ⟨y,_,rfl⟩ := mem_image.mp hx
        exact y.prop
      exact size.trans (cnt.trans (card_le_card h))
    · by_cases empty : S = ∅
      · simp [empty]
      obtain ⟨c,hc⟩ := nonempty_iff_ne_empty.mpr empty
      obtain ⟨e,he,sub⟩ := full
      have h : e ∈ S.biUnion N := mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨he,sub c.prop⟩⟩
      have pos := card_pos.mpr (show (S.biUnion N).Nonempty from ⟨e,h⟩)
      omega
  obtain ⟨pick,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact singletonBarrier old B A p q i pick inj (fun z => (mem_filter.mp (mem z)).2)
    (fun z => atQ _ (mem_filter.mp (mem z)).1)

#print axioms singletonBarrier
#print axioms incidentBarrier
end LECC.RootDescent
~~~

## 附录　LECC_ROOT_DESCENT_check.py

~~~python
"""Two small examples from sections 7 and 9. Pure Python, no file output."""
from itertools import combinations, product


def proper(assn):
    return all(not (set(e) & set(f)) or assn[e] != assn[f]
               for e, f in combinations(assn, 2))


def check_split():
    A = {1, 2, 3, 4}
    P, Q, R = A | {5}, {2, 3, 4, 5, 10}, {1, 6, 7, 8, 9}
    rows = (("q0", "14", "23"), ("q1", "02", "34"), ("q2", "13", "04"),
            ("01", "24"), ("03", "12"))
    order = "q0 q1 q2 01 02 03 04 12 13 14 23 24 34".split()
    assert set(order) == set(sum(rows, ()))
    L = {e: R if "3" in e else Q if e in {"01", "02", "04"} else P for e in order}
    assert proper({e: i for i, row in enumerate(rows) for e in row}
                  | {"pq": 3, "qp": 4})
    tau = dict(zip(order, (1, 2, 3, 3, 4, 8, 5, 5, 7, 1, 1, 2, 6), strict=True))
    assert proper(tau) and all(tau[e] in L[e] for e in L)
    assert len(A - {tau[e] for e in order if "q" in e}) < 2
    for v in "012":
        neighbors = [e for e in order if v in e and "q" not in e]
        assert len(neighbors) == 4
        for n in range(5):
            for ys in combinations(A, n):
                D = [e for e in neighbors if L[e].intersection(ys) and
                     (5 in L[e] or len(L[e].intersection(ys)) >= 2)]
                assert 1 + n <= len(D) + 2
    moved = {"s3" if e == "03" else e: L[e] - {1} if "q" in e else L[e] for e in L}
    moved["0q"] = P - {1}
    assert all(moved["s3"].isdisjoint(moved[e]) for e in moved if "0" in e)
    assert proper({e: i for i, row in enumerate(rows[:4] + (("s3", "12", "0q"),))
                   for e in row})
    sigma = dict(zip(order, (2, 3, 4, 10, 3, 8, 4, 5, 7, 1, 1, 2, 6), strict=True))
    sigma["s3"] = sigma.pop("03")
    sigma["0q"] = 5
    assert proper(sigma) and all(sigma[e] in moved[e] for e in moved)
    sigma["q0"] = sigma.pop("0q")
    sigma["03"] = sigma.pop("s3")
    assert proper(sigma | {"pq": 1, "qp": 2}) and all(sigma[e] in L[e] for e in L)
    print("split: (2a), ordinary rows, blocked and repaired assignments passed")


def reps(lists):
    return [t for t in product(*lists) if len(set(t)) == len(t)]


def check_joint():
    A = [{1, 2, 3}, {2, 3, 4}, {3, 4, 5}]
    L = [[{1, 6, 7, 8}, {2, 3, 9, 10}, {1, 6, 7, 8}],
         [{3, 4, 6, 7}] * 3, [{3, 4, 5, 6}] * 3]
    rows = {"p" + i: j for j, i in enumerate("uvw", 1)}
    rows.update({i + j: r for i, nums in zip("uvw", ((4, 3, 2), (3, 1, 4), (2, 4, 1)))
                 for j, r in zip("xyz", nums)})
    rows.update({"xX": 1, "yY": 2, "zZ": 3, "XY": 3, "YZ": 1, "XZ": 2})
    assert proper(rows)
    del rows["pu"], rows["pv"]
    rows["px"] = rows.pop("ux")
    rows["pz"] = rows.pop("uz")
    assert proper(rows)
    assert all((L[0][j] - {1}).isdisjoint(L[0][1]) for j in (0, 2))
    assert {1, 2}.isdisjoint(A[2]) and 1 not in L[0][1] and all(2 not in t for t in L[1])
    bad = [grid for grid in product(*map(reps, L))
           if all(len(set(column)) == 3 for column in zip(*grid))
           and not reps([a - set(row) for a, row in zip(A, grid)])]
    minima = []
    for i in range(3):
        counts = [sum(all(banned != got for banned, got in zip(t, g[i])) for g in bad)
                  for t in product(*L[i])]
        assert len(counts) == 64
        minima.append(min(counts))
    assert (len(bad), minima) == (3874, [844, 794, 52])
    print("joint: local bad records", len(bad), "minimum survivors", minima)


if __name__ == "__main__":
    check_split()
    check_joint()
~~~
