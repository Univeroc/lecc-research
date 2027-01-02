# 连通九圈的递降　跨区边一起接回

2026-12-27 · 无穷递降组原任务 · 接续[度二中心与九圈 §§4–5](LECC_INTERFACE_CENTRES.md) · 本文单文件含证明、实例和复算源代码

## 先说清这一步

原来的办法把九圈缩成三条直边，左右两块完全断开时，可以复制较小的一块。现在三条直边在同一个连通分量。换了一块的颜色，切口处的几条边可能互相打架。这里给出两种不用复制的替换。

- **跨区边的条数可以任意多。** 只把一条直边所在的一侧拿掉，给跨区边安排能够实际染色的接法。原侧每个点准备至多两种局部填法，允许留一组匹配边最后选色。两种填法不必独立。用一个 2-SAT 公式把它们接起来。若只求左臂能打开九圈，任何失败都由至多两个外部观测造成。若允许两臂一起重选，至多四个观测就能指出失败。这样能在取缩图解之前，检查一张小图的每份解是否都能接回。§5 给出跨区边数和被换掉的路径长度都无界的连通例族。
- **两条或三条跨区边时有另一种保证。** 若所取一侧在切开后可把普通行一致地译成真色，四个或五个端口就能用更小的部件替换。五口时替换必须保住原普通见证在外面的那一组行。§6 证明怎样选含有这组行的部件，最多五个新点。此法把九圈本身留在小图里，三条直边可以全部不再要求两臂同色。

**还差什么。** 没有证明每个连通九圈必有一种通过检查的接法。固定的缩图解可以真的无法还原，§7 的例子甚至把每个失败输入的任意三个可变位置固定，仍有好坏两种补全。这个障碍仅限指定的保色协议。也未证明任意极小坏图都有度二中心。

陈冯鹏宇提出研究强 BSD 的比较思路。这里沿用其后形成的原任务，具体组合推导和代码由 AI 完成。§§2–6 条件结论候选 B / V1，§7 指定保色限制候选 C / V1，程序为作者自查。未独立复核或形式化，不使用数论结果。一般静态 LECC 未解。

## 1　对象与检查

固定全体有限无自环多重图，每边一张三元真色表 $L(e)$，给定一份普通正常三边染色 $\rho$，行号为 $1,2,3$。若有列表不可染者，取以下字典序极小的 $G$。

$$
 (J_*,|E|,D),\qquad
 J_*=\sum_v\max(0,|\{L(e):e\ni v\}|-1),\qquad
 D=\sum_v\sum_{\{e,f\}\subseteq\delta(v)}(3-|L(e)\cap L(f)|).
$$

平行边按身份分开。普通行和真色相互独立。只用这一个极小性。新图可以不连通。所有严格比较在前两项就结束，未使用放大图的极小性。

**在线检查**　先读取完整静态列表和缩图定色，再联合选模板和回填，不能作在线承诺。

**核定向检查**　有向边只用于布尔蕴含，不要求原线图存在核完美定向。

**DP 检查**　直边的颜色须原样复制到两个位置，余表和异色冲突也用真名比较，任意扭转对应不具备这些性质。

### 九圈和两张图

指标按 $0,1,2$ 循环。九圈由三段 $z_i a_i b_i z_{i+1}$ 组成，段内三边为 $f_i,m_i,g_i$。中心 $z_i$ 度二，内点各有一条外臂 $u_i a_i,b_i v_i$。九点互异，外端均在九点之外，$u_i\ne v_i$。每段五边同表 $T_i$，不同段表可不同。同段两外臂的普通行相同。删去九点和十五条边，放回三条各自同表同行的直边 $e_i=u_iv_i$，得 $H$。

保留点的列表与行逐项不变，故 $J_*(H)\le J_*(G)$，边数少十二。本文处理三直边同分量的情形，允许每份普通见证的有关双色路都在三中心内配对。以下主降步使用另一张图 $K$，不需要先取得 $H$ 的真色解。

## 2　两条直边不拆时，精确的失败条件

在 $H$ 中把 $e_1$ 拆成左、右两条悬边，仍在 $u_1,v_1$ 处，真色为 $x,y\in T_1$。$e_0,e_2$ 保留完整，取色 $a,d$，复制到各自的两臂。所有外端先合法。写

$$
 T=T_1,\qquad U=T_0\setminus\{a\},\qquad V=T_2\setminus\{d\}.
$$

**引理。** 给定 $a,d$，至多有一个有序对 $(x,y)$ 不能回填。失败的完整条件为下表。

| 两臂 | 恰好何时失败 |
|---|---|
| $x=y$ | $U=V=T\setminus\{x\}$ |
| $x\ne y$ | 存在 $c$ 使 $U=\{y,c\},\ V=\{x,c\}$ |

**证明。** 第 0、2 段的圈边必分别为 $(h,h',h)$、$(k,k',k)$，其中 $\{h,h'\}=U,\{k,k'\}=V$。令 $f=f_1,g=g_1$。只须在 $U\setminus\{f\}$ 和 $V\setminus\{g\}$ 中选不同代表。唯一障碍是两集均为相同单点。

若 $x=y$，则 $f=g$，可取 $T\setminus\{x\}$ 中任一项。两项都失败恰要求 $U,V$ 同时包含这两项且相等。若 $x\ne y$，则中边取第三色且 $f=y,g=x$，由单点条件得到表中第二行。第二行要求 $U,V$ 不同且有唯一公共色，故 $y$ 和 $x$ 分别由两侧差集唯一决定。证毕。

特别地，$x\in U$ 一定成功。三张表相同时唯一坏对是 $(a,d)$，包括 $a=d$。这些结论都允许两个外端的颜色不同。没有声称某个端色可以在原图中单独指定。

## 3　切一侧，先把跨区边接到同一张小图上

在 $H$ 中取顶点集 $S$，包含 $e_1$ 的两端，不含 $e_0,e_2$ 的端点。若直边相交，须另选符合该要求的编号。记 $B=V(H)\setminus S$，$F=\delta_H(S)$。本节允许任意非空 $F$，也允许跨边在任一侧共点。每条跨边按身份各记一处观测。

删去 $S$ 及内部边。$B$ 内边原样保留，跨边可用以下接法分组处理，得 $K$。

1. 单条跨边在删侧加新叶子，保留原表原行。
2. 普通行两两不同的两条或三条跨边可共用一个新端点，保留各自表和行。小图解中它们真色互异。
3. 普通行相同且同表的两条跨边可用一条同表同行的边代替，直接连接它们在 $B$ 的端点。端点必不同，否则原见证已经冲突。读回时复制该边颜色，两处观测必相等。

若几条跨边在 $S$ 内同点，须保证读回真色互异。可通过第 2 种接法或它们在 $B$ 的关联保证，也可在 §4 的检查中明确排除同点同色的二元输入。

**严格性。** 记 $j_S$ 为 $H$ 中 $S$ 各点的 $J_*$ 贡献之和，$j_+$ 为新增点的贡献之和，$m$ 为第 3 种接法的对数。逐点保留 $B$ 端的表与普通行，新增处均正常。平行边可保留。准确计数为

$$
 J_*(K)=J_*(H)-j_S+j_+,\qquad
 |E(K)|=|E(H)|-|E(H[S])|-m.
$$

只接受 $J_*(K)\le J_*(G)$ 的接法，这一项直接由输入算出。全部用单条或第 3 种时自动通过。仅按原删侧端点将其所有跨边合在一起也不会增加 $J_*$。由边数严格减少，极小性保证 $K$ 有解。没有用 $2|E(S)|$ 或 $2J_*(S)$ 的估计。

从**同一份** $K$ 解读取 $a,d$ 与全部跨边真色 $w=(w_e:e\in F)$。$B$ 内所有边不再改色，$e_0,e_2$ 原样复制。$S$ 内边全部可以重选，$e_1$ 改为两条可异色的外臂。余下任务是让 $S$ 同时接受这个 $w$，并避开 §2 的坏对。

**不限制内部算法时，差的究竟是什么。** 记 $R_S(w)$ 为遵守整组跨边色 $w$ 的所有内部染法实际给出的有序臂色对。包含跨边同点冲突时令此集为空。记 §2 的空集或单个坏对组成的集合为 $F_{a,d}$。这份外色可还原的充要条件是

$$
 R_S(w)\setminus F_{a,d}\ne\varnothing.
$$

因此同一个 $w$ 下只要有两个不同的有序对就足够。只有一个也可能成功，须检查它的具体取值。两个不同 $w$ 下各有一种填法不具备这个保证。下节给出不必先求整个 $R_S(w)$ 的充分检验。

## 4　从局部两选得到全体联合约束

### 4.1　建立基础公式

在 $H[S]-e_1$ 上另放两条表示左右臂的悬边。可留出一组匹配边 $M$ 最后上色，它们不包括两臂，且任何端点都不接跨边。允许 $M$ 为空。

每个 $v\in S$ 给出一至两张局部填法。在每张中，为 $v$ 处所有内部非匹配边及可能的悬边指定在表且两两不同的真色，不指定跨边和 $M$ 的颜色。一张时复制成两张。用一个布尔变量表示选择。两端各提一种颜色不等于边已经染好。以下规则把它们联成一个 2-CNF 公式 $\Phi$。

- 对 $H[S]-e_1$ 中不属于 $M$ 的每条边，两端所提颜色不一致的每一对选择都禁止。
- 对 $uv\in M$，若该对选择下两端已用色的并集覆盖 $L(uv)$，禁止这对选择。
- 禁止 $s_u=i,s_v=j$ 写为 $(s_u\ne i)\lor(s_v\ne j)$。单点禁用写成单位子句。

匹配边互不接触，且两端没有未定跨边。选好模板后，它们可独立取尚空的任一表色。故基础公式准确刻画这些模板能否同时完成内部染色。它未枚举模板之外的真色解。

每个跨边观测 $w_e=c$ 只追加一批单位子句，排除删侧端点上已有颜色 $c$ 的所有选择。跨边之间的直接冲突按 §3 处理。只要满足这些条件，接回全部跨边时，$B$ 端因来自同一份小图解而正常，$S$ 端也同时正常。

### 4.2　为什么查两个观测就够

**布尔引理。** 给定可满足的 2-CNF 基础公式，再按观测追加若干组单位子句。若全部追加后不可满足，至多两组已足以导致不可满足。

取按包含极小的失败组族。若有三组或更多，选三组，分别只删其中一组求得三份布尔解。逐变量取多数。任何原二元子句若被多数违反，每个文字至少在两份解中为假，必有同一份解把二者都判假，矛盾。每条追加的单位子句至少在两份解中成立，也被多数满足，矛盾。若基础公式本来不可满足，空组已失败。

这里取多数的是布尔选择。最后才给匹配边挑色，没有对三份真色染法逐边投票。

**充分判据。** 在跨边之外，把前段 $e_0$ 的读数 $a$ 也计作一个观测。它追加单位子句，禁掉所有使左臂 $x\notin T_0\setminus\{a\}$ 的选择。对每个可能同时出现的至多两个观测值，检验 $\Phi$ 加对应单位子句是否可满足，含空组。另检查跨边之间无直接冲突。全过则每一份 $K$ 解都可还原。因为读出的全体观测若失败，布尔引理就给出已经检查过的失败小组。由 §2，后一条直边 $e_2$ 的任何合法颜色都能接回。

“可能同时出现”可以取上界。给 $K$ 的相关边从表中取值，同一条边必须相等，相邻不同边必须不同。仅做这两项过滤就足够安全。未参与测试的边不用先染。也可加入任何已经证明的必要条件，或使用精确投影。局部通过的观测组未必来自某份小图解，所以上界检查拒绝不能推出原题失败。

### 4.3　保留两臂自由，最多四项

按 $e_0,e_2$ 的表枚举至多九种 $(a,d)$。对每一种，若 §2 存在坏对 $(x_*,y_*)$，就在基础公式中禁止所有同时给出这两个颜色的端点选择，即加至多四条二元子句。记得到的公式为 $\Phi_{a,d}$。没有坏对时沿用 $\Phi$。这次不要求左臂单独成功。

对固定 $(a,d)$，只需再查至多两个跨边观测。加上两条直边，合计至多四项。由布尔引理和 §2，这对**给定模板及给定接法**有精确含义。

- 若使用 $K$ 全部真实解的至多四项投影，全部通过当且仅当每份 $K$ 解都能按该协议还原。一份真实投影失败，包含它的每份完整解都会失败。反向由布尔引理。
- 若只用前述局部上界，全部通过是充分条件。取到一份具体 $K$ 解后也可只检验它的全部观测，合并成一个公式。通过就得到这份解的实际回填，未通过不能排除重选 $K$ 解。

设 $b=|F|$。给定接法与模板，采用局部上界时至多做 $O((b+1)^2)$ 次 2-SAT 检查，每次公式大小 $O(|V(H)|+|E(H)|)$。用蕴含图的强连通分量求解即可。此复杂度不包括寻找接法、寻找模板、计算精确投影或取得 $K$ 的解。

**实际读回次序。** 固定一份真实的 $K$ 解，解一次带全部观测的布尔公式。按选择落下内部颜色，填完 $M$，保留跨边读数和 $B$ 的全部颜色。按 §2 选择中段及另外两段的交替色。此构造从未把不同外部解的颜色拼在一起。

## 5　跨区边数和路径长度同时无界的连通族

任取 $n\ge3,\ell\ge1$，记 $N=2n\ell$。三行记为 $p,q,r$。三元表用数字串简写。**外部区的其他内边可用任意三列表**，下述接法对所有这些输入都有效。先给完全具体的骨架，便于检查普通见证和内部配对。

1. $B$ 为 $2n$ 圈 $b_0,\ldots,b_{2n-1}$，从 $b_0b_1$ 起交替取 $q,r$。把 $b_0b_1,b_2b_3$ 标作 $e_0,e_2$，表均为 $123$。
2. $S$ 含一个 $N$ 圈 $C$，从第零条边起交替取 $p,q$。第零条是 $e_1$，表 $123$。其他 $p$ 边表 $126$，$q$ 边表 $245$。
3. $S$ 另有 $n$ 条各含 $2\ell$ 个点的路，内边交替取 $q,p$，首末均为 $q$，表全为 $125$。第 $i$ 条路的两个端点各以一条 $p$ 行跨边连到 $b_{2i},b_{2i+1}$，表均为 $124$。路上所有 $N$ 个点同 $C$ 的 $N$ 个点任意一一配对，添 $r$ 行匹配边，表 $345$。
4. $H$ 连通三正则。三直边行依次是 $(q,p,q)$。把三段的接线 $f_i,g_i$ 依次取同行 $(p,q,r)$，中边补第三行，展开成 $G$。各段五边表均为 $123$。普通见证合法，$G$ 仅三个中心度二，其他点全度三。

$G$ 阶数为奇数，任一普通行覆盖偶数个点，故每行的缺位数是奇数。总缺位只有三个，每行必恰缺一次。每一对行的双色路只有两个端点，必在三个中心内部配对。这一性质对**所有**普通见证成立。

**小图。** 每条路的两条跨边按 §3 第 3 种接法合为一条 $p$ 行、表 $124$ 的边。$K$ 在 $B$ 上可能有平行边，仍有普通见证。没有新增点，$J_*$ 不增。计数如下。

| 图 | 点数 | 边数 |
|---|---|---|
| $G$ | $2N+2n+9$ | $3N+3n+12$ |
| $H$ | $2N+2n$ | $3N+3n$ |
| $K$ | $2n$ | $3n$ |

**怎样取得模板。** 下列规则逐点限制为两种选择。每条 $r$ 行匹配边都预填 3。路径顶点在两种交替方案中二选一，第一种首边取 1，第二种首边取 2。$C$ 拆开 $e_1$ 后，左右两臂分别代替它的两端。两种方案按 $(p,q)$ 行分别给色 $(1,2)$ 或 $(2,4)$，臂按 $p$ 行取色。全部在表且顶点处正常。相邻选择必须给公共边相同的颜色，所以各路内部选择一致，$C-e_1$ 上也一致。它们分别可选，所有跨块匹配边在两端均为 3。

同一路两端跨边由 $K$ 的同一条边给色，读数 $c_i\in\{1,2,4\}$。路有奇数条边，首末色相等。若 $c_i=1$，两端都选首色 2。若 $c_i=2$，两端都选首色 1。若 $c_i=4$，任选一种。没有从外部指定 $c_i$。第 0 段真色 $a$ 决定 $C$ 的选择，取 $\{1,2\}$ 中异于 $a$ 的一个作为两臂色即可。于是 $x\in U$。这些选择同时有效，正好通过 §4.2 的两项检查。这里给出了任意参数的直接构造，不靠逐个图求解。

**为何要一起接。** 若让同一路的两条跨边各自悬空，分别读到 1、2 时，两个单位条件会沿整条路传播并冲突。这个输入真能出现。取外圈表全 $123$，各 $q$ 边取 3，$r$ 边分别在 $b_0,b_1$ 处取 2、1，其他 $r$ 边取 1，其他跨边取 4。首对跨边可分别取 1、2。固定所述匹配边颜色和两种模板时不能还原。改接成一条边正好排除了这对观测。未否定模板外的读回。

**原先真会锁。** 外圈同取表 $123$。取 $q$ 行外圈边真色 1，$r$ 行外圈边取 3，全部跨边取 2，路首色 1，$C$ 取 $(1,2)$，配对边取 3。这是一份 $H$ 解。三直边真色都是 1，各端其余两边都用满 $2,3$，固定这些保留边时九圈不能填。取同一份外区染法，按上面的规则把 $C$ 改为 $(2,4)$ 就能回填。在这组模板中改变 $C$ 的选择涉及整条任意长的路。没有断言原图的所有算法都须改动这么多边。

## 6　直接用四口或五口替掉一整侧

这个独立判据不要求预先找到 §4 的两套局部填法。仍取 §3 的 $S$，但这次直接在 $G$ 上操作。$S$ 的端口是 $e_1$ 拆出的两臂以及全部跨区边。设 $|F|=2$ 或 $3$，端口总数为四或五。

### 6.1　适用条件

- $S$ 各点在 $G$ 中度三，所有端口的表均为同一三元集 $T$。内部表可以不同。
- 取颜色槽集合 $T$。每条内部边给一个双射 $\lambda_e:T\to L(e)$，端口取恒等。任意两条在 $S$ 内相邻的边，对其任一公共真色，两处的逆像必须相同。内部全同表时自动成立。混合表时可把每个真色的连通支撑作为一个变量，强制每条边的三个变量使用不同槽，端口固定槽，可直接检验证书。
- 最终替换必须通过 §6.3 的大小比较。

在这侧把每条端口边暂时截成一条悬边。普通行可自由换名成三个槽。任何正常槽染色按 $\lambda_e$ 逐边翻译仍正常，因一次真色冲突会要求两条边同槽。端口颜色原样输出。因而只须从部件新解的**整组**真色中，找一份旧侧正常槽染色。并不要求所有实际真色解都能逆译成槽。

### 6.2　保住指定普通状态

用等色位置划分记一个状态，忽略三个颜色的整体改名。普通见证在旧侧给定初始状态。对任一颜色，用点数减去该色内部边数的两倍，得到该色端口数。故三个端口计数同奇偶。这是多口件的奇偶引理。双色交换均在旧侧的普通槽染色上完成，包含悬边，在悬边的叶点停下。

**四口。** 若初始四口全同色，取该色和另一色，翻转一条从端口出发的双色路，得到两两相等的第二状态。以这两对分别直连远端，部件没有内部点。这两个状态都能在原侧实现。

若初始为两对同色，两对之间异色，取这两色，翻转一条端口双色路。若得到全同色，按原两对直连。否则得到另一种二二划分。取第三种二二划分，将其中两对分别接到两个新点，用一条表 $T$ 的边连这两点。该部件要求各点的两个口不同，两边所用的两色集合相同，恰好允许前两种状态。各情形都保住了原普通状态。

**五口。** 每份槽染色的端口计数都是 $3,1,1$。在五个端口上作简单图 $W$。若某一状态的两个单现色出现在 $i,j$，即放边 $ij$。同时存一份对应槽染色。初始状态是一条指定边。

对已得边 $ij$，设三现色为 $h$。从 $i$ 口沿它的颜色与 $h$ 形成的双色路交换，另一端必是某个三现色口 $k$。新状态的单现位置是 $k,j$。同理从 $j$ 出发可得到 $i$ 的另一个邻点。每条新边只需处理一份代表。最多十条边，处理到没有新边时，非孤立点度数均至少二。不必声称找到了所有状态。

初始边必在一条简单圈中。否则它是桥。删桥后两侧各自都必须有圈，因为除桥端之外度数至少二，桥端删桥后也至少一，一个有限树不可能仅在该端有叶。两侧各至少三点，与总共五点矛盾。

选含初始边的一条简单圈，按长度取部件。

| 圈长 | 用什么替换 | 允许的单现位置对 |
|---|---|---|
| 3 | 三个圈口共接一新点，另两口直连 | 三个圈口中任选两处 |
| 4 | 三点路。圈上两对相对位置各接一个路端，余下第五口接中点 | 两对中各取一处，即该四圈的边 |
| 5 | 五点圈，各按顺序接一口 | 沿该五圈相邻的两处 |

三圈行由新点处三色互异立得。四圈行中路端两个口互异，三个重复色的位置必须包括中点和两个路端各一口。反向填入两个缺色即成。五圈行中，若两个单现色口不相邻，其中一个单现口的两邻口都是三现色。该点两条圈边均须避开本点单现色与三现色，不可能互异。反之，若端口沿圈为 $(a,b,c,c,c)$，圈边从前两口之间起依次取 $(c,a,b,a,b)$ 即可。故三种部件的全部状态都已由旧侧的见证覆盖。

### 6.3　为何严格下降且能联合读回

部件内部边与重接边全用 $T$。所有直连均连接原见证同行的两口，远端若相同则原见证已冲突。其余重接用全新内点。无自环，允许平行边。初始状态保留意味着可整体给新部件的三行换名，在每个外口完全恢复旧普通行。旧外端的列表也不变。

设 $s$ 为旧侧点数，$s'$ 为替换部件点数，$j$ 为旧侧各点 $J_*$ 贡献之和。由三度计数，含悬口的 $m$ 口侧连同接边共有 $(3s+m)/2$ 条相关边，直连一对时该对计一条。替换后 $J_*$ 减去 $j$，边数减少 $3(s-s')/2$。所以只要 $j>0$，或 $j=0$ 且 $s>s'$，就严格下降。特别地，四口 $s>2$ 或五口 $s>5$ 必过。即使点数相等，内部混合表产生的正贡献也可保证严格性。

任一替换图解在这些端口给出一个表内状态，直连色复制两次。选所存代表，把三槽整体改名以符合每个口的真色，最后才用 $\lambda_e$ 翻译内部。全部跨区边和两臂同时接回。九圈和另外四条臂从一开始就留在替换图，其真色不动。无需再解一次锁圈问题。

这一节用到了已知四、五口件理论。这里特意构造包含原普通状态的较小部件。仅知道新状态集包含于旧状态集，还不足以保证原来的外行能接上。更大的切口不能从五顶点无桥的论证直接推出。

## 7　四项能不能降到三项

以下给出一张真实连通图，说明若要用“某几项取这些值就必定坏”来精确描述固定外色后的失败，四项有时不可少。它也区分了 §4.2 的充分条件与 §4.3 的精确条件。

### 7.1　棱柱与实际外部染色

令 $H$ 为两个八圈对应点用八条竖边相连的棱柱。上下圈编号 $0,1$，各圈从位置 0 开始编号，横边 $j$ 连接 $j$ 与 $j+1$，模八计算。竖边用普通行 $p$，横边从第 0 条起交替用 $q,r$。

$e_1$ 为位置 0 的竖边，$e_0,e_2$ 分别为上、下圈的第 2 条横边。三直边和上下两圈的第 0、7 条横边用表 $123$，其余边均用 $456$。按 §5 同一接线行展开。$H$ 连通，$G$ 只有三个度二中心，故所有普通见证仍在组内配对。

令 $S$ 只含位置 0 的上下两点，四条跨边各自悬空。$K$ 保留这四条边在外侧的端点，删侧换成四片新叶子。取以下十六份 $K$ 解。

- 所有表 $456$ 的边用普通行号加三。
- 两条第 7 横边均用 3。两条第 0 横边分别用 $s,t\in\{1,2\}$。
- $e_0,e_2$ 分别用 $a,d\in\{1,2\}$。

四个可变读数可独立组合，因为对应的四条边在 $K$ 中两两不相邻，与其他表 $123$ 边也无冲突。其余读数完全相同。这里的独立性直接由这张小图核对。

### 7.2　没有模板遗漏的局部障碍

原位置 0 的两点都已有真色 3，另一个跨边色分别为 $s,t$，故唯一可用臂色是 $x=3-s,y=3-t$。这已经穷尽固定这些外色后的悬边选择。两点各给 $1,2$ 两张单臂模板就能表示全部可能。由 §2，

$$
 \text{失败}\quad\Longleftrightarrow\quad
 a=3-s\ \text{且}\ d=3-t.
$$

十六份中四份失败，十二份成功。比如 $a=d=1,s=t=2$ 失败。对每份失败输入，任意翻转四项之一，另三项和全部其他边不变，所得真实输入就成功。因此没有一个只固定至多三项的局部禁串能正确拒绝这份输入而保留所有成功者。这证明 §4.3 的四项失败见证界在规定的表示方式下可取到。

它不排除用两个等式及其合取作判断，也不排除重选小图解，或把第 0、2 段的两臂也拆开。棱柱实例本身可染。一个三项投影不够描述逐份可还原性，更不能用来否定一般 LECC。

## 8　精确停点和文献范围

**最后可证的一步。** 固定各点的模板与接法，令 $W$ 为同一张 $K$ 的真实解投影到 $a,d,w$ 得到的集合。给定 $w$，先查跨边有无同点同色，再看内部公式是否可行。任一检查失败，至多两个跨边读数已足够。若都通过但仍无法回填，则 §2 的唯一坏对存在，并且两个臂色都已被迫取坏对的对应坐标。每个坐标若被迫，至多一条跨边观测就可迫使它。因为向基础公式加入“该坐标不等于坏值”的单位限制，再加跨边观测会不可满足，而跨边观测本身可满足。由 §4.2，失败小组必须包含这个单位限制组，余下至多一组。两臂可分别由不同跨边所迫。加上 $a,d$ 就是四项。

对于“每份小图解都能按本协议还原”，最小兼容要求是 $W$ 的相应投影避开所有上述局部禁串。对于“至少选到一份可还原解”，只需 $W$ 含一条同时避开全部禁串的完整记录。这两个量词不能交换。即使每一小组都各自能找到安全输入，也没得到同一份外部染色。

**过不去的一步。** 极小性只给 $W$ 非空。还没有从三直边同分量及普通双色路内部配对，推出必能找到合适的区域、模板和接法，使一份真实记录避开全部禁串。特别是两套局部填法未必覆盖外部所需的全部选择，不能把某份 2-SAT 不可满足扩张为图不可染。§6 的槽双射和大小比较也没有全称保证。这里止于这两个有严格还原证明的条件，不增加母图枚举或圈秩上界。

### 查新和实际采用的方法

- 本轮推导前检索 [arXiv 美式](https://arxiv.org/search/?query=%22list+edge+coloring%22&searchtype=all)、[英式](https://arxiv.org/search/?query=%22list+edge+colouring%22&searchtype=all)、预染延伸、次三度 Kempe 交换、列表打包、三次图多口件，以及 [Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring)、[英式](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)和子问题接口。读到 Palomar 修订 4680。后续追加的 Alon–Tarsi 和二部图等组合搜索部分返回 429。已读到下列原始文稿、论文摘要和代码。检索范围内未见一般静态证明，也未见从本轮两条起始条件直接推出覆盖全部九圈的结果。没有据此主张首创。
- 读到的[静态 Lean 题面](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean)末尾仍有占位。[R3 归约](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/wpc-list-edge-colouring-conjecture.R3.lean)的入口仍以 H1、H2 为前提。[在线反例源码](https://raw.githubusercontent.com/truth-mines/online-list-edge-colouring-counterexample/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)将静态三色和在线四色分开。仅核对文本，没有重编外部 Lean。
- [Jafari 预印本原稿](https://arxiv.org/pdf/2608.22895)的符号计数处理特定完全图等图族。[预染延伸](https://arxiv.org/abs/1709.04027)有平面、额外表长等条件。[列表交换](https://arxiv.org/abs/2110.06191)有平面和度数条件，[次三度交换](https://arxiv.org/abs/1005.2248)的相应定理用四个普通色。均未当作本题的保色定理。亦对照[核定向](https://arxiv.org/abs/1508.01820)和 [DP 边染色](https://arxiv.org/abs/1705.04883)的限制。
- §6 采用 Fiol 与 Vilaltella [原文](https://arxiv.org/pdf/1308.0480)的状态包含方法，特别是引理 4.1 的端口双色路及 §5 的不可约性。该稿列出四、五口已知界 2、5，并引 [Cameron、Chetwynd、Watkins 1987 年发表论文](https://doi.org/10.1002/jgt.3190110104)。后者本轮核对 Crossref 书目信息，没有独立核读全文。§6 直接证明保留指定普通状态和译回真色所需的版本。没有把普通多口件定理直接当成任意列表定理。
- §4 采用经典 [2-SAT 蕴含图方法](https://doi.org/10.1016/0020-0190(79)90002-4)和多数封闭性，文内给出所需的失败见证证明。复算用 [NetworkX 强连通分量实现](https://networkx.org/documentation/stable/_modules/networkx/algorithms/components/strongly_connected.html)及凝聚图拓扑排序。算法论文核对书目信息，实际使用的源码和计算见下。没有将软件自查写成独立复现。

## 9　自查与内嵌程序

将下方唯一的 Python 代码块保存为任意 Python 文件，在 Python 3.11 与 NetworkX 3.6.1 下运行，保持断言开启。所有数据都在代码内。无需旧稿脚本、图数据或求解器。以下输出来自把本文件代码块抽到临时目录后运行。

~~~text
residual checks 3969 failures 33
G,H,K (65, 96, 88) (56, 84, 88) (8, 12, 8) observations 324 arms [(1, 1), (2, 2), (1, 1)]
five ports 1 3
five ports 3 4
five ports 5 5
nonempty abstract signatures with min active degree 2 313
prism (25, 36, 8) (18, 23, 8) success 12 of 16
PASS
~~~

- §2 固定 $T=123$，另可用四个新色，覆盖两个二元集 $U,V$ 所有重名方式。首末段两臂被删去的颜色不影响余表条件，程序用 8、9 占位，直接枚举九条圈边。共 3969 项，33 项失败，判据一致。
- §5 只取 $n=4,\ell=3$，按 $(|V|,|E|,J_*)$ 输出统计。检查起始锁住、弱接法的真实冲突、324 组空组至两项观测、同一份 $K$ 解读回 $G$ 时每条边的表和相邻冲突。程序检查的是本例给出的模板，未穷举一般图的模板和所有接法。自由匹配的普遍处理由 §4.1 手证给出。
- §6 核对三种五口部件的单现位置恰组成对应圈，另核对五个端口上的抽象简单图，不枚举母图。§7 逐一验证十六份真实输入、十二份成功回填与四份失败的所有单项翻转。未重跑上轮证书。

~~~python
# Python 3.11+, networkx 3.6.1. Do not use -O.
from itertools import combinations, product
from collections import defaultdict, Counter
import networkx as nx

if not __debug__:
    raise RuntimeError("assertions required")

T = frozenset((1,2,3))
p,q,r = 1,2,3

def add(G,e,u,v,L,row):
    assert u!=v and e not in G and row in T
    L = frozenset(map(int,L)) if isinstance(L,str) else L
    assert len(L)==3
    G[e]=(u,v,L,row)

def adj(G):
    A=defaultdict(list)
    for e,(u,v,L,t) in G.items():
        A[u].append(e)
        A[v].append(e)
    return A

def check(G,z=None):
    if z is not None:
        assert G.keys()==z.keys() and all(z[e] in G[e][2] for e in G)
    A=adj(G)
    for E in A.values():
        assert len({G[e][3] for e in E})==len(E)
        if z is not None:
            assert len({z[e] for e in E})==len(E)
    return (len(A),len(G),sum(len({G[e][2] for e in E})-1 for E in A.values()))

def expand(H,D):
    G={e:w for e,w in H.items() if e not in D}
    for i,e in enumerate(D):
        u,v,L,t=H[e]
        a,b=("a",i),("b",i)
        st=(1,2,3)[i]
        assert t!=st and L==T
        for h,(l,k,c) in enumerate([(u,a,t),(b,v,t),(("z",i),a,st),
                                    (a,b,6-t-st),(b,("z",(i+1)%3),st)]):
            add(G,("Q",i,h),l,k,L,c)
    check(G)
    assert Counter(map(len,adj(G).values()))[2]==3
    assert set(map(len,adj(G).values()))=={2,3}
    return G

def fill(arms,tables):
    choices=[]
    for (x,y),L in zip(arms,tables):
        choices.append([(f,m,g) for f,m,g in product(L,repeat=3)
                        if len({x,f,m})==len({y,m,g})==3])
    return next((z for z in product(*choices)
                 if all(z[i-1][2]!=z[i][0] for i in range(3))),None)

def local():
    n=fail=0
    # Up to renaming, any three 3-sets lie in a set of at most 9.
    # Here we check all U,V on 7 labels with T fixed, including disjoint pairs.
    for U,V in product(map(frozenset,combinations(range(1,8),2)),repeat=2):
        bad=[]
        for x,y in product(T,repeat=2):
            real=fill([(8,8),(x,y),(9,9)],[U|{8},T,V|{9}]) is None
            claim=(U==V==T-{x} if x==y else
                   len(U&V)==1 and U-V=={y} and V-U=={x})
            assert claim==real
            if real:
                bad.append((x,y))
                assert x not in U
            n+=1
        assert len(bad)<=1
        fail+=len(bad)
    print("residual checks",n,"failures",fail)

def sat(variables,ban):
    # Each pair of literals in ban is forbidden simultaneously.
    J=nx.DiGraph()
    J.add_nodes_from(product(variables,(0,1)))
    for (u,i),(v,j) in ban:
        J.add_edge((u,i),(v,1-j))
        J.add_edge((v,j),(u,1-i))
    D=nx.condensation(J)
    C=D.graph["mapping"]
    if any(C[v,0]==C[v,1] for v in variables):
        return None
    rank={c:i for i,c in enumerate(nx.topological_sort(D))}
    val={v:int(rank[C[v,1]]>rank[C[v,0]]) for v in variables}
    assert all(val[u]!=i or val[v]!=j for (u,i),(v,j) in ban)
    return val

def family(n=4,h=3):
    N=2*n*h
    H={}
    B=[("B",i) for i in range(2*n)]
    C=[("C",i) for i in range(N)]
    A=[("A",i) for i in range(N)]
    S=set(C+A)
    for i in range(2*n):
        add(H,("b",i),B[i],B[(i+1)%(2*n)],T,q if i%2==0 else r)
        k=i//2*(2*h)+(2*h-1)*(i%2)
        add(H,("t",i),B[i],A[k],"124",p)
    for i in range(N):
        add(H,("c",i),C[i],C[(i+1)%N],
            T if i==0 else ("245" if i%2 else "126"),q if i%2 else p)
        add(H,("r",i),C[i],A[i],"345",r)
        if (i+1)%(2*h):
            add(H,("w",i),A[i],A[i+1],"125",p if i%2 else q)
    D=[("b",0),("c",0),("b",2)]
    assert nx.is_connected(nx.Graph((u,v) for u,v,_,_ in H.values()))
    assert all(len(es)==3 for es in adj(H).values())
    G=expand(H,D)
    K={e:w for e,w in H.items() if e[0]=="b"}
    for i in range(n):
        add(K,("k",i),B[2*i],B[2*i+1],"124",p)
    assert check(K)[2]<=check(H)[2]<=check(G)[2] and len(K)<len(G)
    assert check(G)[:2]==(2*N+2*n+9,3*N+3*n+12)
    assert check(K)[:2]==(2*n,3*n)
    slots={}
    def proposals(e):
        k,i=e
        if k=="r": return (3,3)
        if k=="w": return (2,1) if i%2 else (1,2)
        assert k=="c"
        return (2,4) if i%2 else (1,2)
    inc=adj(H)
    for v in S:
        for j in (0,1):
            slots[v,j]={e:proposals(e)[j] for e in inc[v] if e[0]!="t"}
            assert all(c in H[e][2] for e,c in slots[v,j].items())
            assert len(set(slots[v,j].values()))==len(slots[v,j])
    ban=[]
    for e,(u,v,_,_) in H.items():
        if u in S and v in S and e!=D[1]:
            for i,j in product((0,1),repeat=2):
                if slots[u,i][e]!=slots[v,j][e]:
                    ban.append(((u,i),(v,j)))
    def solve(obs):
        extra=[]
        for e,c in obs:
            if e==D[0]:
                u=H[D[1]][0]
                bad=[(u,j) for j in (0,1) if slots[u,j][D[1]] not in T-{c}]
            else:
                u=H[e][1]
                bad=[(u,j) for j in (0,1) if c in slots[u,j].values()]
            extra.extend((w,w) for w in bad)
        return sat(S,ban+extra)
    rep={("t",i):("k",i//2) for i in range(2*n)}
    rep[D[0]]=D[0]
    total=0
    for size in range(3):
        for keys in combinations(rep,size):
            for vals in product(*(H[e][2] for e in keys)):
                if size==2:
                    a,b=(rep[e] for e in keys)
                    if a==b and vals[0]!=vals[1]: continue
                    if a!=b and set(K[a][:2])&set(K[b][:2]) and vals[0]==vals[1]: continue
                assert solve(list(zip(keys,vals))) is not None
                total+=1
    weak={e:w for e,w in K.items() if e[0]=="b"}
    for i in range(2*n):
        add(weak,("t",i),B[i],("leaf",i),"124",p)
    zweak={("b",i):(3 if i%2==0 else (2 if i==2*n-1 else 1)) for i in range(2*n)}
    zweak.update({("t",i):(i+1 if i<2 else 4) for i in range(2*n)})
    check(weak,zweak)
    assert solve([(("t",0),1),(("t",1),2)]) is None
    old={e:(1 if e[1]%2==0 else 3) if e[0]=="b" else
         (2 if e[0]=="t" else proposals(e)[0]) for e in H}
    check(H,old)
    for e in D:
        for u in H[e][:2]:
            assert {old[f] for f in inc[u] if f!=e}=={2,3}
    assert fill([(1,1)]*3,[T]*3) is None
    z={e:old[e] if e[0]=="b" else 2 for e in K}
    check(K,z)
    val=solve([(e,z[f]) for e,f in rep.items()])
    assert val is not None
    out={}
    for e,(u,v,L,t) in H.items():
        if e in D: continue
        if e[0]=="b": out[e]=z[e]
        elif e[0]=="t": out[e]=z[rep[e]]
        else:
            out[e]=slots[u,val[u]][e]
            assert out[e]==slots[v,val[v]][e]
    x,y=[slots[u,val[u]][D[1]] for u in H[D[1]][:2]]
    arms=[(z[D[0]],)*2,(x,y),(z[D[2]],)*2]
    inner=fill(arms,[T]*3)
    assert inner and x==y==2
    for i in range(3):
        for j,c in enumerate(arms[i]+inner[i]):
            out["Q",i,j]=c
    check(G,out)
    print("G,H,K",check(G),check(H),check(K),"observations",total,"arms",arms)

def parts():
    # Three five-port pieces, recording the two singleton positions.
    cases=[
        (1,[],[0,0,0,None,None],set(combinations(range(3),2))),
        (3,[(0,1),(1,2)],[0,0,1,2,2],set(product((0,1),(3,4)))),
        (5,[(i,(i+1)%5) for i in range(5)],list(range(5)),
         {(0,1),(1,2),(2,3),(3,4),(0,4)})]
    for n,E,P,expected in cases:
        got=set()
        for internal in product(T,repeat=len(E)):
            A=[[] for _ in range(n)]
            for (u,v),c in zip(E,internal):
                A[u].append(c)
                A[v].append(c)
            if any(len(set(a))<len(a) for a in A): continue
            for w in product(T,repeat=5):
                if n==1 and w[3]!=w[4]: continue
                if not all(len(set(A[v]+[w[i] for i,h in enumerate(P) if h==v]))==3
                           for v in range(n)): continue
                assert sorted(Counter(w).values())==[1,1,3]
                got.add(tuple(i for i,c in enumerate(w) if w.count(c)==1))
        assert got==expected
        print("five ports",n,len(got))
    # Abstract simple graphs on the five named ports, not mother graphs.
    edges=list(combinations(range(5),2))
    cnt=0
    for bits in range(1,1<<10):
        g=nx.Graph()
        g.add_edges_from(e for j,e in enumerate(edges) if (bits>>j)&1)
        if min(dict(g.degree()).values())<2: continue
        assert not list(nx.bridges(g))
        cnt+=1
    print("nonempty abstract signatures with min active degree 2",cnt)

def prism():
    H={}
    for i in range(8):
        add(H,("v",i),(0,i),(1,i),T if i==0 else "456",p)
        for h in (0,1):
            add(H,(h,i),(h,i),(h,(i+1)%8),T if i in (0,2,7) else "456",
                q if i%2==0 else r)
    D=[(0,2),("v",0),(1,2)]
    G=expand(H,D)
    K={e:w for e,w in H.items() if e!=D[1]}
    for h in (0,1):
        for i in (0,7):
            u,v,L,k=K[h,i]
            leaf=("leaf",h,i)
            K[h,i]=(leaf if i==0 else u,leaf if i==7 else v,L,k)
    assert check(K)[2]<=check(G)[2] and len(K)<len(G)
    status={}
    for a,d,s,t in product((1,2),repeat=4):
        z={e:row+3 for e,(_,_,L,row) in K.items() if L!=T}
        z.update({D[0]:a,D[2]:d,(0,0):s,(1,0):t,(0,7):3,(1,7):3})
        check(K,z)
        # Enumerate all permissible arm colours, not just a prescribed template.
        witnesses=[]
        for x,y in product(T-{s,3},T-{t,3}):
            arms=[(a,a),(x,y),(d,d)]
            inside=fill(arms,[T]*3)
            if inside is not None:
                out={e:c for e,c in z.items() if e not in D}
                for i in range(3):
                    for j,c in enumerate(arms[i]+inside[i]):
                        out["Q",i,j]=c
                check(G,out)
                witnesses.append(out)
        status[a,d,s,t]=bool(witnesses)
        assert bool(witnesses)==((3-s,3-t)!=(a,d))
    for w,ok in status.items():
        if not ok:
            for i in range(4):
                assert status[w[:i]+(3-w[i],)+w[i+1:]]
    print("prism",check(G),check(K),"success",sum(status.values()),"of",len(status))

if __name__=="__main__":
    local()
    family()
    parts()
    prism()
    print("PASS")
~~~
