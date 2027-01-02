# 直边分开时，在同一张缩图上联合重选

2026-12-27 · 无穷递降组原任务 · [共享中心稿](LECC_INTERFACE_SHARED.md) §§4、6 续稿 · AI 辅助手证及程序自查，待独立复核

陈冯鹏宇指定暂缓提高圈秩上界，寻找无穷递降中能真正读回的一步。本文由 AI 辅助推导。结论限静态三列表，候选 B / V1。方法障碍限指定的保留条件，候选 C / V1。

## 1　先固定量词和问题

取全体有限无自环多重图，给每条边三项真实列表及一份普通正常三边染色 $\rho$，平行边按身份区分。若有坏例，按同一个字典序

$$
  (J_*, |E|, D),\qquad J_*=\sum_v\max(0,|\{L(e):e\ni v\}|-1),\qquad
  D=\sum_v\sum_{\{e,f\}\subseteq\delta(v)}(3-|L(e)\cap L(f)|)
$$

取极小。不另加三正则、简单性、局部四色、最少顶点或无小割。以下固定一批非空的三边路，及一个与所有路顶点不交的中心区域 $C$。

- 路 $i$ 依序为 $u_i a_i b_i v_i$，三边记 $\ell_i,m_i,r_i$，共表 $T_i$，首末普通行相同。$u_i\ne v_i$。内点全互异，且与保留点不交。
- 两内点各有一条接线 $f_i=a_ix_i,g_i=b_iy_i$，另一端在 $C$。每个中心点最多接两条线。除上述边与 $C$ 内边外没有边碰删除区。固定一份仅在 $C$ 内的列表解 $\phi$，要求它在每个中心点用到的颜色均不在该点的任何接线表内。可另把已经证明对一切输入均能直接复制的余图分量放在本次重选之外。
- 删除 $C$ 及全部路内点，用一条表为 $T_i$ 的直边 $e_i=u_iv_i$ 代替每条路，所得图记 $H$。$H$ 中原有边记作 $B$，即保留原边。余图 $R$ 由 $f_i,m_i,g_i$ 组成，保留它们在中心端的真实重合。$R$ 和 $B$ 是不同的图。
- 本稿聚焦于可能受阻的奇圈对应的直边**彼此分开**。§4 的分离条件还要求这些端点不接触其他直边。§5.3 直接复制的版本不依赖此加强，也不要求 $B$ 有圈。§7 的例族中全部直边在 $H$ 上形成完美匹配，$B$ 只有互不相交的五圈。

**目标的准确含义。** 要找到一份 $H$ 的解，使保留该解在 $B$ 上的颜色后能补回 $G$。可从起始缩图解同时改变任意多条保留边和直边。选定新解后，本文的主要构造直接复制直边色，连两端的外段也不用另选。没有要求原先任意给定的外色都保持。

**两条可用于反证的降步。** §4.1a 只看原表。若对每个潜在受阻圈，能找到一种直边表外的备用色，且该色在圈外的匹配堵不全出口，就能从任一缩图解出发，固定全部直边，逐圈重选保留原边。§8.1 说明一般情况下甚至必须改动无界多条直边。§5.3 允许两类边一起重选。 如果每个潜在受阻圈至少有三个区域能在对应直边上各给出三种真色，每区最多涉及三个圈，且区域方案在同一外部定色下可独立组合，就能同时重选并直接复制。一次最大流可以检查更一般的两处指派条件。§3 给出另一条只看原表、普通行和缩图的充分条件。§§4–5.2 处理每区只有两种选择的情况。§6 说明如何取得联合关系。§7 给出无独立保留偶圈、没有监督完美配对的任意规模降步，§8 给出固定直边与指定二选方案的真实障碍。一般全称保证未证。

**静态离线检查**　先看完整列表、中心内解、缩图及可用的成组换色，再回填原图。无法据此在线承诺。

**核定向检查**　只用普通行、匹配、路圈染色、有限关系与线性独立性，不需要线图有核完美定向。

**DP 检查**　所有相邻边都识别同一个真色。偶圈上同一二元表按真名交替，若最后一道对应扭转，两种起色都可能闭不回去。因此不推出偶圈 2-DP 可染。

## 2　何时需要重选

### 2.1　合法缩图和一个更弱的降步

直边两端不同，故 $H$ 无环边。每条直边继承原路首末的共同普通行，保留点处每个位置的行和表都不变。$H$ 仍有普通三边染色，$J_*$ 恰少了删除点的旧贡献，$|E|$ 减少 $4$ 倍路数加 $|E(C)|$。即使 $J_*$ 不变也严格下降。$D$ 不需要单独比较。$H$ 可以不连通。

一个容易忽略的边界是，若全体接线都满足 §1 的避色条件且 $C$ 有内边，那么仅删 $E(C)$，也已经得到严格较小的实例。删边不增加 $J_*$，任一解直接接回 $\phi$。所以在这组假设下，同一极小坏图中的 $C$ 只能没有内边。该观察没有保证指定的 $H$ 有可还原解。下文坚持用 $H$，也允许 $C$ 全是孤点。§7 给出两种版本。

### 2.2　拒绝的输入串

给一份 $H$ 解，令 $e_i$ 得色 $t_i$。把 $\ell_i,r_i$ 都染 $t_i$。于是段 $f_i,m_i,g_i$ 三张余表都是各自的表删去 $t_i$，每张至少两色。$R$ 的分量是路或圈。路可顺次填。圈有相邻异表时从一张表取邻表没有的首色，向另一方向绕回。全同表且至少三色时末边有余色。故只在全同二表奇圈上失败。

于是只需看下列奇圈 $Q$。每段的三张原表都等于 $T_i$，且全圈共同色至少两个。写 $I_Q$ 为其段集。对任一公共二元子集 $P$，拒绝串为

$$
 b^P_i=\text{集合 }T_i\setminus P\text{ 的唯一元素},\qquad i\in I_Q.
$$

在上述条件下，若不同段的 $T_i$ 不全相同，恰有一串。若段表全同，恰有三串，都是常值串。两条不同拒绝串在**每个位置**都不同。一份缩图解避开每圈全部拒绝串，就按同一组 $t_i$ 同时完成。必要性只针对这个复制方案。即使命中拒绝串，端点有 $P$ 中的空色时仍可以按前稿 §4.2 改一条被删外段。

### 2.3　普通行给出的限制

在同一段，$\ell_i,r_i$ 的行都是 $\rho(e_i)$，而两内点的中边是同一条。故 $f_i,g_i$ 必同行，且与 $\rho(e_i)$ 不同。连续两段的接线共中心点，行不同。因此沿 $Q$ 的接线行给出长度 $|I_Q|$ 的循环相邻异色串。$3|I_Q|$ 为奇数，故 $|I_Q|$ 也为奇数。单段自接会使同一中心处两条接线同行，已不可能。若所有直边同行，接线行只能用另两行在奇圈上交替，矛盾。故每个这样的圈至少有三段，并且直边至少占两行。没有断言每圈用齐三行。

## 3　不依赖某份初始解的选色证书

下面两个条件只用缩图和原来的普通见证。第一个用于获得两种端色选择，第二个让多圈同时满足。允许只在 $H$ 中含有关直边的连通分量上执行，其他分量保留由极小性给出的任一解。

**选一行。** 在所涉的所有分量中，每条边 $e$ 的表中标出一项 $\alpha_e$，要求相邻两边的每个公共色在两处同标或同不标。等价地，按同名色的连通支撑分量设零一变量，对每张表要求三项恰选一项。可直接查验给出的标记。还有一种简单来源是缩图各表有同一个公共色。仅对 $H$ 作此要求，不预设原图可等量二分。

选普通行 $j$，该行每条边都用 $\alpha_e$。另两行的边各留其余二表。标记一致保证不会和已染的第 $j$ 行相撞。另两行组成路和偶圈，故能完成。对任一 $Q$，如果拒绝串在直边上的标记状态不符合行号，直接删除这串。

**特别容易验证的推论。** 若对每个 $Q$，公共二元集 $P$ 中每个色在全圈的各直边上都具有同一标记状态，且第 $j$ 行至少击中每个 $Q$ 一次，则必能同时复制。因为拒绝串 $b^P$ 的各位置要么全部被标，要么全部不被标，取决于 $P$ 中是否已含标记色。实际输入则既有标记色又有未标色，后者来自 §2.3。这里要对每个可能的 $P$ 检查。若 $j$ 只在某些圈出现，只消去满足条件的那些圈，其余继续用下文，但后续重选须保持已用于排除拒绝串的条件，或重新检查那些圈。

**再放宽。** 选定行可以换成任一匹配 $M$，给它逐边指定表色。剩余图只要最大度至多二，且每条余边从两端扣掉指定色后至少两项，每个余圈不为全同二表奇圈，就能按 §2.2 完成。再按已给 $M$ 的实际颜色过滤拒绝串。允许从一份已知缩图解取得边界，余表有单项时也可按 §6 做精确的路圈计算。普通行的特别推论不自动迁移到任意 $M$。

**一个可用的选择保证。** 在余路或余偶圈的每张余表中取二元子集。相邻两集间选一个逐项避同色的双射。沿路总可复合。沿圈若复合为恒等，同样得到两份处处不同的合法染法。特别地，同二表偶圈一定通过，存在一对相邻不交二表时可在该处自由选择最后的双射使闭合。其他情况可用 §6 直接求两份只在所需位置取色不同的完整染法。不能假定每个有解的偶圈总能给每个位置两种颜色。

## 4　从任意一份缩图解读出真正的联合边界

### 4.1　固定保留边时的等价判据

对本节讨论的各潜在受阻奇圈，要求其直边的每个端点不与任何别的直边相接。其他余图分量须在所讨论的输入下能直接完成。对给定缩图解，在端点 $v$ 记录保留原边用色的集合 $S(v)$，并在段 $i$ 读取

$$
  (t_i,S(u_i),S(v_i)).
$$

称 $Q$ 在 $P$ 上锁住，若每段都满足 $t_i=b_i^P$ 且 $S(u_i)=S(v_i)=P$。在一份合法缩图解里，后两个等式已迫使第一个等式。

**等价引理。** 保持本份解在 $B$ 上的所有颜色，允许重染整个删除区，则能接回原图当且仅当没有圈锁住。

若锁住，每个外段只能取该段的 $b_i^P$。每段两条接线和一条中边均只剩 $P$ 内色，即使把中心内染色全部放开，也无法完成奇圈。反过来，复制若失败，但圈未锁住，则至少有一个端点未用满 $P$。在这个端点的外段改取一个空色 $x\in P$，同端接线取 $t_i$，其余偶数条边从中边起交替，首色取 $P$ 中异于 $x$ 的颜色。中心仍用 $\phi$。因为所有这些端点互异，不同圈可同时这样做。前稿的单圈操作由此给出精确的拒绝条件。

### 4.1a　不必预备多份区域解的降步，直边可以全不动

这是对直边分开的一个直接判据。下文的 $Q$ 取遍 §2.2 的**所有潜在**受阻奇圈，按 §4.1 要求它们的直边端点不接触任何其他直边。记 $U_Q$ 为该圈所有直边的两端，$U$ 为这些点的并。对 $v\in U$ 记 $T(v)$ 为唯一相应的直边表，其他点令 $T(v)=\varnothing$。整个判据在取缩图解**之前**就能检查。

给真色 $c$，从 $B$ 中只标出如下的边
$$
     F_c=\{vw\in B:\ c\in L(vw),\ c\notin T(v)\cup T(w)\}.
$$
记 $N_{Q,c}$ 为从 $U_Q$ 沿一条 $F_c$ 边可以到达的所有点，**不剔除**还在 $U_Q$ 内的点。另取图 $H_c$，保留 $H$ 的所有点和表中含 $c$ 的所有边，包括直边。作如下检验
$$
 \text{在 } H_c-U_Q \text{ 中，没有匹配能饱和 }N_{Q,c}. \tag{A}
$$
若 $N_{Q,c}$ 有点已经被删，直接通过。空集则能被空匹配饱和，不能通过。其他情形把候选边的权重设为两端落在 $N_{Q,c}$ 中的个数，最大匹配权重小于 $|N_{Q,c}|$ 即通过。平行边只需保留一种身份并记下来源。这里检测的是**哪些实际位置能被同一个颜色堵住**，没有使用受阻圈之间的完美配对。

**定理。** 若每个 $Q$ 都有至少一个色 $c=c(Q)$ 通过 (A)，则从**任意**一份 $H$ 解出发，所有直边颜色不变，仅改 $B$ 的边，即可得到一份能按 §4.1 同时延伸的 $H$ 解。最多改动潜在受阻圈数那么多条保留边。每圈可以用不同的 $c$，不要求各圈的邻域分开，不要求每圈可预先实现两份或三份不同染法。

**证明。** 假设某个 $v\in U_Q$ 有一条保留边用到 $T(v)$ 外的色。此时 $S(v)$ 不会等于任何可能的 $P\subset T(v)$，所以 $Q$ 没有锁住。以后只在 $F_c$ 中把一条可合法改为 $c$ 的边改到 $c$。这样在每个受影响的 $U$ 中的点，改后仍有一条保留边用到本点直边表外色。先前已经用到表外色的点就不会失去这个性质。任何原本未锁的圈，若受到改色影响就有了这样的表外色，若不受影响则记录不变。

任取现在锁在 $P$ 上的 $Q$ 及通过 (A) 的 $c$。$N_{Q,c}$ 必非空，所以 $c$ 在某条该圈直边的表外，从而 $c\notin P$。对每条 $vw\in F_c$ 且 $v\in U_Q$ 的候选边，$v$ 端所用全部颜色都在 $T(v)$ 内，故未占 $c$。若没有任何一条这样的边能改为 $c$，则每个 $w\in N_{Q,c}$ 必已占用 $c$。这样的 $w$ 不可能在 $U_Q$ 内，否则 $c\notin T(w)$ 也排除了此占用。

这些占用 $c$ 的边本身是一份匹配。它们不能接触 $U_Q$，因为这里所有保留边都只用 $P$ 中的色，而接触 $U_Q$ 的直边两端都在 $U_Q$ 内。于是它们给出 $H_c-U_Q$ 中饱和 $N_{Q,c}$ 的匹配，与 (A) 矛盾。故必有一次合法改动。它消去至少一个锁住的圈，且不会增加任何锁住的圈。重复至全部完成，应用 §4.1。证毕。

**可还原性。** 在 §1 的极小坏例上，缩图严格较小，由极小性得到任一解。上段把它改成另一份真实缩图解，之后固定新解在 $B$ 上的颜色，允许改动被删除的外段，得到原图解，矛盾。判据只依赖真实表、普通见证、中心条件和缩图。它允许改动数随输入无界，§7.5 中甚至给出配对图完全无边、确需改动每个圈旁一条保留边的连通族。

**便于手查的情形。** 若某条 $F_c$ 边两端都在同一 $U_Q$，则 (A) 自动成立。若从 $U_Q$ 经 $F_c$ 能走到 $w\notin U_Q$，且 $w$ 的所有含 $c$ 的边都回到 $U_Q$，也自动成立。更一般地，多个出口在删去 $U_Q$ 后可能各有候选堵边，却无法由同一匹配同时堵住。取任一 $W\subset N_{Q,c}\setminus U_Q$，若它在 $H_c-U_Q$ 中独立且邻点少于 $|W|$，就足以排除饱和。

**限制。** 通过 (A) 的圈可以混合不同备用色处理。若仅部分圈通过，应先让其他圈保持未锁，再运行本步骤。对某个 $Q$ 找不到任何这样的色，只表示该充分条件未通过。某份匹配可能根本不能成为完整列表解的一个色类，更不能将不同匹配按真色直接拼成一份缩图解。若所有 $F_c$ 都空，此法没有改动可做。后文给出允许同时改直边和保留边的另一条路，§5.4 末说明如何合用。

### 4.2　独立区域，输入先后次序和量词

在 $H$ 选择若干两两不共顶点的边子图 $Z_j$。每个区域都可以很大，可以包括直边和 $B$ 的边，外部允许有固定边横跨两个区域。给其余边一份共同的正常定色。每个区域各给两份完整的内部合法染法，必须都避开所有已定相邻色。用 $x_j=0,1$ 表示选择。因此任意一串选择都给同一张 $H$ 的真实解。只给每个接点各列两个候选不够。

取得这些数据的三种方式如下。

1. 由 §3 直接构造，或者在局部保留原缩图解的边界后求两份路圈染法。
2. 从缩图解 $z$ 和色对 $a,b$ 出发，只在一条完整的实际 $a,b$ 路或圈上换色，逐边检查新色都在表内。选出的分量须顶点不交，可以分别选不同色对。也可以用其他改动，只要两份区域解都通过上面的共同边界检验。
3. 若先从有解性挑一份 $z$，可以完全放弃其在若干整个连通分量上的颜色并重建。其余分量的颜色不改。下文只使用已明确给出的缩图染法，绝不把一份可延伸的原图解作为输入。

**量词。** 在给定图类上，若用结构条件构造区域和边界，则得到“$H$ 有解推出有一份可还原的 $H$ 解”。若区域由起始解决定，作为普遍构形降步须证每份起始解都能产生合格区域，或另给独立的选解办法。对某一实际实例，拿到具体两份区域解并检验证书也足够。下文 §§5.3–5.4 给出可只用原表和普通行检验的入口，§7 可从任意初始解重建。后文的反例限制一种固定的区域选择。

### 4.3　一个圈在多个区域上到底拒绝哪些组合

把段 $i$ 的记录拆成两个端点记录 $(t_i,S(v))$。每个端点记录至多取决于一个区域，因为两个区域不能共顶点。若 $t_i$ 会变化，则含该直边的区域同时控制它的两个端点。对于一个圈，只保留能改变至少一个端点记录的区域，集合记 $D_Q$。改变的含义包括集合变化，不把两条保留边互换了但集合不变误当成有效变化。

对每个可能的 $P$ 检查锁住所要求的所有端点记录。固定记录若不合就丢掉这一 $P$。任何变化的端点记录，在两个取值中至多有一个符合要求。若同一区域在多处被要求取相反值，该 $P$ 也不可能。否则得到 $D_Q$ 上一个必须禁止的完整串。每个有效区域都被指定了，因为它至少改变一个记录。

**关键限制。** 当 $D_Q$ 非空，不同 $P$ 若都能锁住，它们要求的串在每一位相反。因为在同一端点，两个 $P$ 要求不同的直边色和不同的保留色集，绝不可能在同一个位值下满足。因此每圈至多拒绝两串，若有两串则恰好逐位相反。若 $D_Q$ 为空，只能恒通过或恒失败。该结论直接从真实联合边界得到，对任意多处重复读取同一变量仍成立。

## 5　让任意多个圈同时通过

### 5.1　每圈可以怎样提出一个充分要求

丢弃没有拒绝串的圈。恒失败的圈要更换区域，不能直接用本节。给各个区域再加固定参考点 $0$，其值规定为零。每个待处理圈任选其一个拒绝串 $b$。可用的方程如下，运算都在二元域。

- 若只拒绝一串，可选任一 $j\in D_Q$，要求 $x_j=1-b_j$，画边 $0j$。
- 无论拒绝一串或相反两串，都可选不同的 $j,k\in D_Q$，要求 $x_j+x_k=1+b_j+b_k$，画边 $jk$。

每条方程单独成立就能排除该圈的全部拒绝串。对不同圈，允许画出端点相同的边，须保留各自标签。一个只读一位却拒绝两个值的圈没有可选方程。

**定理。** 若能从每个待处理圈各取一条上述边，使所取边组成森林，则 $H$ 至少有一份可还原解，且可直接构造。即使成环，只要每个环上右端常数之和为零也成立。

证明。含参考点的树以它为零根，其余树任选根值，沿边定下全部变量。若有环，先取生成森林，余边由环条件保证。所得是一份真实缩图解，由 §4.3 没有圈锁住，再由 §4.1 同时补回。所改变的保留边只在允许重选的区域和预先重建的分量内，不要求数量有常数上限。

### 5.2　不用预先猜出每圈派给谁

对一批待处理圈 $\mathcal S$，把它们全部可选方程的左端看成零一向量。记这些向量张成空间的维数为 $r(\mathcal S)$。等价地，将候选边全部画出，维数就是该图的顶点数减分量数，参考点和孤点也按同一规则计入。树边向量独立可从叶子消去，环的向量之和为零，故这个公式适用于平行边和删去参考坐标后的向量。

**独立代表判据。** 能逐圈选成森林，当且仅当对每个子族都有
$$
                 r(\mathcal S)\ \ge\ |\mathcal S|.
$$
这是 Rado 独立代表定理的向量情形。为明确适用范围，给出证明。必要性直接。充分性对圈数归纳。没有圈时成立，单圈选非零向量。若有非空真子族取等，先对它选出独立代表，正好张成该子族全空间。对其余圈在商空间选代表，任一子族在商中的秩由并上刚才紧子族后的秩扣去紧子族大小得到，仍满足条件。把两部分合起来即独立。若没有非空真子族取等，任挑一个圈的一条非零向量，模掉该向量。余下任一非空子族原先至少多一维，模掉最多损失一维，仍可归纳。证毕。

**不用算矩阵的等价写法。** 单拒绝圈的候选图是 $\{0\}\cup D_Q$ 上的完全图，双拒绝圈是 $D_Q$ 上的完全图。若每个非空子族的变量并集至少与圈数相等，并且每个非空纯双拒绝子族的变量并集至少比圈数多一，则满足判据，反向也成立。将任一候选并图按分量拆开，含参考点的部分只需普通并集界，其他部分全是双拒绝圈，多一项正好支付该分量减掉的一。反向由秩不超过整个变量数、纯双拒绝族还要再少一得到。

这比要求每个圈有自己独享的换色路宽。变量可由任意多圈共用。可按给出的森林逐项验算，也可在多个圈的候选边副本上做分区拟阵和图拟阵的交。后文程序检查连续三元组例中的路径森林、全部三元组和所得染色，未实现一般拟阵交求解器。

### 5.3　主降步，三份染法和每个区域的两次使用

不要求区域之间的选择图无圈。对若干个两两不共顶点的区域，各给出**三份**满足相同外部定色的合法染法。只用其中能在某条直边上给出三种不同真色的区域。对每个潜在受阻圈 $Q$ 和这样的区域 $j$，只要 $j$ 在 $Q$ 中有一条如此的直边，就画一条关联 $Qj$，保存一条对应直边。同一对只计一次。一份缩图解在其他边的颜色无需逐项覆盖其表。

**三选定理。** 对任一圈子族 $\mathcal S$，记 $d_{\mathcal S}(j)$ 为区域 $j$ 与其中多少个不同的圈关联。若
$$
       \sum_j \min\{2,d_{\mathcal S}(j)\}\ \ge\ 2|\mathcal S| \tag{1}
$$
对所有子族成立，就能选出一份缩图解，使每个圈都能直接复制。条件可由一次最大流检验。特别地，每圈至少关联三个区域，每个区域至多关联三个圈，就自动成立。没有要求监督配对图有任何边，也没有要求保留原边中有偶圈。

**证明。** 源到圈容量 2，每个关联容量 1，区域到汇容量 2。让源侧的圈恰为 $\mathcal S$。各区域放在割的哪一侧更优可独立决定，最小割容量为
$$
2(|\mathcal Q|-|\mathcal S|)+\sum_j\min\{2,d_{\mathcal S}(j)\}.
$$
从零流沿增广路每次加整数，若流不满而无路，源可达集给出不足的割，违反 (1)。故能给每个圈分配两个不同区域，每区域至多用两次。特别情形来自 $\min(2,d)\ge 2d/3$ 对 $0\le d\le3$ 成立。

在分配给一个圈的两个区域之间连一条边，保留平行边。禁止它们的两条见证直边同时取某个拒绝串的对应颜色。由于不同拒绝串在两处都逐项不同，且每一处的三种选择各给一个不同真色，**固定一侧，另一侧至多禁掉一种选择**。所得多重图每点至多两条关联边。以任意次序决定各区域，每个先定邻边至多禁一个选项，三选至少剩一个。未参与的区域任选。每个圈都已在被分配的两处避开全部拒绝串，故其余位置不会使这个圈重新失败。各区域的选择同时给出一份正常缩图解，按 §2.2 逐圈补完。证毕。

这里的流只分配用来排除拒绝串的位置，不分配真色。若区域 $j$ 实际有 $k_j$ 份可区分染法，在相应直边上两两异色，可把容量改成 $k_j-1$，同样证明成立。在三列表上一处至多区分三份。也可只对已经固定外部边就能排除的圈以外的部分建流。

**取得三份区域染法的三个入口。**

1. **缩图分量取三份。** 把涉及潜在受阻圈的若干 $H$ 连通分量直接作为区域。若每张表的三项可编号为 $0,1,2$，相邻同名色总获同一编号，则普通行依次加 $0,1,2$ 模三后，按表内编号取色，给出三份解。该条件只看缩图上的同名色支撑，可独立检验。若涉及分量的表都相同，自动满足。不同分量任意独立用不同的换名。
2. **树分量无需任何表间条件。** 保留树形的缩图分量，表可任意。对一个顶点，将关联边和真色作二部关联，每条边连向其三个表项。左度三，右度至多三。两岸补点到等大，再按度差补边到三正则二部多重图。任一左集合的三倍大小不超过其邻集的三倍大小，故可用增广路取完美匹配。取走后重复，得到三层。还原到原来的关联，每层在该点给各边不同色，同一边三层读遍三项。沿树从根出发，对子点的三层统一重排，令父边的三色顺序与父点相同。没有回边，三层就成为三份完整染法。
3. **可放在连通缩图内。** 先从一份缩图解保留区域外所有边。若每处区域边界的固定邻边颜色都不在相邻的区域内边表中，可直接在区域内套用前两种方法。一个与起始解无关的保证是这些跨界相邻表互不相交。否则可只对需要读取的直边要求三份异色，逐份列出合法区域染法即为证书，§7 给出有相邻公共色、标号也未预设的构造。

**一个只用原表和普通见证的结构推论。** 每个危险圈经过至少三个不同的上述可三染区域，每区涉及至多三个危险圈，即能从任一缩图解把这些区域整体重设，区域外原样保留。即使缩图其余部分任意复杂，反证只调用同一极小性一次。(1) 精确判断两处指派能否完成，不是还原的必要条件。这里“可三染区域”特指能按上面入口构造三份不同响应的区域，普通三边可染本身未被当成此性质。

### 5.4　反证时先检查的量词

给一个不依赖起始解的具体使用版本。先从图和表选定两两不共顶点的区域，指定区域内的三份染法以及它们要读取的直边。可以另指定一批连接边（允许为空），给出它们的共同正常列表赋色，验证每份区域染法都能接上。将区域边与指定连接边以外的边统称剩余边。对每一对相邻的重设边和剩余边，要求重设边可能使用的每个颜色都不在该剩余边的表中。重设边包含所有区域边和指定连接边，后者的两端都要查。令区域连同已定连接边覆盖所有潜在受阻圈需要读取的位置，且 (1) 成立。只需查原表归属、局部不冲突、三个读数各异和一次流。没有使用任何原图解。

在这一版本中，若 $G$ 是 §1 取定的极小坏图，则 $H$ 较小，必有解。取任一解，只保留在区域和已定连接边以外的颜色。已查的避色保证重设边与任意剩余解相容。故此时 §5.3 的三选都可实现，重选后直接得到 $G$ 的解，矛盾。§7.2 的固定连接边两端都在区域内，重设时没有剩余边。若没有这些静态保证，也可借助一份已知缩图解验证共同边界，但不能把一份特别合适的未知边界假设为必然存在。

**两条降步可以合用。** 在 §4.1 的分离条件下，先计算每个圈的 (A)。只对不通过 (A) 的圈检查 (1) 和 §5.4 的局部条件。由三选定理重建后，这些圈都能直接复制。再对其余仍锁住的圈执行 §4.1a。此时所有直边都不再改变，已经能复制的圈依旧能复制。最终对未锁但复制失败的圈各改一处外段，即得原图解。这是同一缩图上的一次下降，不需要假定两批圈使用的保留原边互不接触。

## 6　不用把一个区域截成两份或三份

如果位置能沿路圈排列，可按给定边界固定色删去禁色，沿路逐个存“首色、当前色、已读位置的完整串”。每步枚举余表中异于前色的项，圈在最后再验首末异色。每个存下的串用前驱恢复，比较同一份区域解的各端记录。若只想检查若干指定位置是否能同时读出三种不同颜色，可以直接在三份平行的计算中，让每条边记录三元组，在指定位置强制三元组的三项互异，在相邻边处逐坐标异色。每个位置至多 $3^3=27$ 个三元组。首末关系至多 $27^2$ 格。因每次转移都使用同一个前态并且闭合到同一个首态，三个读数各自来自一份完整的染法。这是给定位置时的有限计算，不把任意多个待选位置的联合表声称为多项式大小。

一个更一般的校验是把各区域所有能实现的联合记录作为各自的取值集，用 §4.1 的拒绝条件删掉不能共存的组合。该校验可判断选定区域与外部定色的确切延伸性，但没有自动存在性保证。§5 的意义在于由可检查的支撑、秩或负载给出存在性，不将这个校验的成功作为前提。需要的信息是每一份合法联合记录及拒绝串在两处的投影。它们已足以直接做流和贪心，无须对未核实的边界张量套用秩上界。

## 7　一个连通的任意规模构造，保留区只有五圈

### 7.1　用三正则二部图安排接点

取奇数 $m\ge3$。有 $m$ 个区域编号和 $m$ 个三元组，每组含三个不同编号，每个编号出现三次，三元组按身份区分。任意这样的关联都可使用。最简单的是模 $m$ 的连续三元组 $(j,j+1,j+2)$。取该关联的两份副本，标为侧 $h=0,1$。

将一侧的三正则二部关联图分解成三份完美匹配，按顺序给各条关联编号 $1,2,3$。因为任一左侧点集的邻集至少等大，取一份匹配后仍正则，可逐次取完。两侧用同一编号。这样，每个区域有三个不同的位置可给三个不同的组，每个组也恰好收到各位置一次。这是构图步骤，和监督稿中由**实际保留边**定义的圈间配对图分开。

### 7.2　先建缩图 $H$

以字典序将 $2m$ 个区域 $(h,j)$ 围成一圈。每区有上下两个五圈，点依次编号 $0,\ldots,4$，圈边 $i$ 连 $i$ 到 $i+1\bmod5$。保留原边 $B$ 就是所有这些五圈。位置 $1,2,3,4$ 的直边连同区上下两个同号点。位置 0 的直边从本区上圈的 0 接到**下一区**下圈的 0，编号归其出发区。所有直边形成完美匹配。缩图整体连通，区域间的直边在下文三套染法中都固定为色 2。

记 $A=134,\ U=124,\ V=234,\ F=123$。下表按位置 $0,1,2,3,4$ 读，五位数是逐边颜色串。

| 边或染法 | 每一个保留五圈 | 直边 |
|---|---|---|
| 实际列表 | $A,U,A,U,A$ | $V,F,F,F,A$ |
| 普通见证 | 23123 | 11231 |
| 选择 0 | 12123 | 23331 |
| 选择 1 | 32321 | 21113 |
| 选择 2 | 31314 | 22223 |

直接看每列位置的两条邻圈边及直边，三行实际选择均逐边在表、逐点互异。以选择 2 为例，位置 1、2、3 的直边都能取 2，水平圈边在这三点用 1 和 3，位置 0 的两条圈边取 4 和 3，仍避开固定的跨区色 2。每个区域都可以独立选任一行。各区把自己的两条五圈及四条区内直边作为一个 $Z_j$，跨区直边不归任何一个可变区域。

四种缺色的表都出现。没有一组全局真色恰击每张表一次，因为每色恰属于四种表中的三种，所选总出现次数不可能为四。只排除全局按真名的这种分组，未排除按支撑拆名后的版本。

### 7.3　展开为原图 $G$

每条直边依照 §1 展开为三边路，两个接线表也都给该直边表。将段排成以下余圈。

- **奇圈。** 每一侧每个三元组取它从三个区域收到的三个位置，依位置 $1,2,3$ 顺序接成三个三边段的九圈。相邻段的接线共用一个新中心点。各段表均为 $F$。
- **偶圈。** 对每个 $j$ 和 $i=0,4$，把两侧 $(0,j),(1,j)$ 的位置 $i$ 各取一段，接成两个三边段的六圈。两段表相同，分别是 $V$ 或 $A$。这些圈在 $R$ 内，**不在保留原边 $B$ 上**。

每个中心点目前度二。可在此停止，取 $C$ 无内边。另给出三正则版本。在奇圈上，把两侧对应中心点一一相连，表 $U$，中心解取 4。在每个六圈上，把两个中心点相连，表 $F$，位置 0 的六圈取 1，位置 4 的取 2。所有这些中心边形成匹配，所得 $\phi$ 避开各自两条接线的整张表。两版都满足 §1。

**普通见证验算。** 外段沿用直边行。奇圈三段外行分别为 1、2、3。两条接线在同段取同一行，依段循环错开，例如 2、3、1，中边补第三行。相邻段接线互异，两侧对应中心点缺同行。偶圈同一位置的两段外行都是 1，令接线分别用 2、3，中边各补第三行，则两个中心点同缺 1。三正则版的中心匹配边恰用两端共同缺行。故图简单、有普通三边见证，且原图和缩图都连通。

| 图 | 点数 | 边数 | $J_*$ |
|---|---:|---:|---:|
| 无中心内边的 $G$ | $50m$ | $70m$ | $32m$ |
| 三正则的 $G$ | $50m$ | $75m$ | $42m$ |
| $H$ | $20m$ | $30m$ | $32m$ |

每区每个五圈五点对 $J_*$ 的贡献依次为 $1,2,2,2,1$。展开后路内点同表，中心点只在补了匹配时各贡献一，各版下降都使用 §1 的同一顺序。

### 7.4　为何需要重选，怎样一起重选

先令所有区域都取选择 0。每个奇圈的三条直边都为 3，每个端点两条保留圈边为 1、2，故 $2m$ 个奇圈全部锁住。任何一份原图解都须在每个这样的圈旁改动至少一条保留原边，否则 §4.1 的必要性仍成立。保留原边只在一侧内部，一条至多触及两圈。每侧有奇数 $m$ 个圈，故两侧合计至少要改
$$
                2\lceil m/2\rceil=m+1
$$
条保留原边。这里只给下界，不主张一般可取等。按[监督补推](../AUDIT_LOG.md)的定义，任何见证保留边也只能在同一侧，两侧均奇数，配对图没有完美匹配。该判断直接由图得出，没有依赖尚待复核的代价定理。

不论起始缩图解为何，先把跨区直边统一定为 2。此步骤和重建区域是一次同时替换，不要求中间各单边动作都合法。§7.2 的三份染法对每区位置 1、2、3 分别给出三个不同真色。每个奇圈恰好读三个区域，每区恰好被三个奇圈读取，故 §5.3 自动成立。分配两处后，按度至多二的图逐点选三种方案，使每个奇圈至少有两条直边异色。于是每个九圈都能直接复制，六圈也都能补。重选的所有颜色都来自同一份缩图解。没有改变中心内解，也没有使用保留偶圈、直边共点或监督配对。

连续三元组时只用选择 0、1 也够。对编号 $0,\ldots,m-1$ 按奇偶交替取值，循环末端只出现一对连续相同，不会出现三个连续相同。等价地在一条路径上逐边要求相反，再查跨末端的三元组。这个简化不适用于任意三正则关联。

### 7.5　直边全不动的两族，含没有任何可配对圈的情形

沿用 §7.2 的两侧和 $2m$ 个区域，保留所有列表、每条直边的普通行及六圈安排。只改九圈的三段来自哪里。对每侧第 $j$ 个九圈，取本区位置 1、下标 $j+\delta$ 的区域位置 2、本区位置 3。下标模 $m$，$\delta$ 取 0 或 1。每一段仍恰用一次。普通行顺序仍是 1、2、3，故 §7.3 的两版普通见证、连通性、计数及字典序下降均不变。

取 $c=4$。上五圈位置 1 到 2 的保留边在 $F_4$ 中，因为两条直边同为表 $123$。若 $\delta=0$，两端都在本圈的 $U_Q$。若 $\delta=1$，位置 2 属于另一个圈，但其直边不能取 4，能占 4 的两条保留边都通向本圈的位置 1 或 3。删去本圈的 $U_Q$ 后，位置 2 在 $H_4-U_Q$ 中孤立。两种情况都通过 (A)。因此从任一缩图解出发，直边全部固定，重选保留边就够。

对全取选择 0 的指定起点，$\delta=0$ 时每侧每个圈的端点只和本圈或六圈的端点相邻，监督配对图没有边。每条改动的保留边至多触及一个锁住的圈，故至少要改 $2m$ 条。每区上五圈的位置 1 到 2 那条边直接改为 4 即可，恰改 $2m$ 条。此时 §7.2 给出的三份整区方案对同一区的三个位置总是赋同一个直边色，而且三个位置的保留色集也总各自填满同一个余二表。即使放开这三份方案同时任选，也不能解决这个版本。§4.1a 不需要这种方案。

$\delta=1$ 时该保留边同时触及第 $j$ 和 $j-1$ 圈，每侧按 $j=0,2,\ldots,m-1$ 选它们改为 4。所选边在不同区域，且覆盖每个圈。若一个圈有多处可借色，按 §4.1 只用一处即可。两侧改动共 $m+1$ 条，达到两侧奇数性给出的下界。这里的精确代价只对这两个变式的指定起点成立，不外推到 §7.1 的任意三元组或任意起点。

## 8　两个有可染原图的障碍

### 8.1　即使保留原边可以全部重染，也不能总是固定直边

**待检验的命题。** 若直边互不接触，$B$ 只有互不接触的奇圈，那么给定任何一份缩图解，是否总能固定其直边颜色，只改变任意多条 $B$ 的边，得到一份可按 §4.1 回填的缩图解？这里回填时各条被删外段也可重选。

**反例族。** 取 §7.1 的连续三元组和 §7.3 的无中心内边版本，$m\equiv3\bmod6$。每侧只挑下标 $0,3,\ldots,m-3$ 的三元组作为目标。它们把区域恰好分开，每区在目标中恰出一个位置，记为 $s=1,2,3$。保持普通行、图和全部位置的对应关系。把所有五圈边的表改成 $F=123$。直边位置 0、4 分别改用 $A=134,U=124$。位置 1、2、3 都用 $F$，唯一例外是 $s=2$ 的区域将位置 3 改用 $V=234$。每条展开路及两条接线都随其直边换表。目标圈全部段仍为 $F$。

按 §7.2 的记法取下表作为起始缩图解，所有跨区直边取 1。

| 本区目标位置 $s$ | 每个五圈 | 直边 |
|---|---|---|
| 1 | 31232 | 12311 |
| 2 | 23123 | 11231 |
| 3 | 32132 | 11321 |

在各区这都是正常三边染色，所有真色均在表内。第一行将普通见证循环移一格，末行对换 2、3。每个目标的三条直边全部取 2。只要某个目标的三条直边都不动，该目标每个端点的两条保留边就只能用 1、3。即使其他边全改，这个九圈也仍然锁住。由 §4.1，任何可还原的缩图解都必须相对指定起点改动至少
$$
                           2m/3
$$
条直边。由于目标的直边集不交，不能用同一次直边改色抵消两个要求。这个下界是对**经过同一缩图解并保持其保留原边来还原**的方法说的。原图解本身没有直边。

确实存在可还原的缩图解。把各区统一换成第二行，各边在表，每个九圈读出 $1,2,3$。若该圈全是 $F$，输入不恒定。若第三段换成 $V$，第一、二段仍同为 $F$ 且输入不同，余二表已不同。六圈也能完成。故原图可染。这里所有目标端的保留边都用 $F$ 表，根本没有 §4.1a 所需的备用色。这个反例把局限从“保留原边不能只改常数条”推进到“即使保留原边任意重选，直边也不能一概只改常数条”。

### 8.2　指定两套完整换色未必够

**待检验的具体命题。** 在 §7.1–7.3 的所有关联中，固定跨区色为 2，只准各区域独立使用表中选择 0 或 1，是否总能得到一份可以保持其保留原边颜色而延伸的缩图解？每个奇圈单独都有六份成功的三位选择，每区参与三个奇圈。

**反例。** 取 $m=7$，以二元域三维空间的七个非零向量为区域，三元组为所有无序的 $\{a,b,a+b\}$，共七组。每对点确定一组，每点在三组中。每组若三位全 0，直边同为 3，保留颜色锁住 $12$。若三位全 1，直边同为 1，保留颜色锁住 $23$。若不全相同，就可以复制。因此对一侧选出可延伸组合恰好要求法诺平面两染且无单色线。

若红点数为 $r$，同色点对共有 $\binom r2+\binom{7-r}2\ge9$。若无单色线，每条线恰贡献一对，同色点对总计只能为七，矛盾。故这两套换色哪怕允许同时改变全部区域，也无法还原。这个反例只限制**给定两套**完整选择。另一套二元选择是否存在没有由此排除。允许第三套后，§5.3 直接给出原图解。也可给七个向量按最高非零位分三色，因为同一最高位的两个向量相加后该位消失，不可能有单色线。

**尚未解决的结构问题。** 能否在一般的极小坏图中找到相应的删除区，并从缩图上的真实可变范围推出足够的区域或独立方程，仍未证明。特别是多个直边全落在同一个无法分开的区域、或各区域在共同固定边界下只剩互相冲突的二选时，不能假定有第三份可区分染法。固定区域的失败不证明所有重选失败。本文没有解决一般静态列表边染色猜想，也没有增加圈秩枚举。

## 9　核验范围、来源及附件

**数学与计算的界限。** §2.2 的路圈填法及 §4.1 的单个空色操作来自[前稿](LECC_INTERFACE_SHARED.md)。监督记录中的固定输入下界及配对条件只作对照。本文重新给出所需的锁定必要性，并直接用两侧奇数性排除完美配对。§§3–8 的本轮手证、构造和脚本均为同轮自查，未获外部独立复核。没有把旧稿的核验等级移给新结论。

**实际运行。** 附录与 [LECC_INTERFACE_RESELECT.py](LECC_INTERFACE_RESELECT.py) 内容相同。测试使用 Python 3.11、NetworkX 3.6.1，启用断言。运行命令为

~~~text
python -B -X utf8 LECC_INTERFACE_RESELECT.py
~~~

程序用 Hopcroft–Karp 分解构造用的二部图，用最大基数匹配核对实际配对图，用 Edmonds–Karp 最大流选出每圈两个区域，然后逐边检查重选后的缩图解及回填的原图解。连续组另查路径选色。法诺例枚举的是本轮两套区域染法在一侧的 $2^7$ 种选择，检查锁住的圈数与单色线数一致。两侧对称且没有保留原边跨侧，不需要把一侧的计数说成两侧的全枚举。对更一般的区域没有给出自动发现算法，也未穷举全体缩图解。流构造和贪心输出的改边数未宣称最优。§7.5 另有精确代价的独立构造与下界手证。

另查 §7.5 的两个变式。程序逐圈检查 (A)，每种参数给三份统一起点和一份混合起点，贪心后逐次查锁住集严格缩小。再对全取选择 0 的起点直接构造达到手证下界的解，检查两端空色及完整原图回填。§8.1 逐边核对目标端表、指定起点、另一份可读回的缩图解及其原图解。附录输出中 \`fixed straight\` 三个参数依次为 $m,\delta$ 和是否加中心内边。\`greedy distances\` 为四份起点的构造改边数。\`exact all-zero cost\` 对应另给的最优构造。程序没有穷举最优性或所有起点。§3、§5.2 的一般判据及 §6 的通用算法由手证给出，程序只核对附录所列具体构造。

**检索与适用条件。**

- 本轮先查 [arXiv 的 colouring / coloring](https://arxiv.org/search/?query=%22list+edge+colouring%22+OR+%22list+edge+coloring%22&searchtype=all&order=-announced_date_first&size=50)及预染匹配、可还原构形、Kempe 换色、多极子、独立代表和带颜色的森林。另查 [Palomar 英式拼写](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)、[美式拼写](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring)、edge choosability、precolouring extension、cubic Kempe。查到渐近界、特定图族[预印本](https://arxiv.org/abs/2608.22895)和[在线分离](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json)，未见一般静态解或本题所需的一般重选保证。检索不穷尽，不据此主张新颖性。
- [公开静态规格](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean)仍见占位，[R3](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-list-edge-colouring-conjecture.R3.lean)依赖 H1、H2。[G₈ 固定提交](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)区分列表指数 3 与在线指数 4。部分原始 GitHub 请求返回 503，已用同版本 CDN 或本地安装的库核对，未重编外部 Lean 项目。
- [Edwards 等的预染延伸，Theorem 8](https://arxiv.org/pdf/1407.4339)对次三度多重图给公共四色域，[平面列表预染 Theorem 5](https://arxiv.org/pdf/1709.04027)要求 $\Delta+t$ 色及额外条件，均不能给当前三表任意预染保证。[Cranston–Rabern 的可修补性](https://arxiv.org/pdf/1507.05600)以可执行的双色分量交换为基础，[列表 Kempe 换色](https://arxiv.org/pdf/2110.06191)要求逐边在表且其主要定理有平面和最大度条件。本稿只使用显式通过列表检查的共同换色。
- [Fiol–Vilaltella 的多极子状态](https://arxiv.org/pdf/1308.0480)针对 Tait 染色，启发保留整串。此处还要区分真实颜色和已定边界。[Kazda、Kolmogorov、Rolínek，Definition 18 与 Lemma 59](https://arxiv.org/pdf/1602.03124)对可由删除端点后完美匹配表示的关系给出成对交换性质。本文未假设一般三色联合边界能用一张匹配图表示。流只用于方程或位置分配。
- [Rado 的独立代表定理](https://doi.org/10.1093/qmath/os-13.1.83)书目经 Crossref 核对，原论文 PDF 返回 403，§5.2 已独立给出所用向量版本的归纳证明。另对照[彩色森林预印本](https://arxiv.org/pdf/2609.29351)中的分区拟阵与图拟阵，未使用其渐近打包结论。参考并实际使用了 NetworkX 的[二部匹配](https://github.com/networkx/networkx/blob/networkx-3.6.1/networkx/algorithms/bipartite/matching.py)、[一般匹配](https://github.com/networkx/networkx/blob/networkx-3.6.1/networkx/algorithms/matching.py)、[最大流](https://github.com/networkx/networkx/blob/networkx-3.6.1/networkx/algorithms/flow/edmondskarp.py)和[森林判定](https://github.com/networkx/networkx/blob/networkx-3.6.1/networkx/algorithms/tree/recognition.py)。一般匹配只在去重后的简单配对图或 §4.1a 的单色支撑图上计算，分配后的平行边仍按身份计度。

## 附录甲　复算输出

~~~text
NetworkX 3.6.1
m 3 Fano False centres True (V,E,J*,cc,degrees) (150, 225, 126, 1, {3: 150}) (60, 90, 96, 1, {3: 60}) locked 6 max pairs 2 changed by flow 32 remaining 0
m 5 Fano False centres True (V,E,J*,cc,degrees) (250, 375, 210, 1, {3: 250}) (100, 150, 160, 1, {3: 100}) locked 10 max pairs 4 changed by flow 44 remaining 0
m 17 Fano False centres True (V,E,J*,cc,degrees) (850, 1275, 714, 1, {3: 850}) (340, 510, 544, 1, {3: 340}) locked 34 max pairs 16 changed by flow 116 remaining 0
m 51 Fano False centres True (V,E,J*,cc,degrees) (2550, 3825, 2142, 1, {3: 2550}) (1020, 1530, 1632, 1, {3: 1020}) locked 102 max pairs 50 changed by flow 320 remaining 0
Fano binary locked circles per side {1: 70, 2: 42, 4: 14, 7: 2}
m 7 Fano True centres True (V,E,J*,cc,degrees) (350, 525, 294, 1, {3: 350}) (140, 210, 224, 1, {3: 140}) locked 14 max pairs 6 changed by flow 56 remaining 0
Fano binary locked circles per side {1: 70, 2: 42, 4: 14, 7: 2}
m 7 Fano True centres False (V,E,J*,cc,degrees) (350, 490, 224, 1, {3: 280, 2: 70}) (140, 210, 224, 1, {3: 140}) locked 14 max pairs 6 changed by flow 56 remaining 0
fixed straight 5 0 False greedy distances [10, 10, 10, 10] exact all-zero cost 10
fixed straight 5 1 False greedy distances [10, 10, 8, 0] exact all-zero cost 6
fixed straight 51 0 True greedy distances [102, 102, 102, 102] exact all-zero cost 102
fixed straight 51 1 True greedy distances [102, 102, 100, 0] exact all-zero cost 52
frozen-straight obstruction 3 forced changes >= 2 ordinary lift OK
frozen-straight obstruction 21 forced changes >= 14 ordinary lift OK
frozen-straight obstruction 51 forced changes >= 34 ordinary lift OK
PASS
~~~

## 附录乙　完整自查程序

~~~python
"""LECC_INTERFACE_RESELECT.md, self-check. Python 3.11, NetworkX 3.6.1.
Checks edge identities, max flow and all actual lifts. No external data."""
from collections import Counter, defaultdict
from itertools import product, permutations
import networkx as nx

if not __debug__:
    raise RuntimeError("Run without -O")
R = (1, 2, 3)
F = frozenset(R)
A, U, V = (frozenset(t) for t in ((1, 3, 4), (1, 2, 4), (2, 3, 4)))
VERT = [V, F, F, F, A]
RING = [A, U, A, U, A]
PHASE = [
    ([1,2,1,2,3], [2,3,3,3,1]),
    ([3,2,3,2,1], [2,1,1,1,3]),
    ([3,1,3,1,4], [2,2,2,2,3])
]


def add(G,e,u,v,T,row):
    assert u!=v and e not in G and len(T)==3 and row in R
    G[e]=(u,v,T,row)


def incidence(G):
    g=defaultdict(list)
    for e,(u,v,_,_) in G.items():
        g[u].append(e)
        g[v].append(e)
    return g


def check(G,z=None):
    if z is not None:
        assert G.keys()==z.keys() and all(z[e] in G[e][2] for e in G)
    else:
        z={e:v[-1] for e,v in G.items()}
    adj=incidence(G)
    assert all(len({z[e] for e in es})==len(es)<=3 for es in adj.values())


def stats(G):
    check(G)
    a=incidence(G)
    g=nx.Graph((x[0],x[1]) for x in G.values())
    assert len(G)==g.number_of_edges()
    return (len(a),len(G),sum(len({G[e][2] for e in es})-1 for es in a.values()),
            nx.number_connected_components(g),dict(Counter(map(len,a.values()))))


def design(m,fano):
    assert m>=3 and m%2==1
    if fano:
        assert m==7
        lines=sorted({tuple(sorted((a-1,b-1,(a^b)-1)))
                      for a in range(1,8) for b in range(1,a)})
    else:
        lines=[(j,(j+1)%m,(j+2)%m) for j in range(m)]
    assert len(lines)==m and all(len(set(l))==3 for l in lines)
    inc=nx.Graph()
    lhs=[("l",j) for j in range(m)]
    for v,points in zip(lhs,lines):
        for j in points:
            inc.add_edge(v,j)
    assert all(d==3 for _,d in inc.degree)
    triples=[[] for j in range(m)]
    for i in (1,2,3):
        mat=nx.bipartite.hopcroft_karp_matching(inc,top_nodes=lhs)
        assert len(mat)==2*m
        for v in lhs:
            j=mat[v]
            triples[v[1]].append((j,i))
            inc.remove_edge(v,j)
    assert not inc.number_of_edges()
    return lines,triples


def build(m,fano=False,centres=True,delta=None):
    if delta is None:
        lines,triples=design(m,fano)
    else:
        assert not fano and delta in (0,1) and m%2 and m>=3
        triples=[[(j,1),((j+delta)%m,2),(j,3)] for j in range(m)]
        lines=None
    G,H,phi,words={}, {}, {}, {}
    B=set()
    duals=defaultdict(list)
    def vertex(h,j,k,i):
        return ("u",h,j,k,i%5)
    for h,j in product(range(2),range(m)):
        h1,j1=divmod((h*m+j+1)%(2*m),m)
        for i in range(5):
            for k in range(2):
                e=("ring",h,j,k,i)
                add(H,e,vertex(h,j,k,i),vertex(h,j,k,i+1),RING[i],[2,3,1,2,3][i])
                G[e]=H[e]
                B.add(e)
            add(H,("d",h,j,i),vertex(h,j,0,i),vertex(h1,j1,1,i) if i==0 else vertex(h,j,1,i),VERT[i],[1,1,2,3,1][i])
    def place(q,slots):
        straight=[("d",)+x for x in slots]
        ds=[H[e][3] for e in straight]
        arm=next(c for c in permutations(R,len(ds)) if all(x!=y for x,y in zip(c,ds)))
        n=len(slots)
        path=[]
        for t,slot in enumerate(slots):
            u,v,T,row=H[straight[t]]
            a,b=("a",)+slot,("b",)+slot
            l,r=("l",)+slot,("r",)+slot
            f,y,g=("f",)+slot,("m",)+slot,("g",)+slot
            add(G,l,u,a,T,row)
            add(G,r,b,v,T,row)
            add(G,f,("z",q,t),a,T,arm[t])
            add(G,g,b,("z",q,(t+1)%n),T,arm[t])
            add(G,y,a,b,T,6-arm[t]-row)
            path.extend([f,y,g])
            duals[q].append((("z",q,t),6-arm[t-1]-arm[t]))
        words[q]=straight,path
    for h,l in product(range(2),range(m)):
        place(("Q",h,l),[(h,j,i) for j,i in triples[l]])
    for j,i in product(range(m),(0,4)):
        place(("E",j,i),[(h,j,i) for h in range(2)])
    if centres:
        for l in range(m):
            for t,(u,d) in enumerate(duals["Q",0,l]):
                v,r=duals["Q",1,l][t]
                assert d==r
                e=("c",l,t)
                add(G,e,u,v,U,r)
                phi[e]=4
        for j,i in product(range(m),(0,4)):
            (u,d),(v,r)=duals["E",j,i]
            assert d==r
            e=("p",j,i)
            add(G,e,u,v,F,d)
            phi[e]=1 if i==0 else 2
    check(G)
    check(H)
    ins=incidence(G)
    for e,x in phi.items():
        assert x in G[e][2]
        for v in G[e][:2]:
            assert all(x not in G[f][2] for f in ins[v] if f!=e)
    assert stats(G)==(50*m, (75 if centres else 70)*m, (42 if centres else 32)*m,1,
                      {3:50*m} if centres else {2:10*m,3:40*m})
    assert stats(H)==(20*m,30*m,32*m,1,{3:20*m})
    assert all(H[e][2]==V for e in H if e[0]=="d" and e[-1]==0)
    ground=nx.Graph((H[e][0],H[e][1]) for e in B)
    assert all(len(c)==5 for c in nx.connected_components(ground))
    assert all(d==2 for _,d in ground.degree())
    return G,H,B,phi,words,lines


def paint(H,states):
    z={}
    for e in H:
        name,h,j,*tail=e
        z[e]=PHASE[states[h,j]][int(name=="d")][tail[-1]]
    check(H,z)
    return z


def blocked(H,B,z,words):
    endpoints=defaultdict(set)
    for e in B:
        for v in H[e][:2]:
            endpoints[v].add(z[e])
    owners={}
    locked={}
    for q,(ids,path) in words.items():
        if len(path)%2==0:
            continue
        required={H[e][2]-{z[e]} for e in ids}
        if len(required)!=1:
            continue
        P=next(iter(required))
        ports=[v for e in ids for v in H[e][:2]]
        if all(endpoints[v]==P for v in ports):
            locked[q]=P
            for v in ports:
                assert v not in owners
                owners[v]=q
    g=nx.Graph()
    g.add_nodes_from(locked)
    for e in B:
        a,b,T,_=H[e]
        u,v=owners.get(a),owners.get(b)
        if u!=v and u in locked and v in locked and T-(locked[u]|locked[v]):
            g.add_edge(u,v)
    return g


def allocate(words):
    flow=nx.DiGraph()
    L=[]
    for q,(ids,path) in words.items():
        if len(path)%2==0:
            continue
        L.append(q)
        flow.add_edge("source",q,capacity=2)
        for _,h,j,i in ids:
            assert len({t[i] for b,t in PHASE})==3
            flow.add_edge(q,(h,j),capacity=1)
            flow.add_edge((h,j),"target",capacity=2)
    amount,result=nx.maximum_flow(flow,"source","target",flow_func=nx.algorithms.flow.edmonds_karp)
    assert amount==2*len(L)
    G=nx.MultiGraph()
    G.add_nodes_from(j for j in flow if flow.has_edge(j,'target'))
    for q in L:
        a,b=sorted(j for j,k in result[q].items() if k)
        assert a!=b
        G.add_edge(a,b,key=q)
    assert max(dict(G.degree()).values())==2
    states={}
    for j in sorted(G):
        illegal={states[k] for k in G[j] if k in states}
        states[j]=min(set(range(3))-illegal)
    return states


def lift(G,H,B,z,phi,words,repair=False):
    adj=incidence(H)
    y={e:z[e] for e in B}
    y.update(phi)
    for q,(ids,path) in words.items():
        for e in ids:
            y[("l",)+e[1:]]=y[("r",)+e[1:]]=z[e]
        lists=[G[e][2]-{z[ids[j//3]]} for j,e in enumerate(path)]
        def extend(j,w):
            if j==len(path):
                return w if w[-1]!=w[0] else None
            for v in sorted(lists[j]):
                if not w or w[-1]!=v:
                    hit=extend(j+1,w+[v])
                    if hit is not None:
                        return hit
            return None
        colours=extend(0,[])
        if colours is None and repair:
            P=lists[0]
            assert len(P)==2 and all(t==P for t in lists) and len(path)%2
            j,k,x=next((j,k,x) for j,d in enumerate(ids)
                       for k,v in enumerate(H[d][:2])
                       for x in sorted(P-{z[f] for f in adj[v] if f in B}))
            d=ids[j]
            y[(("l","r")[k],)+d[1:]]=x
            p,step=3*j+2*k,1-2*k
            other,=P-{x}
            y[path[p]]=z[d]
            for a in range(1,len(path)):
                y[path[(p+a*step)%len(path)]]=other if a%2 else x
            continue
        assert colours is not None
        y.update(zip(path,colours))
    check(G,y)
    assert all(y[e]==z[e] for e in B)
    return y


def run(m,fano,centres):
    G,H,B,phi,words,lines=build(m,fano,centres)
    for phase in range(3):
        paint(H,{(h,j):phase for h in range(2) for j in range(m)})
    assert {t[0] for b,t in PHASE} == {2}
    start=paint(H,{(h,j):0 for h in range(2) for j in range(m)})
    paired=blocked(H,B,start,words)
    assert len(paired)==2*m
    assert all(u[1]==v[1] for u,v in paired.edges)
    mx=nx.max_weight_matching(paired,maxcardinality=True)
    assert len(mx)<m
    cert=allocate(words)
    z=paint(H,cert)
    assert not blocked(H,B,z,words)
    lift(G,H,B,z,phi,words)
    distance=sum(start[e]!=z[e] for e in B)
    assert distance>=m+1
    if fano:
        # A whole side. The other copy is identical, with no common endpoint.
        losses=Counter()
        for bits in product(range(2),repeat=m):
            colours=paint(H,{(h,j):bits[j] for h in range(2) for j in range(m)})
            unresolved=blocked(H,B,colours,words)
            assert len(unresolved)==2*sum(len({bits[i] for i in line})==1 for line in lines)
            losses[len(unresolved)//2]+=1
        assert min(losses)>0
        print("Fano binary locked circles per side",dict(sorted(losses.items())))
    else:
        # Use a path of m-1 opposite requirements, then test every triple.
        P=nx.Graph()
        P.add_edges_from((j,j+1) for j in range(m-1))
        assert nx.is_forest(P)
        bits=nx.bipartite.color(P)
        assert all(len({bits[j] for j in group})>1 for group in lines)
        binary=paint(H,{(h,j):bits[j] for h in range(2) for j in range(m)})
        lift(G,H,B,binary,phi,words)
    print("m",m,"Fano",fano,"centres",centres,"(V,E,J*,cc,degrees)",stats(G),stats(H),
          "locked",len(paired),"max pairs",len(mx),"changed by flow",distance,
          "remaining",len(blocked(H,B,z,words)))


def fixed_straights(m,delta,centres):
    G,H,B,phi,words,_=build(m,centres=centres,delta=delta)
    Q={q:ids for q,(ids,path) in words.items() if len(path)%2}
    ends={q:{v for e in ids for v in H[e][:2]} for q,ids in Q.items()}
    at={v:H[e][2] for ids in Q.values() for e in ids for v in H[e][:2]}
    assert len(at)==sum(map(len,ends.values()))
    adj=incidence(H)
    c=4
    safe={e for e in B if c in H[e][2] and all(c not in at.get(v,()) for v in H[e][:2])}
    options={}
    for q,S in ends.items():
        options[q]=sorted(e for e in safe if S.intersection(H[e][:2]))
        N={w for e in options[q] for v,w in permutations(H[e][:2]) if v in S}
        assert N
        if N.isdisjoint(S):
            # Edges disjoint from N have zero weight and can be dropped.
            J=nx.Graph()
            for a,b,T,_ in H.values():
                if c in T and a not in S and b not in S and (a in N or b in N):
                    J.add_edge(a,b,weight=int(a in N)+int(b in N))
            match=nx.max_weight_matching(J)
            score=sum(J[a][b]["weight"] for a,b in match)
            assert score<len(N)
    phases=[{(h,j):p for h in range(2) for j in range(m)} for p in range(3)]
    phases.append({(h,j):(h+j)%3 for h in range(2) for j in range(m)})
    distances=[]
    for state in phases:
        z=paint(H,state)
        given=z.copy()
        todo=blocked(H,B,z,words)
        if not delta:
            assert len(todo)==2*m and not todo.number_of_edges()
        while todo:
            q=min(todo)
            e=next(e for e in options[q] if all(z[f]!=c for v in H[e][:2] for f in adj[v]))
            z[e]=c
            check(H,z)
            now=blocked(H,B,z,words)
            assert set(now)<set(todo) and q not in now
            todo=now
        assert all(z[e]==given[e] for e in H if e not in B)
        lift(G,H,B,z,phi,words,repair=True)
        distances.append(sum(z[e]!=given[e] for e in B))
    z=paint(H,phases[0])
    paired=blocked(H,B,z,words)
    assert len(paired)==2*m and all(q[1]==r[1] for q,r in paired.edges)
    assert len(nx.max_weight_matching(paired,maxcardinality=True))==(m-1 if delta else 0)
    for h in (0,1):
        for j in range(0,m,2 if delta else 1):
            e=("ring",h,j,0,1)
            assert e in safe and z[e]!=4
            z[e]=4
    check(H,z)
    assert not blocked(H,B,z,words)
    actual=lift(G,H,B,z,phi,words,repair=True)
    start=paint(H,phases[0])
    cost=sum(actual[e]!=start[e] for e in B)
    assert cost==(m+1 if delta else 2*m)
    print("fixed straight",m,delta,centres,"greedy distances",distances,"exact all-zero cost",cost)


def forced_straight_changes(m):
    assert m%6==3
    G,H,B,phi,words,_=build(m,centres=False)
    targets={q:ids for q,(ids,path) in words.items() if q[0]=="Q" and q[-1]%3==0}
    slots={(h,j):i for ids in targets.values() for _,h,j,i in ids}
    assert len(slots)==2*m and len(targets)==2*m//3
    def replace_list(A0,e,T):
        x,y,_,r=A0[e]
        A0[e]=(x,y,T,r)
    for e in B:
        replace_list(G,e,F)
        replace_list(H,e,F)
    for ids,_ in words.values():
        for d in ids:
            _,h,j,i=d
            T=A if i==0 else U if i==4 else V if (i==3 and slots[h,j]==2) else F
            replace_list(H,d,T)
            for k in ("l","m","r","f","g"):
                replace_list(G,(k,h,j,i),T)
    assert set(L for x,y,L,r in H.values())=={F,A,U,V}
    check(G)
    check(H)
    alt={1:("31232","12311"),2:("23123","11231"),3:("32132","11321")}
    z={}
    for e in H:
        kind,h,j,*tail=e
        z[e]=int(alt[slots[h,j]][int(kind=="d")][tail[-1]])
    check(H,z)
    ins=incidence(H)
    assert set(targets)<=set(blocked(H,B,z,words))
    for ids in targets.values():
        for d in ids:
            assert z[d]==2 and H[d][2]==F
            for v in H[d][:2]:
                assert len(ins[v])==3 and all(e in B and H[e][2]==F for e in ins[v] if e!=d)
    ordinary={e:r for e,(x,y,T,r) in H.items()}
    check(H,ordinary)
    lift(G,H,B,ordinary,phi,words)
    print("frozen-straight obstruction",m,"forced changes >=",len(targets),"ordinary lift OK")


if __name__=="__main__":
    print("NetworkX",nx.__version__)
    for m in (3,5,17,51):
        run(m,False,True)
    run(7,True,True)
    run(7,True,False)
    for k,centres in ((5,False),(51,True)):
        for delta in (0,1):
            fixed_straights(k,delta,centres)
    for k in (3,21,51):
        forced_straight_changes(k)
    print("PASS")
~~~
