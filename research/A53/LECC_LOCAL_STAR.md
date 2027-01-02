# 每个顶点只见少量颜色就够了

2026-12-26 · 列表边染色猜想一般证明 · 本轮主对话 · 基线 `cdbd259` 及当日工作稿

**已证明的归约。** 对任意 $k\ge3$，只要解决每个顶点看到的列表并集至多 $\lfloor k^2/2\rfloor$ 色的实例，就解决全部可用普通 $k$ 色的无自环多重图。$k=3$ 时界为四。源图可以有平行边，全图颜色总数不受这个常数约束。这个等价命题已经在项目的 Lean 规格上通过检查。

**手证加强。** §§4–6 把共同避色进一步限制到已知可染、两端相距任意远且每条指定边在全部解中都固定的特殊情形。没有证明这类固定现象必然不存在。一般 LECC 和三正则特例均未解决。未独立外审，未作首创性判断。

| 接手项 | 本轮约定 |
|---|---|
| 目标 | 所有有限无自环多重图。普通见证与实际列表分开。按编号计边 |
| 已有 | 项目 `GeneralListEdgeColoringSpec.lean` 的规格等价。旧四口件与无紧奇割归约为手证 |
| 缺口 | 如何同时选出同一套静态列表中的匹配，使每条边被选一次 |
| 用途 | 去掉每点大并集情形。另给出只检验指定边可变性的等价问题 |
| 停止 | 固定其余边直接改色及仅凭端点远距均无法解除强制。要继续须有改变内部解的依据 |

**在线**　读完整套列表后才知道颜色是否局部唯一，随后才能选替代色并复制整张表。在线到色时无法这样预选。

**核定向**　下文用普通分解、逐点互异与有限归纳，不要求一般线图存在核完美定向。

**DP**　同名色在平行束的两端必须占用同一个位置。允许各相邻对扭转对应后，两端空出的名字不必相同。

## 1　局部上界及量词

记 $G$ 为带编号边的有限无自环多重图，$c$ 是一份普通正常 $k$ 边染色。每边的静态表 $L(e)$ 恰有 $k$ 个不同的全局色名。较长的表可以先取子表。设

$$
P_v=\bigcup_{e\ni v}L(e),\qquad b_k=\max\{k+1,\lfloor k^2/2\rfloor\}.
$$

记 $T_k$ 为所有上述输入均可列表边染色，$B_{k,b}$ 为加上每点 $|P_v|\le b$ 后的全称命题。这里允许普通色数小于 $k$。实际的列表解无需遵守所给普通染色。

**定理 1。** $T_k\Longleftrightarrow B_{k,b_k}$。因此项目的 `LECC.General.Target` 等价于对所有自然数 $k$ 证明 $B_{k,b_k}$。对 $k\ge3$ 有 $b_k=\lfloor k^2/2\rfloor$。$k=0,1,2$ 也在 Lean 归约的量词内。

### 单次替换

若 $|P_v|>b_k$，则 $v$ 处共有 $k d(v)\le k^2$ 个表项。若每色都至少出现两次，至少需要 $2|P_v|>k^2$ 个表项。故存在只在一条边 $e=vw$ 上出现的颜色 $x$，这里的唯一性只对 $v$ 而言。取 $y\in P_v\setminus L(e)$，记

$$
P=L(e),\qquad Q=(P\setminus\{x\})\cup\{y\}.
$$

删去这一个边身份，加入两个新点 $a,b$ 和以下各边。

| 边 | 数量 | 列表 | 普通色 |
|---|---:|---|---|
| $va$ | 1 | $Q$ | $c(e)$ |
| $ab$ | $k-1$ | 每条均为 $Q$ | 除 $c(e)$ 之外的每个普通色一次 |
| $bw$ | 1 | $P$ | $c(e)$ |

其余边原样保留。原来与 $e$ 平行的其他边不变。旧点的度数不变，新点的度数为 $k$，表中给出普通分解的延伸。若 $k=2$ 且局部见到四种颜色，平行束只含一条边，下文仍适用。若 $k\le1$ 则不会出现超界点。

**读回。** 取新图任意一份正常列表解，设 $bw$ 得色 $t$。在 $a$ 恰好用遍 $Q$。若 $t\in Q$，它不能在 $ab$ 上出现，只能在 $va$ 上出现。若 $t\notin Q$，因 $t\in P$，必有 $t=x$。原来 $v$ 的其他表均无 $x$。两种情形都能把 $t$ 直接给 $e$，其余旧边不改。$w$ 看到的颜色保持原样。这个推理在同一份实际解上成立。

**反向扩张。** 给定旧解，若 $e$ 用 $t\ne x$，令 $va,bw$ 都用 $t$，在平行束填 $Q\setminus\{t\}$。若 $t=x$，令 $bw$ 用 $x$。在 $v$ 处其余边至多占 $k-1$ 色，选未占的 $s\in Q$ 给 $va$，平行束用遍 $Q\setminus\{s\}$。由于 $x\notin Q$，在 $b$ 也合法。这一额外方向为手证。Lean 对全称归约只需要读回。

### 终止与加强

$w$ 的局部色集不变，$v$ 的局部色集准确变为 $P_v\setminus\{x\}$。新点 $a$ 见 $k$ 色，$b$ 见 $k+1$ 色。故每步让

$$
\sum_v \max\{0, |P_v|-b_k\}
$$

恰减一。迭代到零，从最后一份解倒序读回即可。反向全称蕴含只需限制输入。若只保留关联非空的点，步数至多 $2k|E(G)|$，因为最初的局部并集大小之和至多全部表项按端点计两遍。新图不引入原调色板以外的色名。

在 Lean 规格中顶点类型可无限，边类型有限。代码让有限集 $S$ 覆盖所有超界点与其可见颜色组成的对。每步从 $S$ 删去 $(v,x)$，把其余对的点嵌入新图，所得覆盖集严格变小。该证明无需对无限顶点类型求和。

**局部界还可按度数细分。** 手证中可把每点上界换为 $\max\{k,\lfloor k d(v)/2\rfloor\}$，限 $k\ge3$。超界时相同计数给唯一色，两个新点都是满度且 $k+1\le\lfloor k^2/2\rfloor$。例如次三度图的二度点可要求两张表完全相同。这一加强没有写进 Lean。

## 2　与原来的母图归约合用

先把连通的非正则输入取两份，在每个点的两个副本间按缺少的普通色逐一加边。新增边全给一张固定 $k$ 表。给两份复制同一旧解，每个点至少余下 $k-d(v)$ 个可用表色，足以补完各自的平行束。反向限制到一份即可。原本正则的连通分量直接保留。

再做定理 1 的替换，保留正则性、连通性和普通分解。最后对每条边套用项目旧稿《一般列表边染色可归约到没有非平凡紧奇割的图》§§2–4 的分层四口构造。每条原边所在线路和构件全部用该边的表，旧点局部色集不变，所有新点只见 $k$ 色。下文第五节也给出割证明所需细节。于是可同时要求无非平凡大小为 $k$ 的奇岸割与局部色数上界。三正则可以再要求简单且所有至多三边的非空割都孤立单点。

另一路可在定理 1 之后套用旧整图稿 §16 的高围长二口替换，因为该替换也只在同表内部新增点。**两种旧图类条件仍须分开使用。** 四口件本身有五圈。以两口带拉长边时，取一个旧点和一条相邻完整偶阶二口带就可能形成非平凡紧奇割。

## 3　边界检验和可用范围

1. **被换走的颜色在另一端仍然真实可用。** 取三条平行边，列表依次为 $123,145,245$，串写数字表示集合。第一条在左点的局部唯一色为 $3$，令 $Q=124$。旧解取 $3,1,2$，可令 $va=4,bw=3$，平行束取 $1,2$。读回必须看 $bw$。若把 $va$ 的颜色抄回，$4$ 不在原第一张表里。其余两条平行边的身份全程保留。
2. **恰在上界时未必有唯一色。** 三张表 $123,124,134$ 在一颗星上的重数为 $3,2,2,2$。这个例子阻止按同一计数把四改成三。若所有点都只见三色，连通含边图的所有三表相同，普通分解即可解决。现在未能跨越的正是允许第四色后的全称情形。
3. **局部四不等于全局四。** 在一条长路的第 $i$ 条边取 $\{i,i+1,i+2\}$，任意相邻两表的并大小为四，全图色数随长度增长。不能把全图恰有四种真色的算法直接用于定理 1。

三正则时若每点都见至多四种颜色，相邻边的两表必交至少两色，三张表也至少共有一色。若三表互异，则三张表各漏掉一个不同色，只共有一色。若恰两张表相同，则交集恰两色。每个顶点的这一个或两个共色可以随顶点变化。

<a id="rigid"></a>
## 4　进一步把共同避色压到逐边固定的情形

以下为手证，独立于定理 1 的 Lean 验收。固定 $k\ge3$ 和任意预先给定的整数 $R\ge2$。考虑满足下列全部条件的输入。

- $H$ 连通、无自环、$k$ 正则，有普通 $k$ 边分解。两岸都不止一点的奇岸割大于 $k$。当 $k=3$ 时还要求简单且所有大小至多三的非空割均孤立单点。
- $w,u,v$ 互异，指定 $e=uw,r=uv$。令 $Y=H-\{e,r\}$。在 $Y$ 中 $u,w$ 的距离至少 $R$。
- $Y$ 有静态 $k$ 列表，至少有一份正常列表解，且每点关联表并集大小至多 $b_k$。在 $u$ 的所有余边用同一张表，在 $w$ 的所有余边也用同一张表。两处的表允许不同。$k=3$ 时另要求两处都用相同的三表。

称接触 $u,w$ 的 $2k-3$ 条余边为指定臂。距离保证两组臂无重合。

**定理 2。** $T_k$ 等价于以下断言。对每个这样的输入，任给一份解 $\phi$，如果所有指定臂在 $\phi$ 中彼此异色，则存在另一份解 $\psi$ 和至少一条指定臂 $f$ 使 $\psi(f)\ne\phi(f)$。这里无须能从 $\phi$ 经单边重染到达 $\psi$。

**一向。** 如果断言失败，则在同一套列表的每份解中，每条指定臂都固定取其在 $\phi$ 中的颜色。记

$$
D=\bigcap_{\psi\text{ 为 }Y\text{ 的解}}
       \big(F_u(\psi)\cup F_w(\psi)\big)
$$

其中 $F_z$ 表示在点 $z$ 使用的颜色集。现在 $|D|=2k-3\ge k$。在 $H-r$ 给 $e$ 任取 $D$ 中 $k$ 色为表，必无解。普通 $k$ 色见证仍在，故 $T_k$ 失败。在每个满足前提的输入中，只要能证明任意一端至少一条指定臂可变，就已达到断言的要求。

**另一向的准备。** 假设 $T_k$ 失败，先找一个有解的图 $W$，其中某点 $p$ 度至多 $k-1$，有一条关联边在全部解中都必须用指定色 $c$。这个构造沿用项目原共同避色归约的极小子图步骤，细节如下。

从坏实例先正则化，取坏分量。按下节不留短边的分层构造，每条原边在每对层间用四口件，给整件统一的原表。删一份构件的一条辐条，仍无列表解，因为从未参加该件的另一层可完整读回。取删边图中按边包含极小的不可染子图 $Q$，忽略孤点。它连通，在连通正则母图中漏了边，因此有度数小于 $k$ 的点 $p$。任选 $p$ 处一条边 $h$，把其表一项换成全新色 $c$，其他表不改，得到 $W$。极小性给 $Q-h$ 一份解，用 $c$ 补 $h$ 即得 $W$ 的解。任何解不用 $c$ 都给出 $Q$ 的解，矛盾。普通 $k$ 色见证由限制得到。

### 如何给任意一条指定臂锁住颜色

设要从中心 $z$ 接一条用表 $P$ 的臂 $zt$，希望它在所有解中都用 $a\in P$。取 $k-1$ 份互不相交的 $W$，各自把 $c$ 改名为 $a$，其余内部色名全部移到 $P$ 之外。向新点 $t$ 接每份的 $p$，这 $k-1$ 条接线都给 $P$。由于每个 $p$ 都必须用 $a$，接线必须在 $t$ 取遍 $P\setminus\{a\}$。从而臂必取 $a$。这个局部要求可实现，只须先各取一份内部解，再任意分派刚才的 $k-1$ 色。没有其他内部色会挡住它们。

普通着色可以给 $zt$ 任意普通色，在 $t$ 把剩下的 $k-1$ 个普通色逐一给接线。每份的 $p$ 有缺色，逐份置换普通色使缺色对应接线。实际列表完全不随普通置换而变。

### 把全部指定臂放在同一张图中

建路径 $w,u,v$，边为 $e,r$。给 $u$ 加 $k-2$ 条指定臂，给 $w$ 加 $k-1$ 条。取互不相交的颜色集 $A,B$，大小分别为 $k-2,k-1$，令两侧的指定色依次取遍 $A,B$。每条臂用自己的新点 $t$ 和独立的 $k-1$ 份构件。$u,w$ 现在满度。以下同时给出一份完整的实际解。

- 若 $k=3$，两侧的臂表都取 $A\cup B$。取新色 $x$，给 $e$ 一张由 $A\cup B$ 换入 $x$ 的三表，让它用 $x$。给 $r$ 表 $A\cup B$，让它用 $B$ 中任一色。此时两中心局部最多见四色。
- 若 $k\ge4$，取两个新色 $x,s$。两侧的臂表分别为 $P_u=A\cup\{x,s\}$ 和 $P_w=B\cup\{x\}$。给 $e,r$ 均用表 $P_u$，实际依次用 $x,s$。在 $w$ 见到至多 $2k-1\le b_k$ 色，在 $u$ 只见 $k$ 色。

两条路径边先给不同普通色，再在 $u,w$ 分别补齐普通行，逐臂用上段的普通扩张。当前图连通，$v$ 是叶点。按第二节用两份正则化，所有补边用 $L(r)$，两份旧解完全相同就能补好。保留第一份的 $e,r$ 为指定边。删去它们以后仍有解，并且强制各臂的证据完全位于各自的构件内，仍逐条有效。

**压低其余各点的局部色数。** 对完整正则图使用第一节的单项替换。$u,w,v$ 处都没有超界，且在别的点作替换时，这三个点所见列表不变。因此 $e,r$ 从不被动到。即使某次替换了一条指定臂的远端，中心端保留原表，读回时使用的恰是中心端的实际色。全图的一份解可逐步扩张。删 $e,r$ 后的每份解也可逐步读回，因为被替换的那个顶点不在 $u,w,v$ 中，所需的唯一性仍成立。这个步骤既保留可解性，又保留全部臂的固定性。所得连通正则图记为 $J$。

## 5　保留两条短边的分层构造

本节把手证接回原无紧奇割母图，并保证距离。只想得到定理 1 的图类推论时可直接不指定短边。

### 同表传色

取 Petersen 图，外圈点 $a_i$ 相邻下标差一，内星点 $b_i$ 相邻下标差二，下标模五，每根 $a_i b_i$ 换成 $k-2$ 条平行辐条。这个闭图不能用 $k$ 个普通色分解。每个完美匹配投影后取奇数根辐条。恰三根时剩余两个下标不可能在两个五圈中都相邻。取五根的匹配没有圈边。只取第 $i$ 根时两条余四点路匹配唯一，外圈取 $(i+1,i+2),(i+3,i+4)$，内星取 $(i+2,i+4),(i+1,i+3)$。每条圈边恰在两种单辐条类型中出现，任意两种类型共用恰一条圈边。令五种类型的次数为 $n_i$，每对都应满足 $n_i+n_j=1$，任取三种即得整数矛盾。

删 $a_0,b_0$。两条线分别走 $a_1a_2a_3a_4$ 与 $b_2b_4b_1b_3$，每条线两端各有一个外口。内部与四个口边同用一张 $k$ 表。每色在八点各出现一次，故在四口出现偶数次。若一条线的两口异色，另一条线必取同一无序异色对，补回两点和剩下 $k-2$ 色的辐条就能染闭图。故沿每条线必传同色。

两线可以分别传任意两个表内色。先取包含它们的三个色，每束只留一条辐条。四口和 $a_2a_3,b_4b_1$ 用第一个色，其余八圈 $a_1,a_2,b_2,b_4,a_4,a_3,b_3,b_1,a_1$ 交替用另两色。若要改变第二线的口色，从该线一口沿目标两色交替路翻色。另一端必在本线，否则翻后违反必传同色。最后用其余 $k-3$ 色逐束补齐。这样扩张的两条线路没有任何色值耦合。

### 布线和距离

取 $k+2$ 层 $J$ 的旧顶点。每个原边身份各自有一组线路。普通边的所有层都参加该组。只对 $e,r$ 两组，让第一层各保留一条直边，其余 $k+1$ 层参加该组。这里“普通边”仅指未指定为 $e,r$ 的边。每组参与层的每一对都用一个四口件，各占一线。依同一个层对总序沿线串联，重复整个总序 $R$ 轮。每条线都从母边约定的起点通向终点。全部接线和内部边都用该母边的表。不同母边即使原来平行也各自新建全部内点。

每个新点有两条线路边和一束辐条，故度为 $k$。各层骨架连通，另有未指定的母边连接所有层，所以全图连通。$k=3$ 时辐条无重边，保留的两条直边构成路，故输出简单。普通分解和 $J$ 的一份完整解都能逐层复制并扩张。删第一层的 $e,r$ 后，任一实际解都能沿第一层的其余线路读回 $J-\{e,r\}$，因而目标臂的颜色仍逐条固定。可见色数未增加。

删边后，由 $u$ 的第一层副本到 $w$ 的第一层副本必须至少一次在同一母边的线路组内，从一类旧端走到另一类旧端。否则即使换层，所处的旧顶点名称也始终是 $u$。把每个组的起点副本标零，第 $j$ 轮所有内部点标 $j$，终点副本标 $R+1$。每层每轮都有构件，每条内部或连接边两端标号差至多一，换层辐条的标号差为零。故这次穿越至少 $R+1$ 步。只有第一层保留直边，且它们已经被删掉，其他层没有短路可走。

### 割计数

在完整母图中取任一大小至多 $k$ 的割，令 $t$ 是线路割边数，含直边，$d$ 是被切开的辐条束数。于是 $t+(k-2)d\le k$。至多 $k$ 层有线路边穿割，至少两层的整份线路骨架各自都在一岸。称这些层为清洁层。若两清洁层不同岸，则在某个未指定母边的共同构件中须断四束，代价 $4(k-2)>k$。故所有清洁层同岸，记对岸为 $S$。

任一非直线路都有一个内点在 $S$ 外。对非清洁层的线，选择同组一清洁层即可，因为只有第一层可能未参加，且至少有两清洁层。若线在共同构件内的四点全进 $S$，又须断四束。

设 $S$ 中的旧点集为 $T$。非直线路每个在 $T$ 的端点至少支付一条线路割边，同线两端都在 $T$ 时由线上的外点分开支付。直边按实际是否穿割计，故

$$
t\ \ge\ k|T|-2\,|\{\text{两端在 }T\text{ 中的直边}\}|.
$$

直边为森林，所以 $T$ 非空时右端至少 $(k-2)|T|+2$。若 $|T|\ge2$ 就超过 $k$。只剩一个旧点时，恰有 $t=k,d=0$，所有线路割边都在该旧点所在层。其他层均清洁，辐条束又均未切开，该层每个内部点都必须跟随另一层的清洁端点，故 $S$ 为单点。

若 $T$ 为空且 $d>0$，被 $S$ 碰到的每条线至少出两条割边。于是 $d=1,t=2$，只碰到一条线。它的每个 $S$ 内点都要断一束，因此也只含一个点。最后若 $T$ 为空且 $d=0$，则 $S$ 按束成对，故为偶数阶，母图有完美匹配所以另一岸也为偶数阶。$k=3$ 时若 $S$ 非空，至少碰到不同层的两条线，$t\ge4$，也被排除。

这证明了定理 2 的全部输入条件。由假设坏图构造出的违例可以大于原图，不得到任何小阶归纳权限。

## 6　实际剩下哪一步

**同一图、同一套表、同一份新解。** 在第四节的输入上，从一份指定臂两两异色的解出发，证明至少一条臂可以在另一份完整解中改变。该结论一旦成立，就不必对任意 $D$ 直接数上界。反过来，若交付逐臂固定的输入及全称不可变证书，直接给 $e$ 配坏表即可。

**为什么仅靠距离还不够。** 三正则时，设两端共用 $P$，原解的臂在 $u$ 用 $a$，在 $w$ 用 $b,c$。若 $u$ 的外邻点已占 $b,c$，单动这条臂没有出路。更一般地，设一条臂 $zt$ 在一份解中取 $a$。若所有解均固定，则对每个未在 $z$ 使用的表内色 $b$，在这份解的 $a,b$ 双色分量中，从 $z$ 走出的交替路必含一条不允许换色的边。否则整条路交换就改变了该臂。因为 $z$ 仅有 $a$ 而无 $b$，此处确是一条路。第一条挡路边可能在外邻点，远距没有保证。不同候选色的挡路边也不能当作可以同时改色的见证。固定外侧与仅靠距离两种推法暂停，仍缺控制这些内部阻挡的共同操作。

**边界复核。** 当 $k=3$ 时 $2k-3=k$，无需多出任何一种候选色。在 $H-r$ 补坏表时可以把 $e$ 改给 $P$，先前用过的额外色 $x$ 仅用于证明余图有解，不能保留在这张坏表中。若两臂在不同解中仅交换位置，集合 $D$ 可以不变，但逐边固定已经失败。故使用的是从任意坏图另造逐臂固定的输入的逆向构造，不能从某一张图上的 $|D|\ge k$ 直接宣称该图逐臂固定。

## 7　查新、来源与核验范围

2026-12-26 联网检索了 list edge coloring / colouring、list chromatic index、local palette、bounded palette、union separation、预染延拓、强制边、multipoles、girth 和 restricted edge connectivity。查看了 arXiv API 与 math.CO 月目录、Crossref、Palomar、GitHub 仓库和 Lean 原始声明。DataCite 重试超时，部分 Crossref 请求限流。未查到覆盖这里全部量词的公开通解，检索不穷尽。

- [综述猜想 8.4](https://arxiv.org/html/2606.31702v1#S8.SS2) 与 [Jafari v2](https://arxiv.org/abs/2608.22895v2) 用于对照一般问题和具体完全图族。后者为预印本主张。
- [Palomar 检索](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)、[Tanaka 固定版源码](https://raw.githubusercontent.com/truth-mines/online-list-edge-colouring-counterexample/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean) 及 [McDonald](https://arxiv.org/abs/1508.01820)、[Bernshteyn–Kostochka](https://arxiv.org/abs/1705.04883) 用于划清在线、核定向和 DP 条件。未重编译外部仓库。
- [公开 LECC 题面](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean) 仍有占位。[R3 源码](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/wpc-list-edge-colouring-conjecture.R3.lean) 的 H2 要求色支持分量满足指定条件。其 “no unsupported list entries” 只要一条邻边共享此色。本轮利用该色可以在另一端出现、但在选定这一端只出现一次的区别。
- [Bonamy–Kang](https://arxiv.org/abs/1507.03495v2) 限制全局色盘。[局部列表稿](https://arxiv.org/abs/2307.12094v3) 需要在每点有足够多公共色。本轮只限每点的并集。另核对 [Osawa 等](https://arxiv.org/abs/1609.00109) 给定两解间的单边重配置问题，其路径条件没有用于定理 2。
- [Fiol–Vilaltella 的多极子奇偶引理](https://arxiv.org/html/1308.0480) 与 [Petersen 加匹配的引理 1.1](https://arxiv.org/html/2305.08619v1) 提供背景。第五节给出本构造所需直接证明。
- 项目先前的三正则联合极小论证在 `A53/P0_FIRST_OBSTRUCTION.md` §7.15，只对完整图先达到极小的分支排除局部唯一色。本轮不借这项极小性，换表允许产生新的局部唯一色，直接降低超界点的颜色数。构造继承 `A53/LECC_TIGHT_CUT_REDUCTION.md`、`LECC_SUPERVISION_2026-12-26.md` 第二节及旧强制色思路。未把它们重复计为新增结论。

**Lean 4.35.0 核查。** 本机 mathlib 提交 `56a005855ea17e0b0958f73ec801ae140b0a1679`。从新建目录重编译原规格与新模块，退出码均为零。`cubic` 与 `target_iff_local` 的公理输出均为 `[propext, Classical.choice, Quot.sound]`。新文件没有占位证明或额外公理。`AtDegree` 的参数是给定普通 $k$ 色见证，`Bounded` 只增设每点上界，`target_iff_local` 直接引用旧规格中的 `Target`。`cubic` 覆盖普通三边可染的所有无自环多重图，未断言 `Bounded 3 4` 已成立。

第一节的逆向扩张、按点度加强、第二节合用和第四至六节均是手证，未由该 Lean 文件核查。未重跑有限图搜索。手稿未获独立审阅。

## 附录　可单独复核的源文件

下面是两个完整的 Lean 源文件。按两个小标题分别保存即可。原规格与新证明共同构成检查输入。本机复现可从项目根目录在单独的 PowerShell 进程运行以下命令，机器路径按实际安装调整。将文件从本稿提取到其他目录时，把 `$src` 设为那个目录即可。

```powershell
$ErrorActionPreference = 'Stop'
$src = (Resolve-Path -LiteralPath '.\audit').Path
$out = New-Item -ItemType Directory -Path (Join-Path $env:TEMP ([guid]::NewGuid().ToString('N')))
# Activate the local toolchain before running these commands.
$env:LEAN_PATH = $out.FullName
Set-Location -LiteralPath '<mathlib>'
foreach ($name in 'GeneralListEdgeColoringSpec','LocalStar') {
  lake env lean -R "$src" -o "$out\$name.olean" "$src\$name.lean"
  if ($LASTEXITCODE -ne 0) { throw "Lean failed for $name" }
}
```

本机核对的两个关键输出如下。

```text
'LECC.LocalStar.cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.LocalStar.target_iff_local' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### GeneralListEdgeColoringSpec.lean

```lean
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.Lattice.Nat

/-!
# Acceptance statement for offline list edge colouring

Each element of the finite edge type is a separate edge. Its unordered
endpoints do not identify parallel edges. Colours are natural numbers, which
can encode the finite union of all lists. This file specifies the conjecture
and checks two equivalent formulations. It does not prove the conjecture.

The chromatic-index formulation follows the public statement
OMA.S_wpc_list_edge_colouring_conjecture.main.
-/

namespace LECC.General

def Adj {V E : Type} (ends : E → Sym2 V) (e f : E) : Prop :=
  e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f

def Proper {V E : Type} (ends : E → Sym2 V) (c : E → ℕ) : Prop :=
  ∀ e f, Adj ends e f → c e ≠ c f

noncomputable def chromaticIndex {V E : Type} (ends : E → Sym2 V) : ℕ :=
  sInf {k : ℕ | ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < k}

/-- The full target with optimal ordinary edge chromatic index. -/
def Target : Prop :=
  ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = chromaticIndex ends) →
    ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e ∈ L e

/-- The same target with a supplied ordinary \(k\)-edge colouring. -/
def TargetWithWitness : Prop :=
  ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
    ∀ k : ℕ, (∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < k) →
    ∀ L : E → Finset ℕ, (∀ e, k ≤ (L e).card) →
    ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e ∈ L e

private theorem optimalWitness {V E : Type} [Fintype E] (ends : E → Sym2 V) :
    ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < chromaticIndex ends := by
  classical
  have h : {k : ℕ | ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < k}.Nonempty := by
    let ix := Fintype.equivFin E
    refine ⟨Fintype.card E, fun e => (ix e).val, ?_, fun e => (ix e).isLt⟩
    intro e f hef hEq
    exact hef.1 (ix.injective (Fin.ext hEq))
  exact Nat.sInf_mem h

theorem target_iff_targetWithWitness : Target ↔ TargetWithWitness := by
  classical
  constructor
  · intro proveOptimal V E _ ends noLoops k ordinary L large
    have hχ : chromaticIndex ends ≤ k := Nat.sInf_le ordinary
    have subsets : ∀ e, ∃ a : Finset ℕ, a ⊆ L e ∧ a.card = chromaticIndex ends :=
      fun e => Finset.exists_subset_card_eq (hχ.trans (large e))
    choose S hsub hcard using subsets
    obtain ⟨c, proper, inS⟩ := proveOptimal V E ends noLoops S hcard
    exact ⟨c, proper, fun e => hsub e (inS e)⟩
  · intro proveFromWitness V E _ ends noLoops L sizes
    exact proveFromWitness V E ends noLoops (chromaticIndex ends) (optimalWitness ends) L
      (fun e => (sizes e).ge)

#print axioms target_iff_targetWithWitness

end LECC.General
```

### LocalStar.lean

```lean
import GeneralListEdgeColoringSpec
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
open Finset
open scoped Classical
open LECC.General
namespace LECC.LocalStar

/- This reduction does not prove the bounded local palette assertion. -/
noncomputable section

variable {V E : Type} [Fintype E] {k : ℕ}

def pal (g : E → Sym2 V) (L : E → Finset ℕ) (v : V) : Finset ℕ :=
  (univ.filter fun e => v ∈ g e).biUnion L

theorem memPal {g : E → Sym2 V} {L : E → Finset ℕ} {v : V} {x : ℕ} :
    x ∈ pal g L v ↔ ∃ e, v ∈ g e ∧ x ∈ L e := by
  simp [pal]

def AtDegree (k : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype E] (g : E → Sym2 V), (∀ e, ¬ (g e).IsDiag) →
    ∀ c : E → ℕ, Proper g c → (∀ e, c e < k) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = k) →
    ∃ f : E → ℕ, Proper g f ∧ ∀ e, f e ∈ L e

def Bounded (k b : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype E] (g : E → Sym2 V), (∀ e, ¬ (g e).IsDiag) →
    ∀ c : E → ℕ, Proper g c → (∀ e, c e < k) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = k) →
    (∀ v, (pal g L v).card ≤ b) →
    ∃ f : E → ℕ, Proper g f ∧ ∀ e, f e ∈ L e

/-- Two different occurrences for every colour would occupy too many
ordinary edge colour / list position pairs. -/
theorem single {g : E → Sym2 V} {c : E → ℕ} {L : E → Finset ℕ}
    (hc : Proper g c) (ck : ∀ e, c e < k) (lk : ∀ e, (L e).card = k)
    (v : V) (h : k*k/2 < (pal g L v).card) :
    ∃ x ∈ pal g L v, ∃ e, v ∈ g e ∧ x ∈ L e ∧
        ∀ j, v ∈ g j → x ∈ L j → j = e := by
  by_contra no
  have twice : ∀ x : ↥(pal g L v), ∃ d : Bool → E, Function.Injective d ∧
      ∀ i, v ∈ g (d i) ∧ x.val ∈ L (d i) := by
    intro x
    obtain ⟨e, ve, xe⟩ := memPal.mp x.property
    have ex : ∃ j, v ∈ g j ∧ x.val ∈ L j ∧ j ≠ e := by
      by_contra bad
      exact no ⟨x, x.property, e, ve, xe, fun j vj xj =>
        by_contra fun ne => bad ⟨j,vj,xj,ne⟩⟩
    obtain ⟨j,vj,xj,ne⟩ := ex
    refine ⟨fun b => if b then j else e, ?_, ?_⟩
    · intro a b
      cases a <;> cases b <;> simp [ne, Ne.symm ne]
    · intro a
      cases a
      · exact ⟨ve,xe⟩
      · exact ⟨vj,xj⟩
  choose d inj occ using twice
  let r (e : E) : ↥(L e) ≃ Fin k :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (lk e))
  let p (t : ↥(pal g L v) × Bool) : Fin k × Fin k :=
    (⟨c (d t.1 t.2), ck _⟩, r (d t.1 t.2) ⟨t.1.val, (occ t.1 t.2).2⟩)
  have ip : Function.Injective p := by
    rintro ⟨x,i⟩ ⟨y,j⟩ eq
    have ce : c (d x i) = c (d y j) := congrArg (fun z => z.1.val) eq
    have de : d x i = d y j := by
      by_contra ne
      exact hc _ _ ⟨ne,v,(occ x i).1,(occ y j).1⟩ ce
    have ri := congrArg Prod.snd eq
    change r (d x i) ⟨x.val, (occ x i).2⟩ = r (d y j) ⟨y.val, (occ y j).2⟩ at ri
    have val : ∀ (a b : E) (hx : x.val ∈ L a) (hy : y.val ∈ L b),
        a = b → r a ⟨x.val,hx⟩ = r b ⟨y.val,hy⟩ → x = y := by
      rintro a b hx hy rfl he
      exact Subtype.ext (congrArg (fun z : ↥(L a) => z.val) ((r a).injective he))
    have xy := val _ _ _ _ de ri
    subst y
    exact Prod.ext rfl (inj x de)
  have size := Fintype.card_le_of_injective p ip
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_bool] at size
  omega

/-- The fresh end of the chain uses the new list. The ordinary colours
other than the colour of the original edge index the parallel edges. -/
def wire {A : Type} (g : E → Sym2 V) (e : E) (v w : V) :
    E ⊕ Option A → Sym2 (V ⊕ Bool)
  | .inl j => if j = e then s(.inr true, .inl w) else (g j).map Sum.inl
  | .inr none => s(.inl v, .inr false)
  | .inr (some _) => s(.inr false, .inr true)

def tables {A : Type} (L : E → Finset ℕ) (Q : Finset ℕ) :
    E ⊕ Option A → Finset ℕ
  | .inl j => L j
  | .inr _ => Q

variable {A : Type} {g : E → Sym2 V} {e : E} {v w : V} {L : E → Finset ℕ}

omit [Fintype E] in
theorem old (j : E) (u : V) :
    Sum.inl u ∈ wire (A := A) g e v w (.inl j) ↔
    (if j = e then u = w else u ∈ g j) := by
  by_cases h : j = e
  · simp [wire,h,Sym2.mem_iff]
  · simp only [wire, ite_eq_right h]
    generalize g j = z
    induction z using Sym2.inductionOn
    simp [Sym2.mem_iff]

omit [Fintype E] in
theorem new (j : E) (b : Bool) :
    Sum.inr b ∈ wire (A := A) g e v w (.inl j) ↔ j = e ∧ b = true := by
  by_cases h : j = e
  · simp [wire,h,Sym2.mem_iff]
  · simp only [wire, h, false_and]
    generalize g j = z
    induction z using Sym2.inductionOn
    simp [Sym2.mem_iff]

omit [Fintype E] in
theorem loops (hg : ∀ j, ¬(g j).IsDiag) :
    ∀ j, ¬(wire (A := A) g e v w j).IsDiag := by
  rintro (j | _ | a)
  · by_cases h : j = e
    · simp [wire,h,Sym2.mk_isDiag_iff]
    · simp only [wire, ite_eq_right h]
      have hj := hg j
      generalize g j = z at *
      induction z using Sym2.inductionOn
      simp [Sym2.mk_isDiag_iff] at *
      assumption
  · simp [wire,Sym2.mk_isDiag_iff]
  · simp [wire,Sym2.mk_isDiag_iff]

private abbrev sumFin (E A : Type) [Fintype E] [Fintype A] : Fintype (E ⊕ A) :=
  ⟨(univ.image Sum.inl) ∪ (univ.image Sum.inr), by
    rintro (x | y)
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ x))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ y))⟩

local instance (priority := low) {X Y : Type} [Fintype X] [Fintype Y] : Fintype (X ⊕ Y) :=
  sumFin X Y

omit [Fintype E] in
theorem ordinary {c : E → ℕ} (hc : Proper g c) (ck : ∀ j, c j < k)
    (ge : g e = s(v,w)) (vw : v ≠ w) :
    let I := (range k).erase (c e)
    ∃ d, Proper (wire (A := ↥I) g e v w) d ∧ ∀ j, d j < k := by
  let I := (range k).erase (c e)
  let b : Option ↥I → ℕ
    | none => c e
    | some a => a.val
  have diff (a : ↥I) : a.val ≠ c e := (mem_erase.mp a.property).1
  have ib : Function.Injective b := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact (diff j h.symm).elim
    · exact (diff i h).elim
    · exact congrArg some (Subtype.ext h)
  let d : E ⊕ Option ↥I → ℕ := Sum.elim c b
  have left (i : E) (u : V) (hu : Sum.inl u ∈ wire (A := ↥I) g e v w (.inl i)) :
      u ∈ g i := by
    rw [old] at hu
    split at hu
    · subst i
      rw [ge, Sym2.mem_iff]
      exact Or.inr hu
    · exact hu
  have cross (i : E) (j : Option ↥I) (z : V ⊕ Bool)
      (hi : z ∈ wire (A := ↥I) g e v w (.inl i))
      (hj : z ∈ wire (A := ↥I) g e v w (.inr j)) : c i ≠ b j := by
    cases z with
    | inl u =>
      cases j with
      | some a => simp [wire,Sym2.mem_iff] at hj
      | none =>
        simp [wire,Sym2.mem_iff] at hj
        subst u
        have ne : i ≠ e := by
          intro eq
          subst i
          simp [old] at hi
          exact vw hi
        exact hc i e ⟨ne,v,left i v hi,by rw [ge]; exact Sym2.mem_mk_left v w⟩
    | inr u =>
      obtain ⟨rfl,rfl⟩ := (new _ _).mp hi
      cases j with
      | none => simp [wire,Sym2.mem_iff] at hj
      | some a => exact (diff a).symm
  refine ⟨d, ?_, ?_⟩
  · rintro (i | i) (j | j) ⟨ne, z, hi, hj⟩
    · cases z with
      | inl u => exact hc _ _ ⟨fun eq => ne (congrArg Sum.inl eq),u,left _ _ hi,left _ _ hj⟩
      | inr u => exact (ne (congrArg Sum.inl (((new _ _).mp hi).1.trans ((new _ _).mp hj).1.symm))).elim
    · exact cross _ _ _ hi hj
    · exact (cross _ _ _ hj hi).symm
    · exact fun eq => ne (congrArg Sum.inr (ib eq))
  · rintro (i | _ | a)
    · exact ck i
    · exact ck e
    · exact mem_range.mp (mem_erase.mp a.property).2

/- At the new left vertex the k different colours cover Q.
The k-1 parallel edges rule out all but one of these at the right. -/
omit [Fintype E] in
theorem transmit [Fintype A] {Q : Finset ℕ} (count : Q.card = Fintype.card A + 1)
    {f : E ⊕ Option A → ℕ} (ok : Proper (wire g e v w) f)
    (ins : ∀ j, f j ∈ tables L Q j) (hq : f (.inl e) ∈ Q) :
    f (.inl e) = f (.inr none) := by
  let b (a : Option A) := f (.inr a)
  have hit (a : Option A) : Sum.inr false ∈ wire (A := A) g e v w (.inr a) := by
    cases a <;> simp [wire,Sym2.mem_iff]
  have ib : Function.Injective b := by
    intro i j eq
    by_contra ne
    exact ok _ _ ⟨by simpa using ne,_,hit i,hit j⟩ eq
  have allQ : univ.image b = Q := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact ins (.inr a)
    · rw [card_image_of_injective _ ib,card_univ,Fintype.card_option,count]
  obtain ⟨a,_,he⟩ := mem_image.mp (allQ.symm ▸ hq : f (.inl e) ∈ univ.image b)
  cases a with
  | none => exact he.symm
  | some i =>
    exact (ok (.inr (some i)) (.inl e)
      ⟨by simp,.inr true,by simp [wire,Sym2.mem_iff],by simp [wire,Sym2.mem_iff]⟩ he).elim

omit [Fintype E] in
theorem readback [Fintype A] {Q : Finset ℕ} {x : ℕ}
    (ge : g e = s(v,w)) (only : ∀ j, v ∈ g j → x ∈ L j → j = e)
    (keep : (L e).erase x ⊆ Q) (count : Q.card = Fintype.card A + 1)
    {f : E ⊕ Option A → ℕ} (ok : Proper (wire g e v w) f)
    (ins : ∀ j, f j ∈ tables L Q j) :
    ∃ a, Proper g a ∧ ∀ j, a j ∈ L j := by
  have one (j : E) (ne : j ≠ e) (u : V) (he : u ∈ g e) (hj : u ∈ g j) :
      f (.inl e) ≠ f (.inl j) := by
    rw [ge,Sym2.mem_iff] at he
    have hj' : Sum.inl u ∈ wire (A := A) g e v w (.inl j) := by simpa [old,ne]
    rcases he with rfl | rfl
    · intro eq
      by_cases hx : f (.inl e) = x
      · exact ne (only j hj (by rw [← hx,eq]; exact ins (.inl j)))
      have forced := transmit count ok ins (keep (mem_erase.mpr ⟨hx,ins (.inl e)⟩))
      exact ok (.inr none) (.inl j) ⟨by simp,_,by simp [wire,Sym2.mem_iff],hj'⟩
        (forced.symm.trans eq)
    · exact ok _ _ ⟨by simp [ne.symm],_,by simp [old],hj'⟩
  refine ⟨fun j => f (.inl j),?_,fun j => ins (.inl j)⟩
  rintro i j ⟨ne,u,hi,hj⟩
  by_cases ie : i = e
  · subst i
    exact one j ne.symm u hi hj
  by_cases je : j = e
  · subst j
    exact (one i ne u hj hi).symm
  exact ok _ _ ⟨by simp [ne],.inl u,by simpa [old,ie],by simpa [old,je]⟩

/-- A finite set covering every incidence (vertex, colour) at stars
above budget, even if the ambient vertex type is infinite. -/
def Covers (g : E → Sym2 V) (L : E → Finset ℕ) (b : ℕ) (S : Finset (V × ℕ)) : Prop :=
  ∀ u, b < (pal g L u).card → ∀ z ∈ pal g L u, (u,z) ∈ S

theorem start (g : E → Sym2 V) (L : E → Finset ℕ) (b : ℕ) :
    ∃ S, Covers g L b S := by
  have split : ∀ j, ∃ u w, g j = s(u,w) := by
    intro j
    generalize g j = t
    induction t using Sym2.inductionOn
    exact ⟨_,_,rfl⟩
  choose l r hr using split
  refine ⟨univ.biUnion (fun j => ({l j, r j} : Finset V) ×ˢ L j), ?_⟩
  intro u _ z hz
  obtain ⟨j,hj,lj⟩ := memPal.mp hz
  rw [hr,Sym2.mem_iff] at hj
  exact mem_biUnion.mpr ⟨j,mem_univ _,mem_product.mpr ⟨by simpa using hj, lj⟩⟩

theorem decrease [Fintype A] {b x y : ℕ} {S : Finset (V × ℕ)}
    (cov : Covers g L b S) (large : b < (pal g L v).card)
    (ge : g e = s(v,w)) (vw : v ≠ w)
    (xe : x ∈ L e) (only : ∀ j, v ∈ g j → x ∈ L j → j = e)
    (yp : y ∈ pal g L v) (yn : y ∉ L e)
    (small : (L e).card + 1 ≤ b) :
    ∃ S', Covers (wire (A := A) g e v w) (tables L (insert y ((L e).erase x))) b S' ∧
      S'.card < S.card := by
  let Q := insert y ((L e).erase x)
  let G := wire (A := A) g e v w
  let M := tables (A := A) L Q
  have hv : v ∈ g e := by rw [ge]; exact Sym2.mem_mk_left _ _
  have xy : y ≠ x := fun h => yn (h.symm ▸ xe)
  have bd (a : Bool) : pal G M (.inr a) ⊆ insert y (L e) := by
    intro z hz
    obtain ⟨j,hj,lj⟩ := memPal.mp hz
    cases j with
    | inl j =>
      have je : j = e := ((new _ _).mp hj).1
      subst j
      exact mem_insert_of_mem (show z ∈ L e from lj)
    | inr i =>
      change z ∈ Q at lj
      rcases mem_insert.mp lj with rfl | h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_erase.mp h).2
  have stay (u : V) (z : ℕ) (hz : z ∈ pal G M (.inl u)) :
      z ∈ pal g L u ∧ (u,z) ≠ (v,x) := by
    obtain ⟨j,hj,lj⟩ := memPal.mp hz
    cases j with
    | inl j =>
      have hi := (old _ _).mp hj
      change z ∈ L j at lj
      split at hi
      · subst j
        subst u
        exact ⟨memPal.mpr ⟨e,by rw [ge]; exact Sym2.mem_mk_right _ _,lj⟩,
          fun eq => vw (congrArg Prod.fst eq).symm⟩
      · rename_i ne
        refine ⟨memPal.mpr ⟨j,hi,lj⟩,?_⟩
        intro eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ne (only j hi lj)
    | inr i =>
      cases i with
      | some a => simp [G,wire,Sym2.mem_iff] at hj
      | none =>
        simp [G,wire,Sym2.mem_iff] at hj
        subst u
        change z ∈ Q at lj
        rcases mem_insert.mp lj with eq | h
        · subst z
          exact ⟨yp,fun eq => xy (congrArg Prod.snd eq)⟩
        · obtain ⟨ne,ze⟩ := mem_erase.mp h
          exact ⟨memPal.mpr ⟨e,hv,ze⟩,fun eq => ne (congrArg Prod.snd eq)⟩
  let lift (p : V × ℕ) : (V ⊕ Bool) × ℕ := (.inl p.1, p.2)
  refine ⟨(S.erase (v,x)).image lift,?_,?_⟩
  · rintro (u | a) h z hz
    · have sub : pal G M (.inl u) ⊆ pal g L u := fun _ hp => (stay u _ hp).1
      have big := lt_of_lt_of_le h (card_le_card sub)
      have hs := stay u z hz
      exact mem_image.mpr ⟨(u,z),mem_erase.mpr ⟨hs.2,cov u big z hs.1⟩,rfl⟩
    · exact (Nat.not_le_of_gt h (((card_le_card (bd a)).trans
        (card_insert_le y (L e))).trans small)).elim
  · have hmem := cov v large x (memPal.mpr ⟨e,hv,xe⟩)
    exact lt_of_le_of_lt card_image_le (card_erase_lt_of_mem hmem)

theorem reduce_bound {b : ℕ} (bk : k+1 ≤ b) (bt : k*k/2 ≤ b) (target : Bounded k b) :
    AtDegree k := by
  suffices aux : ∀ n : ℕ, ∀ (V E : Type) [Fintype E] (g : E → Sym2 V),
      (∀ e, ¬ (g e).IsDiag) → ∀ c : E → ℕ, Proper g c → (∀ e, c e < k) →
      ∀ L : E → Finset ℕ, (∀ e, (L e).card = k) →
      ∀ S, Covers g L b S → S.card ≤ n → ∃ a, Proper g a ∧ ∀ j, a j ∈ L j by
    intro V E inst g hg c hc ck L lk
    obtain ⟨S,hS⟩ := start g L b
    exact aux _ V E g hg c hc ck L lk S hS le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E inst g hg c hc ck L lk S cov sn
    by_cases h : ∀ v, (pal g L v).card ≤ b
    · exact target V E g hg c hc ck L lk h
    obtain ⟨v,hv⟩ := not_forall.mp h
    have large := Nat.lt_of_not_ge hv
    obtain ⟨x,_,e,ve,xe,only⟩ := single hc ck lk v (lt_of_le_of_lt bt large)
    let w := Sym2.Mem.other ve
    have ge : g e = s(v,w) := (Sym2.other_spec ve).symm
    have vw : v ≠ w := fun eq => hg e (by rw [ge,Sym2.mk_isDiag_iff]; exact eq)
    obtain ⟨y,yp,yn⟩ := exists_mem_notMem_of_card_lt_card
      (show (L e).card < (pal g L v).card by rw [lk]; omega)
    let Q := insert y ((L e).erase x)
    let I := (range k).erase (c e)
    have qk : Q.card = k := by
      have hy : y ∉ (L e).erase x := fun H => yn (mem_erase.mp H).2
      exact (card_insert_of_notMem hy).trans ((card_erase_add_one xe).trans (lk e))
    have cnt : Q.card = Fintype.card ↥I + 1 := by
      rw [Fintype.card_coe, qk]
      exact ((card_erase_add_one (mem_range.mpr (ck e))).trans (card_range k)).symm
    obtain ⟨d,pd,dk⟩ := ordinary hc ck ge vw
    obtain ⟨T,ct,ts⟩ := decrease (A := ↥I) cov large ge vw xe only yp yn
      (by rw [lk]; exact bk)
    have tk : ∀ j, (tables (A := ↥I) L Q j).card = k := by
      rintro (j | i)
      · exact lk j
      · exact qk
    obtain ⟨f,pf,ff⟩ := ih _ (lt_of_lt_of_le ts sn) _ _ _ (loops hg) d pd dk _ tk T ct le_rfl
    exact readback ge only (subset_insert _ _) cnt pf ff

def cap (k : ℕ) := max (k+1) (k*k/2)

theorem degree_iff (k : ℕ) : AtDegree k ↔ Bounded k (cap k) :=
  ⟨fun h V E _ g hg c hc ck L lk _ => h V E g hg c hc ck L lk,
   reduce_bound (le_max_left _ _) (le_max_right _ _)⟩

theorem cubic : AtDegree 3 ↔ Bounded 3 4 := degree_iff 3

theorem target_iff_local : Target ↔ ∀ k, Bounded k (cap k) := by
  rw [target_iff_targetWithWitness]
  constructor
  · intro h k V E inst g hg c hc ck L lk _
    exact h V E g hg k ⟨c,hc,ck⟩ L (fun j => (lk j).ge)
  · rintro h V E inst g hg k ⟨c,hc,ck⟩ L big
    choose S sub eq using fun e => exists_subset_card_eq (big e)
    obtain ⟨a,ha,sa⟩ := (degree_iff k).mpr (h k) V E g hg c hc ck S eq
    exact ⟨a,ha,fun j => sub j (sa j)⟩

#print axioms cubic
#print axioms target_iff_local
end
end LECC.LocalStar
```
