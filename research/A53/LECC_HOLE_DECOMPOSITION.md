# 普通边染色分解能否排除所有圈同时受阻？

2026-12-26 · A 组空边传播原任务 · 基线 `ece51de` · 内部证明稿

**单个起点不能保证。** §2 给出一张有普通三色分解的 13 点图。空边从缺度点旁出发，其可达区域 $H$ 的每条边都接触受阻点。即使允许在 $H$ 内全部重染，保持外边不动也无解。整图有另一份解。§3 还给出同一套异表下每个缺度点的每条关联边都能选到这种起点的例子。

**加上反例的极小性，普通分解有用。** §4 证明，在下文明确选取的最小三列表坏图中，若 $H$ 内所有边同表，则至少有三个顶点接触 $H$ 外的边。这里包括端点都在 $H$、边本身不在 $H$ 的情况。这排除了 §2 的封锁机制直接出现在该极小对象中。未排除异表区域，也未排除三个或更多接触点。

| 定位 | 本轮范围 |
|---|---|
| 目标 | 判断给定普通分解能否迫使一份删边解的 $H-S$ 有圈，并保留真实坏图的全称量词 |
| 已有 | [空边传播 §§1–6](LECC_HOLE_PROPAGATION.md) 的缺度归约、每端可出发、无受阻圈补回及三度点下界 |
| 缺口 | 同一可达分量内固定的边，在另一份删边解中可能改变 |
| 用途 | 否定仅凭普通分解和一个起点推出有圈，利用普通分解缩小假想反例的同表区域范围 |
| 停止 | 不把一次可达分量中的失败外推到全部删边解。无待跑枚举，未闭合三列表或一般 LECC |

**在线**　只有预先读完整套表，才能选择同表部分、保存外侧解并在内部重新指定全部颜色。

**核定向**　普通分解限制到子图后只提供各点缺少的行及它们的关系。没有使用线图的核完美定向。

**DP**　同一真色在两个边端记作同一项。双色交替、逐色奇偶计数和跨边传递都用到这一点，扭转对应时不成立。

## 1　两种不同的断言

令 $G$ 为简单图，$L$ 为逐边静态 $k$ 表，$\pi$ 是给定的普通正常 $k$ 边染色。行指 $\pi$ 的色类。只空一条边 $i$ 的正常列表染色称为一个状态。若邻边 $j$ 的颜色在 $L(i)$ 中，且仅在 $i$ 的已染邻边中出现一次，就能移给 $i$，擦去 $j$。若有表色在相邻边上一次也没出现，则可直接补回。

固定一个起点，只用上述移动，所有可能的空边及其端点组成 $H$。$H$ 外边保持起始色。记其中在 $v$ 出现的颜色为 $C_v$。沿用原稿的精确定义，对空边 $i=vw$ 记

$$
B_\sigma(v,i)=\{\sigma(j): j\in E(H),\ j\ni v,\ j\ne i,\ j\text{ 不能向 }i\text{ 供色}\},
\qquad D(v,i)=(L(i)\cap C_w)\setminus C_v .
$$

若存在可达状态和入口使 $|B_\sigma(v,i)|\ge 2$ 或 $B_\sigma(v,i)\not\subseteq D(v,i)$，就把 $v$ 放入 $S$。$S$ 对整个可达分量取并，未要求同一个状态同时见证所有标记。所谓所有圈被封锁，严格指 $H-S$ 无圈。受阻点仍可能允许某些方向的移动。

- **已否定的加强。** 给普通分解和缺度点旁的一份删边解，若可达状态均不能直接补，则 $H-S$ 必有圈。即使进一步要求简单、无三角形、最小度二、每点至多见四种色名，三列表时也不成立。
- **仍待证明的全称问题。** 若整图确实无列表解，且每次删边都有解，能否选出一个起点得到无受阻的圈，或者用别的方法重染而补回？前一份稿子的定理会把这样的圈转成矛盾。下面的可染例没有满足整图无解的前提。

普通分解有一个直接用途。若 $H$ 是同表 $P$，令 $M_v$ 为在 $H$ 中没经过 $v$ 的普通行。只要有一个双射 $\lambda:P\to[k]$ 使每个 $c\in C_v\cap P$ 都满足 $\lambda(c)\in M_v$，把第 $\lambda(c)$ 行的内部边全部染成 $c$ 就完成了。等价地，给每个 $c$ 取允许行集 $\bigcap_{v:c\in C_v} M_v$，空交为全部行，应用 Hall 定理。这只刻画了对这一份普通分解统一换名的办法。

## 2　一个有普通分解的封锁实例

**图与两份着色。** 顶点为 $0,\ldots,12$，下表每列位置一一对应，$58$ 表示 $\{5,8\}$，括号用于两位数顶点。每条边的表均为 $123=\{1,2,3\}$。第二列的十二边组成 $H$，第三列六边在所有可达状态中都不动。

| 项目 | 内部十二边 | 外部六边 |
|---|---|---|
| 顺序 | $16,02,34,05,47,12,36,15,67,04,58,78$ | $(2,9),(3,10),(9,11),(11,10),(9,12),(12,10)$ |
| 起点 | $1,1,1,2,2,2,2,3,3,3,\square,1$ | $3,3,1,2,2,1$ |
| 完整普通分解，也是一份列表解 | $1,1,2,2,1,2,3,3,2,3,1,3$ | $3,1,1,2,2,3$ |

逐点核对可见图连通、简单、无三角形。$8,11,12$ 度二，其他点度三。空边 $58$ 紧邻缺度点 $p=8$。最后一行给出的三组匹配覆盖全部边，最大度三也保证普通色数恰为三。

**为什么普通分解不能保持这两条外边。** $H$ 有九个点，其中仅 $2,3,8$ 度二。任一完整内部三色分解中，每一行覆盖偶数个点，故缺该行的点数为奇数。总共只有三个缺口，所以三点各缺不同的一行。当前 $2,3$ 处外边都用 $3$，若保留这两色，两点必须同时缺 $3$。矛盾。这也解释了为什么整图解要改变外部。表中完整解将 $(3,10)$ 改为 $1$，并相应改变外部四圈。

**手工检查外边永远不会被擦掉。** 压掉 $8$，恢复边 $e=57$。把两个外口暂接成一条虚边 $f=23$，颜色为 $3$。得到八点三正则辅助图。起始普通三染按前十条边再接 $e,f$ 的次序为 $111222233313$。下面每行交换经过 $e$ 的指定双色圈，得到下一行，最后回到首行。圈按顶点书写。

| 当前色串 | 交换两色 | 经过 $e$ 的圈 |
|---|---|---|
| `111222233313` | $1,2$ | $5,7,4,3,6,1,2,0,5$ |
| `222111133323` | $2,3$ | $5,7,6,1,5$ |
| `322111122333` | $3,1$ | $5,7,4,0,5$ |
| `322331122113` | $1,2$ | $5,7,6,3,4,0,2,1,5$ |
| `311332211223` | $2,3$ | $5,7,4,0,5$ |
| `311222211333` | $3,1$ | $5,7,6,1,5$ |

每行两个含 $e$ 当前色的选择正是顺走和逆走。表中没有一个圈经过 $f$。

为核对覆盖性，把辅助图的 $e=uv$ 颜色记作 $a$，展开为 $up,pv$，其中 $up$ 空、$pv=a$，另一方向只需在 $p$ 移动一步。向 $u$ 选择 $b\ne a$ 后，沿该双色圈去掉 $e$ 的路径从 $u$ 向 $v$ 走。路径色序为 $b,a,\ldots,b$，最后再从 $pv$ 取 $a$，留下 $pv$ 空。压回去恰好交换了这个圈。在中途，空边两端各还有两个已染位置，各缺 $a,b$ 之一且互异，第三色两端重复。故只有前进、后退两个选择。经过 $2,3$ 时，以真实外边代替虚边在该点的色，第三色的重复仍然成立。圈避开 $f$，没有一步移入外边。空边贴着 $p$ 时只有换方向或选上述两条路。由此穷尽任意长移动。

六圈的并覆盖辅助图中除 $f$ 外的每条边，展开即得所列 $H$。其三度点 $0,1,4,5,6,7$ 组成六圈 $0,5,1,6,7,4,0$。每一条六圈边都能成为空边，那时两端都没有外边，且两端重复的第三色不能供色，故两端都被标记。二度点每次均有内部供色边，不被标记。于是

$$
S=\{0,1,4,5,6,7\},\qquad V(H-S)=\{2,3,8\},\qquad E(H-S)=\varnothing .
$$

附录以原图邻接和真实表独立于六圈表的方式计算，得到 64 个状态，零个可直接补回。这个例子还说明，沿某个圈能走一周，不保证能同时维持原稿所需的两份换色状态。

## 3　两个量词加强

**同一套异表，对每个缺度点、每条关联边都能选到受阻的起点。** 取 §2 内部九点图三份 $H_0,H_1,H_2$，下标模三。连接 $H_i$ 的点 $2$ 和 $H_{i+1}$ 的点 $3$，记连接边为 $g_i$。令 $(d_0,d_1,d_2)=(2,4,3)$。$g_i$ 的表全为 $234$，$H_i$ 内部表全为 $P_i=\{1,d_{i-1},d_i\}$。图有 27 点，三个缺度点恰为各份的点 $8$。四种三元表全部出现，不能将真色等量二分成每表一项与两项，因为四个三元组各取同样项数将迫使四色的入组选项相同。

取 $g_i=d_i$。在每份中对 §2 最后一行的内部解换名，使点 $2$ 缺 $d_i$、点 $3$ 缺 $d_{i-1}$。这给出共同列表解。另取三个不同的普通行 $1,2,3$ 分给三条连接边，再对每份内部作相应换名，就是整图普通三色见证。实际解若只用三个全局名字，每份内部都有三度点，因而必须用遍自己的 $P_i$，三者并集有四色，矛盾。

现在任选目标份 $i$，只把 $g_{i-1}$ 改为 $d_i$，使该份两口同色。放入 §2 起点，将 $3$ 换到 $d_i$，另外两色双射到 $P_i$ 余项。其余两份的两口仍各自异色，表内的口色指定为内部缺色，表外的口色不加限制，仍可用内部完整解换名。§2 的全部移动照旧。选择空 $58$ 或 $78$ 仅差在 $8$ 移动一步。故这里的量词为“每个缺度点和相邻边，**存在**一份封锁的起点”。整图解擦边又给出可立即补回的起点。

**任意 $k\ge3$ 都有单起点反例。** 从 §2 全同表实例开始，每次取两份现图，将对应顶点以匹配相连，把一个新色加到每张表，新边也用扩大的共同表。两份内部沿用各自完整普通分解，新匹配单独成行。起始状态在一份用原起点，另一份用完整解，匹配用新色。每条可达空边两端都有该新色，匹配不能供色。旧供色关系不变，新色在两端外色集中抵消，$B,D,S$ 均不变。每个点度数和表长各增一，原缺度仍在。该操作保留简单性和无三角形性。

<a id="boundary"></a>
## 4　正面结果 · 最小三列表坏图中的同表区域至少有三个外侧接触点

**定理。** 假设下列集合非空。取连通、简单、无三角形、有普通三边染色、至少有一个度小于三的点、每点关联表并集至多四色、但给定静态三列表无解的图表对。先最小化顶点数，再最小化边数。对这样的 $G$，任取缺度点 $p$、边 $e_0\ni p$、一份 $G-e_0$ 解，按 §1 得到 $H$。令

$$
X=\{v\in V(H):d_G(v)>d_H(v)\}.
$$

若所有 $E(H)$ 的边都有同一张表 $P$，则 $|X|\ge3$。

[原稿 §6](LECC_HOLE_PROPAGATION.md) 的手证给出从三列表猜想失败到上述集合非空的归约。本节在所列范围内直接证明，不同时假设正则、无紧奇割或按别的参数极小。

### 4.1　极小性与两口的普通缺色关系

任意删边后若仍坏，取一个坏分量。该分量不能三正则，否则原图中它没有任何边通到外部，也没有失去删去的边，违反原图连通。其余条件继承，顶点数下降或同阶边数下降，矛盾。故删任何边都有解。无叶点，否则删叶边再补即可。

由原稿定理 1，$H$ 最小度二，$p$ 在 $G,H$ 均二度，它的两个邻点在 $H$ 均三度，且 $H$ 至少有四个三度点。这里用到原稿的无受阻圈定理。具体地，空边每端均有内部供色边。两端在 $H$ 均二度的空边还需第三色在两侧外边重复，故两端在 $G$ 均满度。于是 $p$ 的邻点必为两个不同的三度点。若它们是仅有的三度点，因无三角形它们不相邻，原稿 §2 的判据给出 $S$ 为空，违反 $H-S$ 无圈。三度点数为偶数，故至少四个。

每个 $X$ 点在 $H$ 度二，恰有一个外边端，且 $p\notin X$。若 $|X|\le1$，限制原普通分解到 $H$，将至多一处需避开的表内色指定为该点的缺行，按 §1 即可补回。

设 $X=\{x,y\}$，则 $n=|V(H)|\ge7$。普通三边染色在 $H$ 的 $x,y$ 各缺一行。考察 **$H$ 自身所有普通分解** 中这两个缺行能同、能异，还是两者皆可。外边的实际颜色若有一色不属于 $P$，最多只需约束另一处，必能补回。两色均在 $P$ 时，只要同异关系可由某个内部分解实现，就能统一换名，把两处同时满足。因整图坏，只有两种可能。

| $H$ 中两缺行 | 两条实际外边的颜色 |
|---|---|
| 只能不同 | 同为 $P$ 中某一色 |
| 只能相同 | 是 $P$ 中两个异色 |

若外边是同一条弦，两处真实色相同且原普通分解的两缺行相同。若为两条边但外端相同，两处真实色、普通行都各自不同。两种情况均能补回。以下外端 $r,s$ 是 $H$ 外两个不同的点，口边 $rx,sy$ 的表记作 $Q_x,Q_y$。有 $|P\cup Q_x|,|P\cup Q_y|\le4$。缩图时保持外端和口边原表。

### 4.2　只能不同且 $n>7$

删去 $H$ 的顶点，以七个新点替代。取 $K_{3,3}$ 删去边 $ab$，再取一点 $z$。将两口接成 $ra,sz$，增边 $bz$。六点件的内边和 $bz$ 用 $P$，两条口边仍分别用 $Q_x,Q_y$。

- **普通分解。** 旧两口的普通行不同。给 $bz$ 用 $ra$ 的行，六点件按 $K_{3,3}$ 的三匹配分解去掉 $ab$，令所去的行等于 $ra$ 的行。$z$ 处两行不同。
- **真实读回。** 若 $ra,sz$ 都取 $P$ 内色，六点件的每个顶点都用遍 $P$。按每色计，两个口 $ra,bz$ 必同色。因此 $ra,sz$ 异色。若有表外色，至多一处受限。两种情况都可把原 $H$ 染回。
- **极小性。** 新图仍连通、简单、无三角形。特别是 $r,s$ 即使原来相邻，两口的内端也不同。新点的局部并集满足上界，$z$ 为缺度点。若新图有解则可读回，故它仍坏而阶数严格下降。

### 4.3　只能相同且 $n>8$

改以八点件替代。用 Petersen 图的外五圈 $a_i$、内五角星 $b_i$ 和辐条 $a_i b_i$，下标模五，内星步长二。删去 $a_0,b_0$，将两条保留原表的口边分别接到 $a_1,a_4$。其余内边全给 $P$。$b_2,b_3$ 留作二度点。

- **普通分解。** 旧两口同行。给 $a_2a_3,b_4b_1$ 和两条外口用原来的共同普通行，在八圈 $a_1,a_2,b_2,b_4,a_4,a_3,b_3,b_1,a_1$ 上交替用另外两行。所列即全部内边。
- **真实读回。** 两口若都取 $P$ 内色，给 $b_2,b_3$ 各临时接一条叶边，补上所缺的 $P$ 色。八个内点都用遍 $P$，四个口中每种色出现偶数次。若第一对异色，第二对必为同一对异色。恢复 $a_0,b_0$，连接边用剩余色便三染了 Petersen 图，矛盾。此处只用经典的 Petersen 图不可三边染色，亦见原稿 §6 的直接计数。所以原两口同色，可读回。若有表外色，仍至多一处受限。
- **极小性。** 八点件保持简单、连通、无三角形、局部四色及缺度。得到严格更小的坏图。

### 4.4　余下的小阶，为什么可以真的沿双色圈移动

当 $n=7,8$，二度点中有 $p,x,y$，三度点至少四个且数目为偶数，所以恰有四个三度点。$n=8$ 时多一个二度点 $q$，它不接外边。$n=7$ 时三缺口的奇偶计数迫使 $x,y$ 缺行不同，实际外色相同。$n=8$ 时只能不同的情形已由 §4.2 排除，故只需考虑实际外色不同。

写 $e_0=pu$，$p$ 的另一邻点为 $v$，$pv$ 现色为 $a\in P$。因不能直接填，$u$ 的两条已染边用遍 $P\setminus\{a\}$。删 $p$ 加 $e=uv$，给 $e$ 用 $a$。$u,v$ 均为 $H$ 三度点，互不相邻。

- 七点时，在压缩图加虚边 $f=xy$，用两外边的共同色。若 $xy$ 原有边，保留两条边的独立身份。得到六点三正则三染图。
- 八点时，压缩后的七点中只有 $x,y,q$ 度二。每种颜色覆盖偶数个点，因此这三点缺色互异。增一点 $z$ 连接三者，各用所缺色。$xz,yz$ 分别代表真实外口，$qz$ 只是补齐辅助图的虚边。得到八点简单三正则三染图。

**移动事实。** 任一经过 $e$ 的双色圈如果还经过七点情形的 $f$，或八点情形的 $z$，就能令某条真实外边成为空边。七点情形走到 $f$ 的一端即可。八点情形经过 $z$ 的两条圈边至少一条代表真实外口，选择方向使它成为沿途第一次进入 $z$ 的边。方向可由先在 $p$ 移动一步选择。从展开的空边开始，按交替次序逐边取色。每步所需色在空边的另一端缺失，在供色一端由指定边唯一持有。到达真实外口时就直接从该外边取色。即使经过 $q$，去掉辅助边 $qz$ 也不会增加任何同色冲突。这样外边属于 $H$，矛盾。

反之，若经过 $e$ 的双色圈避开上述虚边或新点，则可按 §2 的 $b,a,\ldots,b$ 和最后的 $a$ 移动，实现整圈交换，得到另一份同一可达分量内的展开状态。因而上述禁止相遇条件对交换后也成立。

**七点。** 选一对同时含 $e,f$ 颜色的色，若二者同色就任选另一色。该对色中经过 $e$ 的圈不能经过 $f$，故也不含 $x,y$。这个圈不可能长二，因为没有与 $e$ 平行的边。它只能在余下四点上构成四圈。另一个分量只能是 $x,y$ 的二圈，故 $xy$ 原有一边。还原 $p$，$H-\{x,y\}$ 在五点上含五圈，又有 $9-(2+2-1)=6$ 条边。五圈的弦必造三角形，矛盾。

**八点。** 任一经过 $e$ 的双色圈都避开 $z$，因此还避开 $z$ 在这两色中的两个不同邻点。至多剩五个点，图简单，故该圈长四。设 $e$ 色为 $a$，另两色为 $b,c$。在 $a,c$ 四圈中，$u,v$ 的 $c$ 邻点 $u',v'$ 间有一条 $a$ 边。若它也在 $a,b$ 四圈中，则这个四圈的两条 $b$ 边只能在 $\{u,v\}$ 和 $\{u',v'\}$ 之间交叉配对，因为图简单。这样 $u,u',v'$ 在原 $H$ 中形成三角形。故 $u'v'$ 不在 $a,b$ 四圈中。交换经过 $e$ 的 $a,b$ 四圈后，$e$ 变为 $b$，$u'v'$ 仍为 $a$，两个 $c$ 邻点不变。现在经过 $e$ 的 $b,c$ 圈也必须长四，要求 $u'v'$ 有 $b$ 边，违反简单性。矛盾。

两种小阶均不可能，定理得证。较大阶的证明用了按顶点优先的极小性，不能仅凭原图删任何一边可染就套用。

## 5　结论边界与查新

**还缺什么。** 最小坏图中，若能选出一份缺度起点，使整个可达区域同表且至多两处接触外边，§4 即给出矛盾。未证明总能选到这样的起点。异表时普通行上的不同边可能没有共同可用色。即使同表，三个以上接触点也可能要求多处缺行同时满足约束。同日文献深查 §5.5 的外部双色路检验可以改变外侧，本稿未证明它总能启动。一般 $k$ 下 §1 是条件判据，§4 的三缺口计数及小阶证明只用于 $k=3$。

**查新记录。** 2026-12-26 查 arXiv、Palomar、Crossref、GitHub，关键词含 list edge coloring / colouring、partial edge coloring、Vizing chains、Kempe、switching 3-edge-colorings、orthogonal edges。部分 Crossref 子查询返回 429，改查 arXiv 原文页及源码。未查到能直接回答本题全部量词的一般结果，未判定首创性。

- [Palomar 英式](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)及[美式](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring)。[公开 Lean 题面](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean) 尚有占位，[R3](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/wpc-list-edge-colouring-conjecture.R3.lean) 主结论带 H1、H2。仅核对源码，未重编。
- [在线分离源码](https://raw.githubusercontent.com/truth-mines/online-list-edge-colouring-counterexample/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)、[Galvin 定向](https://arxiv.org/abs/1508.01820)、[DP 正则图下界](https://arxiv.org/abs/1705.04883) 用于三项适用性检查。
- [Goedgebeur–Östergård](https://arxiv.org/abs/2105.01363) 和 [belcastro–Haas](https://arxiv.org/abs/1209.1730) 研究普通三染色的 Kempe 交换。本文限制交换必须经过指定边，另证明展开后是合法空边移动。[多极子](https://arxiv.org/abs/1308.0480) 中的奇偶性在本文直接按匹配计数。[Vizing 链](https://arxiv.org/abs/2210.07363)、[平面图列表交换](https://arxiv.org/abs/2110.06191) 与[特殊完全图族](https://arxiv.org/abs/2608.22895) 有额外颜色或图类条件。文献只用于方法和范围对照，未复核其全部证明。

**自评。** 单起点否定为候选 C / V1，同表三接触点下界为候选 B / V1。未独立外审，未新增 Lean 证明。原稿的局部 Lean 核验等级不转给本稿。

## 附录　可复算证书

发现例子时从三份完美匹配构造辅助图，固定首边，沿经过它的双色圈轮换，检查未经过的另一边能否拆成两口。随机种子 2601，30 秒预算，在八点候选中即找到见证并停止。无需依赖样本覆盖率，以下直接从明列的图表和起点复核。

复核用 Python 3.11.1 标准库。将下方代码保存为 `verify.py`，运行 `python verify.py`，勿加 `-O`。有效见证只否定单起点蕴含。若发现能补或外边可动，须撤回相应例证。小阶核对若有起点既不能直接补、也不能移到外边，应回查 §4.4。20 秒超时记 UNKNOWN。完整遍历只核对所列对象，任意规模的结论依赖正文证明。

小阶部分固定 $p=0,u=1,v=2$，四个三度点为 $1,2,3,4$，$x=5,y=6$，八点时 $q=7$。按点递增选择尚未决定的所有后邻点，保留简单、连通、无三角形图。任何所需图都可如此编号。外色经统一换名取 $3,3$ 或 $1,2$，其它位置穷举。只检查第一次能从外边取色，外端用叶代替不影响此步的供色资格。首版检查器对起手即可补的状态也要求移到外边，八点时触发断言。现按手证先分出可直接补的起点，再严格检查其余状态能到外边。

实测末两行依次为阶数、固定角色的带号图数、部分解数、可立即补的解数、其余解按最短外移步数的分布。两种方法共用输入，均为内部自查。

```text
base (64, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 4, 5, 6, 7], [2, 3, 8])
six switches OK
three modules: 6 starts, 64 states each
small 7 18 48 0 [(2, 16), (3, 32)]
small 8 180 864 528 [(2, 96), (3, 128), (4, 56), (5, 32), (6, 22), (7, 2)]
```

```python
"""Python 3.11+, standard library only. Run without -O."""
from collections import Counter, deque
from itertools import combinations, permutations
from time import monotonic

assert __debug__
deadline = monotonic() + 20
P = {1, 2, 3}

def budget():
    if monotonic() >= deadline:
        raise TimeoutError("UNKNOWN")

def layout(edges):
    vertices = {v for e in edges for v in e}
    inc = {v: {i for i,e in enumerate(edges) if v in e} for v in vertices}
    ns = [(inc[v] | inc[w]) - {i} for i,(v,w) in enumerate(edges)]
    return inc, ns

def graph_ok(edges):
    inc, _ = layout(edges)
    adj = {v: {sum(edges[i])-v for i in inc[v]} for v in inc}
    seen = {0}
    while True:
        more = seen.union(*(adj[v] for v in seen))
        if more == seen:
            break
        seen = more
    return (seen == set(inc) and all(2 <= len(inc[v]) == len(adj[v]) <= 3 for v in inc)
            and all(u != v and not adj[u] & adj[v] for u,v in edges))

def valid(t, lists, ns, holes):
    assert len(t) == len(lists) == len(ns) and t.count(0) == holes
    assert all(c == 0 or (c in lists[i] and all(t[j] != c for j in ns[i]))
               for i,c in enumerate(t))

def slides(t, lists, ns):
    i = t.index(0)
    for c in lists[i]:
        same = [j for j in ns[i] if t[j] == c]
        if not same:
            yield None
        elif len(same) == 1:
            j, = same
            b = list(t)
            b[i], b[j] = c, 0
            yield tuple(b)

def verify_orbit(edges, lists, start, full):
    assert graph_ok(edges)
    inc, ns = layout(edges)
    assert all(len(s) == 3 for s in lists)
    assert all(len(set().union(*(lists[i] for i in I))) <= 4 for I in inc.values())
    valid(full, lists, ns, 0)
    s = tuple(start)
    assert any(len(inc[v]) == 2 for v in edges[s.index(0)])
    queue, seen, data = deque([s]), {s}, []
    while queue:
        budget()
        t = queue.popleft()
        valid(t, lists, ns, 1)
        donors = set()
        for b in slides(t, lists, ns):
            assert b is not None, ("direct fill", t)
            donors.add(b.index(0))
            if b not in seen:
                seen.add(b)
                queue.append(b)
        data.append((t, t.index(0), donors))
    H = {i for t,i,J in data}
    W = {v for i in H for v in edges[i]}
    S = set()
    for t,i,J in data:
        u,v = edges[i]
        for x,y in [(u,v),(v,u)]:
            B = {t[j] for j in (inc[x] & H) - {i} - J}
            D = (lists[i] & {t[j] for j in inc[y]-H}) - {t[j] for j in inc[x]-H}
            assert D <= B and (inc[x] & J)
            if len(B) >= 2 or B-D:
                S.add(x)
    assert all(set(edges[i]) & S for i in H)
    return len(seen), sorted(H), sorted(S), sorted(W-S)

core = [(1,6),(0,2),(3,4),(0,5),(4,7),(1,2),(3,6),(1,5),(6,7),(0,4),(5,8),(7,8)]
start = [1,1,1,2,2,2,2,3,3,3,0,1]
full = [1,1,2,2,1,2,3,3,2,3,1,3]
edges = core + [(2,9),(3,10),(9,11),(11,10),(9,12),(12,10)]
res = verify_orbit(edges, [P]*18, start+[3,3,1,2,2,1], full+[3,1,1,2,2,3])
assert res == (64, list(range(12)), [0,1,4,5,6,7], [2,3,8])
print("base", res)

# The six rooted switches, checked separately from the traversal.
aux = core[:10]+[(5,7),(2,3)]
c = start[:10]+[1,3]
ns = layout(aux)[1]
for i,word in enumerate(("574361205","57615","57405","576340215","57405","57615")):
    a,b = i%3+1,(i+1)%3+1
    valid(c, [P]*12, ns, 0)
    assert len(set(word)) == len(word)-1 and word[0] == word[-1]
    for j,(u,v) in enumerate(zip(word,word[1:])):
        h, = [s for s,e in enumerate(aux) if set(e) == {int(u),int(v)}]
        assert h != 11 and c[h] == (a,b)[j%2]
        c[h] = a+b-c[h]
assert c == start[:10]+[1,3]
print("six switches OK")

# Three modules. Port 2 points to the next module, port 3 to the previous one.
bridge = [2,4,3]
pal = [{1,bridge[i-1],bridge[i]} for i in range(3)]
E = [(9*i+x,9*i+y) for i in range(3) for x,y in core]
E += [(9*i+2,9*((i+1)%3)+3) for i in range(3)]
L = [s for s in pal for _ in core]+[{2,3,4}]*3
assert set(map(frozenset,L)) == {frozenset({1,2,3,4}-{c}) for c in range(1,5)}

def build(target):
    out = []
    col = bridge.copy()
    if target is not None:
        col[target-1] = col[target]
    for i in range(3):
        for a,b,c in permutations(sorted(pal[i])):
            if (i == target and c == col[i] == col[i-1]) or (
                i != target and (c == col[i] or col[i] not in pal[i])
                and (a == col[i-1] or col[i-1] not in pal[i])):
                out.extend([0,a,b,c][v] for v in (start if i == target else full))
                break
        else:
            raise AssertionError(i)
    return out+col

for i in range(3):
    for flip in range(2):
        s = build(i)
        j = 12*i+10
        if flip:
            s[j],s[j+1] = s[j+1],s[j]
        out = verify_orbit(E,L,s,build(None))
        assert out == (64,[12*i+a for a in res[1]],[9*i+a for a in res[2]],[9*i+a for a in res[3]])
print("three modules: 6 starts, 64 states each")

# Label p=0, u=1, v=2, four degree-three vertices 1..4, x=5,y=6, optional q=7.
def labelled(n):
    def more(i,rem,F):
        budget()
        while i<n and rem[i]==0:
            i+=1
        if i==n:
            if graph_ok(F):
                yield F
            return
        for subset in combinations([j for j in range(i+1,n) if rem[j]],rem[i]):
            after = rem.copy()
            after[i] = 0
            for j in subset:
                after[j] -= 1
            yield from more(i+1,after,F+[(i,j) for j in subset])
    yield from more(1,[0,2,2,3,3]+[2]*(n-5),[(0,1),(0,2)])

def small(n):
    graphs, starts, fills, dist = 0, 0, 0, Counter()
    for F in labelled(n):
        graphs += 1
        m = len(F)
        ns = layout(F+[(5,n),(6,n+1)])[1]
        lists = [P]*(m+2)
        t = [0]*m+([3,3] if n==7 else [1,2])
        def assign(i):
            if i == m:
                yield tuple(t)
                return
            for a in sorted(P-{t[j] for j in ns[i]}):
                t[i] = a
                yield from assign(i+1)
            t[i] = 0
        def escape(s):
            todo, seen = deque([(s,0)]), {s}
            while todo:
                budget()
                a,d = todo.popleft()
                valid(a,lists,ns,1)
                for b in slides(a,lists,ns):
                    if b is not None and b.index(0) >= m:
                        return d+1
                    if b is not None and b not in seen:
                        seen.add(b)
                        todo.append((b,d+1))
            raise AssertionError((F,s))
        for s in assign(1):
            starts += 1
            if None in slides(s,lists,ns):
                fills += 1
            else:
                dist[escape(s)] += 1
    assert starts
    print("small",n,graphs,starts,fills,sorted(dist.items()))

small(7)
small(8)
```
