# 列表边染色的等量分组与剩余表族

2026-12-26　A 组一般目标　基线 `c0148a9`　内部证明稿，尚无独立外审

**结论。** 一般猜想等价于只检验 $k\ge3$、每点局部色数受限且无法等量二分的实例。这个等价已通过 Lean。在上述不可分实例中，若列表仿射包内的二进制点超过其维数所容许上限的 $7/16$，则 $k\le6$，全图最多十二个真色。后一句为手证。下文列出所有保留下来的参数，图阶仍然无界。一般猜想和三正则特例都未解决。

| 定位 | 本轮范围 |
|---|---|
| 目标 | 对带编号的有限无自环多重图，给普通 $k$ 边染色及逐边静态 $k$ 表，求一份全图列表解 |
| 已有 | 上轮的每点并集归约已通过 Lean。由坏例构造所有指定臂均固定的可染余图，仍为手证 |
| 缺口 | 需要在同一套列表上打破至少一条指定臂的强制，或直接构造正常列表解 |
| 用途 | 按 $k$ 归纳，删去所有可等量二分的实例。对小组还可指定缺行点旁一条边的颜色 |
| 停止 | 表族确实可能不可分。此时需要用边之间的邻接关系，或给出全局新解，不能从计数直接断言可染 |

**在线**　读完每张表才可决定色名怎样分组、哪些普通行分给哪组。这一步在线到色时无法预先完成。

**核定向**　仅对至多两行的子图按边数递归，在一般度数按普通行数归纳，不假设非二部线图存在核完美定向。

**DP**　跨组无冲突、相邻同表可按同一顺序读色都依赖全局同名色。扭转对应会破坏这两步，尤其不能据此染所有二对应偶圈。

## 1　可在一般证明中直接使用的等价

设 $T_k$ 是所有具有普通 $k$ 边染色的输入都能按各自的 $k$ 表正常染色。允许普通色未用尽。$Q$ 为实际出现过的真色集合，$q=|Q|$。边身份独立，平行边计作不同边。颜色可用自然数编码。过长的表先取任意 $k$ 项。记

$$
b_k=\max\{k+1,\lfloor k^2/2\rfloor\},\qquad
P_v=\bigcup_{e\ni v} L(e).
$$

若有 $P\subseteq Q$ 和 $0<a<k$，使每条边都满足 $|P\cap L(e)|=a$，称可等量二分，写作 `Split`。两组宽度允许不同。宽度指每张表在该组内的项数。Lean 的 $P$ 可含未用色，和 $Q$ 取交后条件不变。

**定理 1，候选 A / V4 限等价。** 项目原规格 `LECC.General.Target` 等价于如下剩余命题 `Remaining`。

> 对每个 $k\ge3$ 和每个有普通 $k$ 色见证的无自环多重图，若每边表长恰为 $k$，所有 $|P_v|\le b_k$，并且同一套列表不满足 `Split`，则存在正常列表解。

**证明。** 正向先用项目原规格的普通见证等价，再限制输入。反向对 $k$ 强归纳。利用 `LocalStar.degree_iff`，当前只需证明局部上界内的情形。若可分，取普通染色前 $a$ 个行号所对应的边，在每条边上只留属于 $P$ 的表项。其余边只留补集，普通行号减 $a$。两个子图分别有 $a$ 和 $k-a$ 行，并且无自环，边身份不变。归纳假设给出两个较小参数的完整 $T_i$，因此可以分别染色。不同子图只用不相交的真实色名，直接合并。子图不必继承较小参数的局部上界，每层都重新使用该层的等价。若不可分且 $k\ge3$，直接用剩余命题。$k\le2$ 的基例由下一节给出。这就是 `target_iff_remaining`，没有假设任何未证的低度数 LECC。

**可分情形下的逐边避色。** 若所有 $i<k$ 的 $T_i$ 成立，对任意指定边 $f$ 和任意指定真色 $x$，可得到一份完整解使 $f$ 不用 $x$。只需先置换普通行，使 $f$ 进入不含 $x$ 的那一组，再按上段构造。两组都有普通行。`avoid` 保留小参数前提，`avoidThree` 已将 $k=3$ 的前提完全消去。这个结论也适用于两个端点都满度的边。不同请求允许用不同完整解。

**接回上一轮。** 若有反例，取最小失败参数 $k$。上一轮 `A53/LECC_LOCAL_STAR.md` §§4–6 的手证给出母图 $H$、相邻的两条边 $uw,uv$ 及可染的 $Y=H-\{uw,uv\}$。其余接触 $u,w$ 的 $2k-3$ 条边在每份解中逐条固定且彼此异色。只要对 $Y$ 的列表找到一次等量二分，在任意一条指定臂上避开它的固定色就矛盾。故这种 $Y$ 必不可分。此处不要求回到无解的原图找分组，也没有给扩大的图授予图阶归纳权限。这个应用依赖上轮手证，未包含在 Lean 等价中。

## 2　组宽至多二时的指定色

**定理 2，候选 B / V4 限形式化陈述。** 把真色划成若干组，每一组在每张表中都有相同项数，且项数均不超过二。则全图可染。进一步，若 $v$ 缺一个普通行号，任取 $f\ni v$ 及 $x\in L(f)$，都存在一份解令 $f$ 取 $x$。当 $d(v)<k$ 时，正常普通染色必有这样的缺行。`colorBlocks` 无请求，`prescribe` 把一个缺失的普通行号作为显式输入。没有同时指定多条边的结论。

**单组证明。** 固定至多两个普通行号，考虑这些行中的一个边子集。每条边的组内列表大小等于行号数。每条边每端至多有一条组内邻边，所以至多有两条不同的邻边。允许在至多一条邻边数不超过一的边上预先指定一个表内色。对边数归纳。

- 有请求时先染该边。无请求但有相邻异表时，在其中一边选一个不在另一边表中的色。两种情况下，所用颜色至多还出现在一条邻边的表上。
- 删去刚染的边。若有那一条受影响的邻边，它现在至多有一个邻边，且本组必是两行。请求它取另一项。若没有受影响的邻边，递归时不带请求。递归解都可与刚染的边合并。
- 无请求且所有相邻表相同时，每种表固定一个从行号到表项的双射，按行号直接读色。空图也适用。

这证明 `block`。用所有普通行作一个组就得到 `smallDegree` 的 $k\le2$ 基例。

**合并。** 非空图任选一张表，用其表项给普通行编号，再按真色所属组分配行。每组独立应用单组证明。若指定 $f$ 取 $x$，就用 $L(f)$ 作编号表，把 $f$ 的普通行映到 $x$。当 $x$ 所在组还有第二项，把缺失行映到第二项。这个双射能延拓到其余所有行，且 $v$ 处本组仅有 $f$。所以 $f$ 在组内至多有一个邻边。`glue` 对一般分配作此合并，`prescribe` 构造双射。空图无请求时直接取空解。

## 3　用列表矩阵判断分组

以下均为手证，候选 B / V1。只考虑非空边集，$k\ge1$。在 $\mathbb R^Q$ 内把每种实际列表写成一个零一行。记实行秩为 $r$，仿射包为 $A$。所有行的坐标和是 $k>0$，故 $d=\dim A=r-1$。定义

$$
\Omega=A\cap\{0,1\}^Q,\qquad \rho=\frac{|\Omega|}{2^d}.
$$

$\Omega$ 可以含没有出现在图上的列表。若有 $M$ 种实际列表，则 $M\le|\Omega|\le2^d$。后一个界来自选 $d$ 个在 $A$ 上模常数线性独立的坐标，投影在 $A$ 上单射。用 $M/2^d$ 验证下界也足够。这里的密度与图边数无关。

每种颜色是 $A$ 上的坐标函数。某组在实际每张表中恒有 $t$ 项，当且仅当该组坐标和在 $A$ 上恒为 $t$。反复作非平凡等量二分，可将 $Q$ 划成各自不可再分的组。每个组内的表族都取原来**全部**表的限制，之后才分配普通行。投影到一组后，设其仿射维数为 $d'$，则该组密度至少为 $\rho$。事实上，给组内的独立坐标补成全空间的坐标基，每个组内投影最多对应 $2^{d-d'}$ 个原二进制点。组内仿射包还可含额外二进制点。

因此关于不可分实例的密度界自动控制所有组宽。只要不存在宽度至少三的组，定理 2 即可直接应用。若须用某个较宽组的可染性，只能对该组分到的行调用有根据的结论。

## 4　任意表长，行秩至多四

**定理 3。** 若 $r\le4$，所有不可再分的组宽均至多三。宽三只能出现以下两型，换名与次序任意，串写字母表示集合。

| 类型 | 限制到该组的四种表 |
|---|---|
| I | $abc,abd,acd,bcd$ |
| II | $abc,ade,bde,cde$ |

若有至少五种实际列表且 $r\le4$，则只需宽一和宽二的组，故可无条件用定理 2。三列表的两型见项目已有 B 组原稿 `B_COMPONENT/B_FIRST_OBSTRUCTION.md` §§4.1–4.2。本轮给出任意表长的分解及与指定色的衔接。

**证明。** 取四张张成行空间的实际表，少于四时用重复表补足。每个颜色给出它出现的行位置组成的非空子集，保留相同子集的重数。四个位置的度均为 $k$。若一部分颜色使四个位置的度相等，则所有实际表在这部分的项数相等，因为每张表的线性展开系数和为一。

只在四个位置的计数中反复把不相交的两个支撑合为其并，记录来源。全支撑可单独作为宽一组抽出。拆回时始终用原色名，绝不在实际图上把两个颜色认作同色。余下支撑两两相交。若有单点支撑，则所有支撑都含该点，等度迫使全是全支撑，故可不计。只剩二元和三元支撑。把当前共同度数记作 $s$，二元支撑构成的多重图度为 $d_i$，缺 $i$ 的三元支撑重数为 $t_i$。设 $T=\sum_i t_i$，$b=T-s$，则

$$
t_i=d_i+b.
$$

若 $b\ge0$，每枚二元支撑 $ij$ 搭配一枚缺 $i$ 和一枚缺 $j$ 的三元支撑，四点均得二次。余下 $b$ 套四个三元支撑，每套正是 I。

若 $b<0$，每点 $d_i\ge-b>0$。两两相交的二元支撑只能同属一个星或一个三角形。取两条不同边 $ij,i\ell$ 即见，不含 $i$ 的边只能是 $j\ell$，有它就不能再碰第四点。故此处为三个叶子齐全的星。抽出 $-b$ 套，每套取三条星边各一次，再取两份缺中心的三元支撑，即 II。叶度足够，中心的 $t_i=\sum_{\text{叶 }j}d_j+b\ge-2b$ 也足够。每抽一套 $T$ 减二，$s$ 减三，故余下 $b=0$，回到前一情形。

**拆回。** I 中若一个三元支撑曾合并而成，拆到底必有一个单点 $i$，搭配缺 $i$ 的另一整份支撑就得宽一，余宽二。II 中若星边拆开，取单点中心和一份缺中心的支撑。若缺中心的三元支撑拆开，取其中单点 $j$ 以外的两点所对应的全部原色，搭配中心到 $j$ 的整条星边。两种情形也都得到宽一，余宽二。如果其他支撑也曾合并，可将所需整份支撑的来源一起取出。一个未拆的 I 或 II 没有宽一子组，因为 I 的支撑都是三元组，II 的二元组彼此相交，也没有单点。取补排除了宽二子组。

I、II 的四行都线性独立。I 的矩阵为全一矩阵减单位阵，II 中后三行的两条独立差向量在前三列上和为零，首行和后面任一行再给出两个独立方向。在 I 上任一限制表只能是四种三元子集之一。在 II 上末两列相同，故也只有所列四种可能。原表在这四张基表中的系数由这种限制唯一决定，所以一旦存在一个未拆宽三组，全图不同列表数至多四。

**三列表的附加限制。** 对连通图，若每点并集至多四，II 中 $abc$ 与其余三表的并都有五色，不能相邻。两类边同时出现与连通性矛盾。因此在此条件下，秩至多四且不可分的三列表只剩 I。上轮三正则母图无至多二边的非空割，故删除指定两边后仍连通。未对高于三度的母图套用这一连通性断言。

## 5　密度超过 $7/16$ 时的分类

**定理 4。** 假设 $k\ge3$、不可等量二分且 $\rho>7/16$。在改换真色名称后，仿射包只有以下两种形式。所列条件描述整个仿射包，实际表可以只取其中某些二进制点。

| 形式 | 参数范围 |
|---|---|
| 甲　$q=r$，唯一约束是全体坐标和为 $k$ | $k=3$ 时 $q=4,5,6,7$。$k=4$ 时 $q=6,7,8,9$。$k=5$ 时 $q=9,10,11$。$k=6$ 时 $q=11,12$ |
| 乙　$q=r+1$，一对真色在所有表中同时出现或同时不出现，另有全体坐标和为 $k$ | $k=3$ 时 $q=5,6,7$。$k=4$ 时 $q=7,8$ |

特别地，最小失败参数若至少为七，原坏表和上轮所有指定臂均固定的余图都必须满足 $\rho\le7/16$。密度低的部分没有被排除。

### 5.1　选支撑极小的正关系

把每一列看成 $A$ 上仿射坐标函数模常数的向量。它们的和为零，张成维数 $d$ 的空间。没有一列恒为零或一，因为只取实际用色，恒一列会单独给出宽一分组。任意两个互补的列也会给出宽一分组，故不存在。

取支撑极小的一条正关系，写成

$$
\alpha_1 x_1+\cdots+\alpha_n x_n=C,\qquad \alpha_i>0.
$$

在模常数的空间里，这些列的关系空间恰为一维。否则沿另一条不成比例的关系扰动系数，选一个有系数下降的方向，走到首次有系数为零时，就得到支撑更小的非零非负关系。因此任取 $n-1$ 列都独立，可补成 $d$ 个坐标基。

若所有系数相等，这组本身的未加权和恒定，依不可分性必须包括全部色。于是 $q=r$，$A$ 等于行和超平面，且

$$
\rho=\binom qk/2^{q-1}.
$$

当 $q=13$ 时最大值为 $429/1024<7/16$，以后不增，因为下一阶每个比值是上一阶两个相邻比值的均值。逐项代入 $q\le12$ 得甲。后文只处理系数不全相等的情形。

### 5.2　不等系数必须只有一项例外

取两个不等的系数 $a,b$。固定其余 $n-2$ 个坐标和补基的 $d-(n-1)$ 个坐标。两项的可能贡献 $0,a,b,a+b$ 两两不同，故至多有一个二进制补法。这里总共有 $2^{d-1}$ 个待补图样，成功率必须大于 $7/8$。这也直接说明不等系数时 $\rho\le1/2$。当 $n=2,3$ 时，两列或三列的投影至多分别有一个或两个点，无法张成所需的 $n-1$ 维仿射包。

若其余系数又有一对不等的 $c,e$，固定这四列之外的所有基坐标，考察 $c,e$ 两位的四个图样。要使四个图样全能补齐，必须有

$$
D-\{0,c,e,c+e\}=\{0,a,b,a+b\}
$$

其中 $D$ 是扣除其他项后的常数。比较最大、最小及中间两项，得 $D=a+b$ 且 $\{a,b\}=\{c,e\}$。若 $n\ge5$，再选第五个正系数位，其两值使 $D$ 不同。至多一边四个图样都能补齐，另一边至多三个。成功率至多 $7/8$，矛盾。若 $n=4$，四个图样必须全能补齐，按权重配对后两个同权坐标都互补，违反独立性。

所以不存在两对互不相交的不等系数。在一对不等系数之外，其余至少两个系数全相同，且原来二者中必有一个也取该共同值。归一化得

$$
x_1+\cdots+x_m+B y=h,\qquad m=n-1\ge3,\quad B\ne1.
$$

$y$ 的两值都出现，故 $B$ 是正整数，$h$ 是整数且 $B\le h\le m$。若 $B\ge3$，用 $y,x_1$ 作待补的两位，再自由变化 $x_2,x_3$。四个图样要求的贡献含三个连续整数，集合 $\{0,1,B,B+1\}$ 容不下，成功率至多 $3/4$。故 $B=2$。

### 5.3　排除关系之外的自由坐标

在这 $m+1$ 个位置上，可能的图样集 $S$ 由 $y=0$ 时选 $h$ 个普通位置和 $y=1$ 时选 $h-2$ 个普通位置组成。记 $N=\binom mh+\binom m{h-2}$，越界二项式记零。取 $x_1,\ldots,x_m$ 补成坐标基，记另外的基坐标为 $z$，共 $p=d-m$ 个。$\Omega$ 单射到 $S\times\{0,1\}^p$，所以

$$
7/16<\rho\le N/2^m\le1/2.
$$

$m=7$ 时 $N/2^m$ 的最大值为 $56/128=7/16$。同样的相邻均值递推排除更大的 $m$。剩余数值如下。

| $m$ | $h$ | $N$ | 两层中较小层的大小 | 固定一对不同位置后，每对互换至多保留一个时至少损失的图样数 |
|---:|---|---:|---:|---:|
| 3 | 2 或 3 | 4 | 1 | 1 |
| 4 | 3 | 8 | 4 | 2 |
| 5 | 3 或 4 | 15 | 5 | 4 |
| 6 | 4 | 30 | 15 | 8 |

任一在 $S$ 上非常数的仿射函数，取任一固定值的比例至多 $3/4$。若普通位置的系数不同，选系数不同的两位，把恰选其中一个的图样配对互换。一对中至多一个取该值，至少损失 $\binom{m-2}{h-1}+\binom{m-2}{h-3}$ 个图样，即表的末列。若普通位置系数全相同，函数只依赖 $y$，直接用较小层即可。

现在原二进制点占整个乘积的比例严格大于 $7/8$。每个真色坐标都是基坐标的仿射函数。若某个真色依赖 $z_j$，其系数必须是 $1$ 或 $-1$，否则每对只变 $z_j$ 的点至多一个二值合法。系数为 $1$ 时，令 $z_j=0$ 后函数必须取零才能使一对都合法，系数为 $-1$ 时则必须取一。若剩余部分还依赖另一个自由坐标，该指定值最多占一半。若仅在 $S$ 上非常数，最多占 $3/4$。这两种情况都使至少 $1/8$ 的乘积点不合法。故该真色必为 $z_j$ 或 $1-z_j$。

若 $p>0$，基坐标 $z_j$ 自己是一个真色。全体坐标和恒定，迫使另有 $1-z_j$，形成宽一分组，矛盾。故 $p=0$。这一步没有假定每个图样都出现在实际表中。

### 5.4　决定其余真色的重数

$m=3$ 时 $r=4$，用定理 3。I 已属甲，II 属乙，后者两列相同且只有行和与该相等式两条独立约束。

$m=4,5,6$ 时，$\Omega$ 在 $S$ 上分别至少占 $8,15,29$ 个点。前两种已是全部。最后一种 $S$ 由十五对互补图样组成。若缺一个，则仍有十四对完整图样。任一真色在一对上的取值和相同，因为每对有同一中点。若和为零或二，该真色在至少 $28/30$ 个图样上恒定，与上一节 $3/4$ 界或无常数列矛盾。因此和为一，缺失图样的每列也都二值合法。基坐标给出 $A$ 到 $\mathbb R^m$ 的仿射同构，所以该图样也属于 $\Omega$。三种情形都有完整的 $S$。

若 $m=5,6$，有一层的选取数 $j$ 介于 $2$ 和 $m-2$，另一层也满足 $1\le j'\le m-1$。任取一个真色，在前一层互换两个位置得其普通位置系数差只能为 $0,1,-1$。若有两档系数且每档至少两项，在同一层同时用两项高系数替换两项低系数，函数值相差二，不可能。故该真色在这一层为常数、$x_i$ 或 $1-x_i$。两层之间只会多一个常量偏移，因为普通位置的总和在各层分别固定。非常数情形在另一层也取遍两值，偏移只能为零。常数情形在整个 $S$ 上则只能是 $y$ 或 $1-y$。排除互补列后，所有真色都是原有列的副本。

若 $m=4$，用四个单点图样作为四行，其余四行为它们的补。每列在互补行上的取值和是一，因为和为零或二会给出常数列。把每列的前四个值按 $t\mapsto 2t-1$ 编为符号。$y$ 全正，$x_i$ 仅第 $i$ 位正。全负或三正列会与已有列互补。若有两正列，取其两个负位对应的 $x_i,x_j$，再加 $y$ 和这枚两正列，四列符号和为零。于是形成宽二组，且至少还有另外两枚普通列，矛盾。因此仍只有已有列的副本。

最后，模常数的关系唯一。全体真色的重数向量必须为 $(1,\dots,1,2)$ 的正整数倍。倍数大于一可抽出一套形成真子组，所以倍数为一。$q=m+2$，$r=m+1$，$k=h$。连同 $m=3$ 的 II，恰得乙。重复的是两种同时出现的**不同真色**，各表内没有重复色名。

## 6　可直接判断的情形与界限

1. **超过一半。** 不可分且 $k\ge3$ 时，乙全部消失。甲只剩 $(k,q)=(3,5),(3,6),(3,7),(4,7),(4,8)$。其中 $\binom73/2^6=35/64>1/2$，此前口头漏列的 $(3,7)$ 已补入。没有假设实际表用遍全部 $k$ 元子集。
2. **超过八分之五。** 定理 4 两型的密度上限均不超过 $5/8$。由第 3 节的投影，每个不可再分组宽至多二。因此全图可染，并且缺行点旁任意一条边可取任意一个表内指定色，适用于任意 $k$。条件 $M>(5/8)2^{r-1}$ 也足够。五色的全部十张三表张成行和超平面，密度刚好 $5/8$。两表可只差任意一对色的替换，迫使等量分组将所有色放在同侧。把这些表放在十条不相交的边上就有可染实例。因此等号挡住的是分组保证，未反驳可染性。
3. **一般度数的用途。** 若已证明表长三至六的上述两型在任意普通可染图上可列表染色，则所有密度超过 $7/16$ 的实例都可染。把每组分到指定宽度的普通行后，可能只看到原表族的一部分。若要直接引用分类，应按列限制保留的允许表型处理，或对这些行重新分组。更直接地，可在分组后保留全体原边的限制表，以互不相交的孤立边补齐子图中缺失的表型，再用假设并删去这些补边。该条件性推论不覆盖低密度输入。
4. **三列表的交换约束。** 若图连通且每点至多四种真色，相邻两张不同的表只差一次换名。在色名上，把这种替换的两个名字连边。任一连通分量在每张表里的项数相同，因为沿原图线图的每一步都不改变此项数。若不可分，换名图必须连通。其生成树的 $q-1$ 个坐标差向量线性独立，故 $r=q$。这排除了乙，也说明此时低密度可能仅由全图色名多导致。四种三表 $abc,abd,acd,bcd$ 已经不可分，放在四边路上却可染。该例只说明分组法有边界。
5. **还缺什么。** 在上轮的真实余图上，找到一个能改变至少一条指定臂的完整解即可。尤其是三列表、全图四个真色且四种表都出现时，以上分组不能保证这样的解。当前没有一般图的共同换色证明，也没有满足全部条件的逐臂固定实例。单靠增加表型计数或扩大图阶不解除这一缺口。

### 6.1　用三个真色先染一整行也可能走不通

**方法反例，候选 C / V1。** 对每个距离下界 $R\ge2$，有一张满足上轮指定臂命题全部输入条件的三正则母图及删边余图 $Y$，全图只用四个真色。$Y$ 有一份指定臂两两异色的解，也有另一份解能改变其中一条指定臂。然而对 $Y$ 的**每一种**普通三边染色及其中**任意一行** $D$，如果先染完 $D$ 且每条余边至多损失一个不同的表内色，那么 $D$ 上必须用遍全部四个真色。

这里一行指同一普通行号的全部边。损失按被两端挡住的不同表内色计，同一颜色挡两次只算一次。若能做到每边损失至多一，剩下两行各边至少还有两项，定理 2 的单组证明就能收尾。因此这是一个确实足够但受限的首步。下面的例子没有排除首行用遍四色、允许某条余边只剩一项或从部分匹配起步的做法。

**局部约束。** 取一条边 $f$，它的两个端点各还有两条边，称为四条邻边。对其中三条邻边 $e$，从 $e$ 远离 $f$ 的端点各再引出两条边 $g_e,h_e$。这些远端都满度，六条后续边互异，均不接触 $f$，并且每条只与四条邻边中对应的一条相接。下文所用构件满足这些要求。令 $Q=\{1,2,3,4\}$。固定拟在首行省去的色 $t$，给 $f$ 和四条邻边同一张表 $P=Q\setminus\{t\}$。把 $P$ 的三色分别作为三条选中邻边的标记 $x_e$，令

$$
L(g_e)=L(h_e)=Q\setminus\{x_e\}.
$$

若 $f\in D$ 且 $D$ 想只用 $P$，设 $f$ 用 $x_e$。对应的 $e$ 不在 $D$，其远端的 $g_e,h_e$ 中恰有一条属于 $D$。这条边不能用 $x_e$，又不能用 $t$，故 $e$ 的表在两个端点失去两个不同的表内色。矛盾。论证只用普通行确定哪些边属于 $D$，实际颜色完全由列表决定。

**同时保证真实列表可染。** 先给全图一份用 $1,2,3$ 的参考普通染色，记 $f$ 的参考色为 $F$。在 $f$ 和四条邻边中，把参考色为 $t$ 的边改用 $4$。当 $t=4$ 时不用改。以下选择三条邻边及标记，并只在必要时给一条后续边改色。

- 若 $t=4$，在一端给两条邻边分别标它们的参考色，在另一端选一条标 $F$。只有最后一条的后续边中用 $F$ 的那条需要改成 $4$。
- 若 $t=F$，只有 $f$ 改成了 $4$。在一端给两条邻边分别标它们的参考色，在另一端选一条标 $4$。后续边均不改。
- 若 $t\in\{1,2,3\}\setminus\{F\}$，设剩余的参考色为 $s$。两端各有一条邻边从 $t$ 改成 $4$。选其中一条标 $4$。两条参考色为 $s$ 的邻边分别标 $s,F$。只有标 $F$ 的邻边后面原用 $F$ 的那条边需要改成 $4$。

三种情形都恰好标遍 $P$。原来带 $4$ 的边不存在，先改为 $4$ 的边属于一个匹配。若后续还改了一条边，它只接触对应的未改邻边，不接触任何先改为 $4$ 的边。由此得到一份全局解，未规定的边默认取表 $123$。多处采用这一设置时让所涉及的顶点集互不相交。

**把所有普通分解一起挡住。** 为独立复核，下面列出母图的全部构造。以 $K_4$ 的顶点 $u,w,v,z$ 为骨架。取五层。第一层的 $uw,uv$ 保留为直边，另四层的同名边组成各自的线路组，其他四条骨架边均各用全五层。设轮数 $N=\max(R,12)$。在每个组内，每轮按字典序走遍参加层的无序对，每对使用一个新四口件，两层各走一条线。每层从骨架边约定的起点出发，依顺序串起所有属于该层的线，最后接到终点。三条接触 $z$ 的骨架边都从 $z$ 出发。每件内较小层走 $a_1a_2a_3a_4$，较大层走 $b_2b_4b_1b_3$，再加四条 $a_i b_i$。每条线的两个端点各接一个外口，串联处的口边由前后两件共用。所得母图 $H$ 有 $20+416N$ 个顶点，简单、三正则。删去第一层的两条直边得 $Y$，下述 $u,w,v,z$ 均指第一层。

在任一普通三边染色中，每条线都传递同一个普通色。每个颜色在八个内点各出现一次，因而在四个口上出现偶数次。若一线两口异色，另一线必须用相同的一对色。将各线的两口分别接到两个新点并以第三色连接新点，就能三边染色 Petersen 图。该图不能这样染。具体地，每个完美匹配取奇数根辐条。取三根时，所余两个下标不可能在外圈和内星中都相邻。取五根不含圈边。只取第 $i$ 根时，两条剩余四点路的匹配唯一。五种单辐条类型每两种恰好共用一条圈边，且该边只属这两种类型。若五种类型在分解中次数为 $n_i$，则任意两项之和须为一，整数不可能。此传色证明适用于 $Y$，因为没有删除任何四口件的边。它只对普通三色使用。

取骨架普通染色 $uw=1,uv=2,uz=3$，对边同色，在五层复制。每一件的四口和 $a_2a_3,b_4b_1$ 用对应骨架色，剩余八圈交替用另两色。这给出所需参考染色。

在第一层从 $z$ 出发的每条线上，分别在第 $3,5,7,9$ 轮布置 $t=1,2,3,4$ 的局部约束。取当轮层对 $(1,2)$ 与 $(1,3)$ 两件之间的串联边作 $f$，即前件的 $a_4$ 到后件的 $a_1$。四条邻边的另一端分别为前件 $a_3,b_4$ 和后件 $a_2,b_1$。同件这两个点不相邻，所需后续边都在该件内部，满足上述接触限制。各处使用的件互异。任何普通三色分解在 $z$ 的三条边上必用遍三行。沿对应线传色可知，每行都含自己这条线上的四条 $f$。若首行只用至多三个真色，取缺失色 $t$，就在该处矛盾。所有四种三表都出现，因此此例确为第 4 节不可分的 I 型。

**指定臂与可变性。** 上述改动远离 $u,w$，它们的三条指定臂仍用表 $123$。在 $u$ 仅剩的一条臂参考色为 $3$，在 $w$ 两臂为 $2,3$。取 $u$ 臂的另一端上参考色为 $1$ 的边，单独给表 $134$，其余默认表不变。第一份解沿用刚才的局部改色，另把这条边改成 $4$，把 $u$ 臂改成 $1$。周围没有其他已改色边，所以正常，三臂色为 $1,2,3$。第二份解只把最后这两条边恢复到参考色，仍合法。两份解用同一套表。这说明即使首步处处受阻，也可以有指定臂换色。

**割与距离。** 各层骨架连通，非指定边的件连起各层。从 $u$ 到 $w$ 必须完整跨越至少一个骨架边的线路组。按组把起点标零、各轮内点标轮号、终点标 $N+1$，每条边的号差至多一，换层不改变轮号。删掉两条直边后，距离至少 $N+1$。

对 $H$ 中至多三条边的非空割，设 $l$ 条为线路边或直边，其余为辐条。至少两层没有线路边或直边穿割，称为整层。整层骨架各自同岸。若两个整层不同岸，非指定组的一件就要切四条辐条，故它们全在同岸。记对岸为 $U$。每条非直线路都在 $U$ 外有内点，因为它至少与一个参加本组的整层共件，而不可能在共件中断四根辐条。若 $U$ 有 $j$ 个旧点，则每条非直线路按其在 $U$ 的端点数至少付出同样多的线路割边。两条直边为森林，故 $j>0$ 时 $l\ge3j-2(j-1)=j+2$。只能 $j=1,l=3$，三条割边全在该旧点所在层。其他层都是整层，辐条未断，故这一层的内点也都不在 $U$。若 $j=0$，每条碰到 $U$ 的线路至少出两条割边，只能碰到一条线。线内每个属于 $U$ 的点还各断一根辐条，因此至多有一点。故母图无非平凡的三边及以下割。

这项反例只涉及一次选定整行的直接失色界。它没有否定按真色多轮调度，也没有证明某个实际全图无解。

## 7　查新、复核与适用边界

2026-12-26 联网检索 list edge coloring / colouring、一般猜想、单边请求、等量分组、不可分正则多重超图、线性空间与二进制立方体的交。兼查 arXiv、Palomar、期刊和仓库源码。部分 Crossref 请求返回 429。没有找到覆盖一般量词或可以直接代替上述分类证明的已核实结果。检索不穷尽，未判定首创性。

- [Füredi 1992 原文 §1](https://www.renyi.hu/`furedi/PUBS3/furedi_116_Indecomposable-regular-graphs-and-hypergraphs.pdf) 与[期刊记录](https://doi.org/10.1016/0012-365X(92)90590-C)用于识别第 4 节的等度多重超图分解。文中关于三均匀超图的专门界不能直接套给长度为三的列表，因为这里每种颜色的支撑大小可以不同。
- [立方体交数 Lemma 10](https://arxiv.org/html/1810.02729v1) 与[交模式 Theorem 3.1](https://arxiv.org/html/1712.01763v2)提供坐标投影与密度的背景。本文使用仿射包和等行和，§5 的补位计数与重数判定均已在文内推导，未把线性子空间交数的分类直接移植到此处。
- [请求列表染色稿 Theorem 1](https://arxiv.org/html/2611.34348v1)、[早期列表边染色工作](https://arxiv.org/abs/math/9906009)和[特殊图族预印本 v2](https://arxiv.org/abs/2608.22895v2)用于核对适用条件。没有从特定退化度、图族或请求比例推出本题中任一指定边的结论。
- 针对 §6.1 补查了 cubic perfect matching、two colors、[有界调色板](https://arxiv.org/abs/1507.03495v2) 与[多极子奇偶约束](https://arxiv.org/html/1308.0480)。沿用项目上轮分层母图。失色按不同色名计，与 `STRIKE_TASK_03_RESULT.md` 的纠正一致。该稿处理固定秩调度，本节单独检查一次整行。
- [Palomar](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)、[在线反例的固定版 Lean 源码](https://raw.githubusercontent.com/truth-mines/online-list-edge-colouring-counterexample/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)、[Galvin 定向](https://arxiv.org/html/1508.01820v1)与 [DP 版本](https://arxiv.org/abs/1705.04883)用于核对三道屏障。没有重编译外部工程。
- [公开 Lean 题面](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean)仍有占位。[R3](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/wpc-list-edge-colouring-conjecture.R3.lean)仍需支持分量假设。本轮实际编译使用项目原规格，未引入该假设。
- 三列表的恰一命中与两型沿用 B 组旧稿。本轮增量是任意参数的组合归约、缺行点指定色、任意表长的四行分解和密度判别。原项目的局部并集归约作为源码依赖收录。上轮从坏图构造指定臂的手证仅用于解释应用，没有充当本轮定理 1 至 4 的证明前提。

**核验范围。** Lean 4.35.0，mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。`target_iff_remaining` 的左端直接引用项目原规格，右端把局部上界及不可分同时加于同一图表。`avoid` 需要严格更小的所有参数，`avoidThree` 不需要。`prescribe` 只收一个请求。新模块九项 `#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`。未用额外公理或占位。第 3 至 6 节为手证，未通过 Lean 或独立外审。

## 附录 A　如何从本文件复核

在已有上述版本的 mathlib 工程中，用以下 PowerShell 代码从交付稿提取三个模块。将第一行路径改为保存位置。新建临时目录，不覆盖旧源文件。若命令失败或超时则本次复核未通过，不能据此宣称数学命题错误。

```powershell
$file = (Resolve-Path -LiteralPath '.\LECC_PALETTE_BLOCKS.md').Path
$src = Join-Path ([IO.Path]::GetTempPath()) ('lecc-' + [guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $src | Out-Null
$md = [IO.File]::ReadAllText($file).Replace("`r","")
$rx = '(?ms)^### (\w+\.lean)\n\n\x60\x60\x60lean\n(.*?)^\x60\x60\x60'
$parts = [regex]::Matches($md,$rx)
if ($parts.Count -ne 3) { throw 'source count' }
foreach ($part in $parts) {
  [IO.File]::WriteAllText((Join-Path $src $part.Groups[1].Value),$part.Groups[2].Value,[Text.UTF8Encoding]::new($false))
}
$env:LEAN_PATH=$src
Set-Location -LiteralPath '<mathlib>'
foreach ($name in 'GeneralListEdgeColoringSpec','LocalStar','PaletteBlocks') {
  lake env lean -R "$src" -o "$src\$name.olean" "$src\$name.lean"
  if ($LASTEXITCODE -ne 0) { throw $name }
}
```

## 附录 B　小规模算术对照

四个位置只有十五种非空支撑，按位置掩码 $1,2,4,8$ 相加编码。本轮探索曾用 Z3 5.5.0 对每个掩码设非负整数重数，要求四行等度且度正。每取一个解就禁止其逐项上闭包，最终去掉非极小解，得到 42 个极小模式。该探索不作为不可行性证书。下面给出实际执行的 Python 3.11.1 标准库复核。宽度上限三来自第 4 节的手证。按非降掩码加入支撑，行剩余次数不为负且最后全零，逐次删除含较小等度子组者。有限对照不能自行证明更高宽度不存在。

保存代码为 `check.py` 后运行 `python check.py`。参数清单与第 5 节一致。宽一、二、三的极小模式数依次为 15、22、5。最后五个分别为 II 的四种中心位置与 I。检验不涉及图阶。

```python
from math import comb
from fractions import Fraction as F
def C(m,h):
    return comb(m,h) if 0<=h<=m else 0
def shape(m,h):
    return C(m,h)+C(m,h-2)
limit=F(7,16)
ordinary=[(k,q) for k in range(3,8) for q in range(k+1,15)
          if F(C(q,k),2**(q-1))>limit]
heavy=[(m,h) for m in range(3,8) for h in range(2,m+1)
       if F(shape(m,h),2**m)>limit]
assert ordinary==[(3,4),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),
                  (5,9),(5,10),(5,11),(6,11),(6,12)]
assert heavy==[(3,2),(3,3),(4,3),(5,3),(5,4),(6,4)]
assert [(k,q) for k,q in ordinary if C(q,k)>2**(q-2)]==[
       (3,5),(3,6),(3,7),(4,7),(4,8)]
for m,h in heavy:
    N=shape(m,h)
    assert 4*min(C(m,h),C(m,h-2),shape(m-2,h-1))>=N
print('ordinary',ordinary)
print('one repeated pair',heavy)
print('max at m=7',max(F(shape(7,h),128) for h in range(10)))
print('max at q=13',F(C(13,6),2**12))

# Generate regular multisets on four labeled positions. Covers degrees 1..3.
from collections import Counter
def generate(res, first=1):
    if not any(res):
        yield ()
        return
    for a in range(first,16):
        r=tuple(res[i]-((a>>i)&1) for i in range(4))
        if min(r)>=0:
            for tail in generate(r,a):
                yield (a,)+tail
atoms=[]
for k in (1,2,3):
    new=[Counter(a) for a in generate((k,)*4)
         if not any(b<=Counter(a) for b in atoms)]
    print('degree',k,len(new))
    if k==3:
        print([sorted(s.elements()) for s in new])
    atoms.extend(new)
assert len(atoms)==42
```

### 母图实例的见证检查

以下代码按 §6.1 的构造取 $N=12$，使用从零开始的层号。保存为 `witness.py`，以 Python 3.11.1 运行 `python witness.py`。实测输出 `5012 7518 7516 84 12`，依次为点数、母图边数、余图边数、删边后两点距离、局部约束处数。指定臂依次为 `[1, 2, 3]` 和 `[3, 2, 3]`。同时检查简单性、普通分解、所用邻接关系、表约束、两份完整解与连通性。无小割和所有普通行上的断言由正文证明，程序没有遍历所有割或所有分解。

```python
from itertools import combinations
from collections import deque
N=12
u,w,v,z=0,1,2,3
I=[[] for _ in range(20)]
edges=[]
c=[]
def put(a,b,col):
    i=len(c)
    edges.append((a,b))
    c.append(col)
    I[a].append(i)
    I[b].append(i)
    return i
cut={put(u,w,1),put(u,v,2)}
traps=[]
for start,end,col in [(z,u,3),(z,w,2),(z,v,1),(w,v,3),(u,w,1),(u,v,2)]:
    layers=range(1 if start==u else 0,5)
    last={i:start+4*i for i in layers}
    aux=sorted({1,2,3}-{col})
    for j in range(1,N+1):
        for i,l in combinations(layers,2):
            a,b,d,e,p,q,r,s=range(len(I),len(I)+8) # a1..4 and b1..4
            I.extend([] for _ in range(8))
            f=put(last[i],a,col)
            put(last[l],q,col)
            last[i],last[l]=e,r
            put(b,d,col)
            put(s,p,col)
            cycle=[a,b,q,s,e,d,r,p,a]
            for h in range(8):
                put(cycle[h],cycle[h+1],aux[h%2])
            if start==z and (i,l)==(0,2) and j in (3,5,7,9):
                traps.append((f,(j-1)//2))
    for i in layers:
        put(last[i],end+4*i,col)
assert len(I)==20+416*N and len(c)*2==3*len(I) and len(traps)==12
assert all(a!=b for a,b in edges)
assert len({frozenset(ab) for ab in edges})==len(c)
assert all(len(row)==3 and {c[i] for i in row}=={1,2,3} for row in I)
def other(i,a):
    x,y=edges[i]
    assert a in (x,y)
    return x+y-a
Q={1,2,3,4}
L=[{1,2,3} for _ in c]
psi=c.copy()
seen=set()
for f,t in traps:
    A,B=edges[f]
    left,right=[[i for i in I[a] if i!=f] for a in (A,B)]
    E=left+right
    F=c[f]
    for i in [f]+E:
        L[i]=Q-{t}
        if c[i]==t:
            psi[i]=4
    if t in (4,F):
        marks=[(i,c[i]) for i in left]+[(right[0],F if t==4 else 4)]
    else:
        x,y=[i for i in E if c[i]!=t]
        marks=[(next(i for i in E if c[i]==t),4),(x,c[x]),(y,F)]
    assert {x for i,x in marks}==L[f] and len({i for i,x in marks})==3
    region={f,*E}
    for i,x in marks:
        a=other(i,A if i in left else B)
        tail=set(I[a])-{i}
        assert len(tail)==2 and not region & tail
        for h in tail:
            assert set(I[other(h,a)]).isdisjoint(E)
            L[h]=Q-{x}
            if c[h]==x:
                psi[h]=4
        region.update(tail)
    occupied={p for i in region for p in edges[i]}
    assert not occupied & seen
    seen.update(occupied)
arms=[i for a in (u,w) for i in I[a] if i not in cut]
a=arms[0]
b=next(i for i in I[other(a,u)] if c[i]==1)
L[b]={1,3,4}
phi=psi.copy()
phi[b],phi[a]=4,1
assert {frozenset(L[i]) for i in range(len(c)) if i not in cut}=={
    frozenset(Q-{x}) for x in Q}
assert all(L[i]=={1,2,3} for i in arms)
for sol in (phi,psi):
    assert all(sol[i] in L[i] for i in range(len(c)) if i not in cut)
    for row in I:
        rr=set(row)-cut
        assert len({sol[i] for i in rr})==len(rr)
assert len({phi[i] for i in arms})==3 and phi[a]!=psi[a]
dist={u:0}
work=deque([u])
while work:
    x=work.popleft()
    for i in set(I[x])-cut:
        y=other(i,x)
        if y not in dist:
            dist[y]=dist[x]+1
            work.append(y)
assert len(dist)==len(I) and dist[w]>=N+1
print(len(I),len(c),len(c)-2,dist[w],len(traps))
print([phi[i] for i in arms],[psi[i] for i in arms])
```

## 附录 C　未用于证明的探索记录

前期还试过寻找一个带三个外口的小构件，以替代把两类三表直接接到同一点的做法。以下是当时的探索程序。输入是图谱生成的普通三可染母图删一个点，内部每条边从四个色名中禁一个，三口按代码所列的表和禁止组合测试。找到候选也还须检查是否有需要的正向扩张和全局读回。探索预算 45 秒，超时视为未知。对 $n=1,3,5$ 观察到的带端口代表数分别为 1、4、22，未获得可用构件。$n=7$ 需要八点母图，超出 `graph_atlas_g` 的七点上限，实际覆盖为零。没有一般不存在性结论。此项没有作为第 4 节消去 II 的理由。

环境为 Python 3.11.1、NetworkX 3.6.1、python-sat 1.9.dev27。可保存为 `ports.py` 后运行 `python ports.py`。仅保留原探索入口，主结论无须运行此程序。

```python
from itertools import product,combinations,permutations
from pysat.solvers import Solver
import networkx as nx
from time import monotonic
t=monotonic()
def solve(n,edges,ps,P,h,tag,eq):
 # All possible internal three-list assignments over 4 names.
 m=len(edges)
 S=Solver(name='cadical195')
 for i in range(m):
  S.add_clause([4*i+j+1 for j in range(4)])
  for a,b in combinations(range(4),2): S.add_clause([-4*i-a-1,-4*i-b-1])
 bad=[(x,y,z) for x,y,z in product(P,P,range(3)) if (x==y and (eq or x==h)) or (x==h and z==tag[0]) or (y==h and z==tag[1])]
 def find(bans,ports):
  used=[0]*n
  for a,c in zip(ps,ports):
   if used[a]>>c&1:return
   used[a]|=1<<c
  def dfs(i):
   if i==m:return []
   a,b=edges[i]
   left=15&~(used[a]|used[b]|(1<<bans[i]))
   while left:
    f=left&-left
    left-=f
    used[a]^=f;used[b]^=f
    sub=dfs(i+1)
    used[a]^=f;used[b]^=f
    if sub is not None:return [f.bit_length()-1]+sub
  return dfs(0)
 it=0
 while S.solve():
  it+=1
  bans=[(i-1)%4 for i in S.get_model() if 0<i<=4*m]
  found=0
  for p in bad:
   ass=find(bans,p)
   if ass is not None:
    S.add_clause([4*i+j+1 for i,j in enumerate(ass)])
    found+=1
  if not found:
   print("FOUND",eq,n,edges,ps,P,h,tag,bans,[p for p in product(P,P,range(3)) if find(bans,p)!=None],flush=True)
   S.delete()
   return True
  if it%100==0 and monotonic()-t>45: raise TimeoutError
 S.delete()
 return False
for eq in [True,False]:
 for n in [1,3,5,7]:
  opts=[]
  for G in nx.graph_atlas_g():
   if len(G)!=n+1 or max(dict(G.degree()).values())>3 or not nx.is_connected(G): continue
   if G.number_of_edges()<(3*(n+1)//2)-3: continue
   d=[v for v in G for _ in range(3-G.degree(v))]
   for rest in combinations(list(G.edges())+list(G.edges()),len(d)//2):
    edges=list(G.edges())+list(rest)
    if sorted(x for a in rest for x in a)!=d:continue
    used=[0]*(n+1)
    def ordinary(i):
     if i==len(edges):return True
     a,b=edges[i]
     for l in (1,2,4):
      if l&(used[a]|used[b]):continue
      used[a]^=l;used[b]^=l
      if ordinary(i+1):return True
      used[a]^=l;used[b]^=l
     return False
    if not ordinary(0):continue
    for j in G:
     core=[(a-(a>j),b-(b>j)) for a,b in edges if j not in (a,b)]
     root=[a+b-j-(a+b-j>j) for a,b in edges if j in (a,b)]
     for ps in set(permutations(root)):
      H=nx.MultiGraph()
      H.add_nodes_from(range(n));H.add_edges_from(core)
      if not nx.is_connected(H):continue
      for i,u in enumerate(ps):H.add_edge(u,n+i)
      for u in H:H.nodes[u]['role']=max(0,u-n+1)
      if any(nx.is_isomorphic(H,I,node_match=lambda a,b:a==b) for I in opts):continue
      opts.append(H)
      for P,h in [(range(3),0),(range(3),2),([0,1,3],0),([0,1,3],3),([0,2,3],0),([0,2,3],2),([0,2,3],3)]:
       if solve(n,core,ps,tuple(P),h,(0,1),eq):raise SystemExit
      if monotonic()-t>45:raise TimeoutError
  print(eq,n,len(opts),monotonic()-t,flush=True)
```

## 附录 D　三个 Lean 模块的完整源码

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

### PaletteBlocks.lean

```lean
import LocalStar
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod

/-!
A block contains at most two ordinary rows. Its real colours may be
different on every edge. The graph and adjacency are the original LECC ones.
-/
open LECC.General Finset
open scoped Classical
namespace LECC.PaletteBlocks
noncomputable section
variable {V E : Type} {g : E → Sym2 V} {c : E → ℕ} {W : Finset ℕ}
  {L : E → Finset ℕ} {S : Finset E}

def nb (g : E → Sym2 V) (S : Finset E) (e : E) : Finset E :=
  S.filter (Adj g e)

theorem mem_nb {i j : E} : j ∈ nb g S i ↔ j ∈ S ∧ Adj g i j :=
  mem_filter

theorem rev {i j : E} (h : Adj g i j) : Adj g j i := by
  obtain ⟨ne,u,hi,hj⟩ := h
  exact ⟨ne.symm,u,hj,hi⟩

theorem atEnd (hc : Proper g c) (cw : ∀ i ∈ S, c i ∈ W) (bw : W.card ≤ 2)
    {i : E} (hi : i ∈ S) (v : V) :
    ((nb g S i).filter fun j => v ∈ g j).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨hna,va⟩ := mem_filter.mp ha
  obtain ⟨hnb,vb⟩ := mem_filter.mp hb
  obtain ⟨sa,ia⟩ := mem_nb.mp hna
  obtain ⟨sb,ib⟩ := mem_nb.mp hnb
  have small : (W.erase (c i)).card ≤ 1 := by
    have := card_erase_lt_of_mem (cw i hi)
    omega
  have eq := card_le_one.mp small (c a) (mem_erase.mpr ⟨(hc i a ia).symm,cw a sa⟩)
    (c b) (mem_erase.mpr ⟨(hc i b ib).symm,cw b sb⟩)
  by_contra ne
  exact hc a b ⟨ne,v,va,vb⟩ eq

theorem twoNbr (hc : Proper g c) (cw : ∀ i ∈ S, c i ∈ W) (bw : W.card ≤ 2)
    {i : E} (hi : i ∈ S) : (nb g S i).card ≤ 2 := by
  obtain ⟨⟨v,w⟩,h⟩ := Sym2.mk_surjective (g i)
  change s(v,w) = g i at h
  let A (x : V) := (nb g S i).filter fun j => x ∈ g j
  have sub : nb g S i ⊆ A v ∪ A w := by
    intro j hj
    obtain ⟨_,_,u,hu,uj⟩ := mem_nb.mp hj
    rw [← h,Sym2.mem_iff] at hu
    rcases hu with rfl | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,uj⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,uj⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (atEnd hc cw bw hi v) (atEnd hc cw bw hi w)))

theorem leaf (hc : Proper g c) (cw : ∀ i ∈ S, c i ∈ W) (bw : W.card ≤ 2)
    {i : E} (hi : i ∈ S) {v : V} (vi : v ∈ g i)
    (solo : ∀ j ∈ S, v ∈ g j → j = i) : (nb g S i).card ≤ 1 := by
  let w := Sym2.Mem.other vi
  have sub : nb g S i ⊆ (nb g S i).filter fun j => w ∈ g j := by
    intro j hj
    obtain ⟨sj,ne,u,hu,uj⟩ := mem_nb.mp hj
    rw [← Sym2.other_spec vi,Sym2.mem_iff] at hu
    rcases hu with rfl | eq
    · exact (ne (solo j sj uj).symm).elim
    · exact mem_filter.mpr ⟨hj,by change u = w at eq; subst u; exact uj⟩
  exact (card_le_card sub).trans (atEnd hc cw bw hi w)

def Good (g : E → Sym2 V) (L : E → Finset ℕ) (S : Finset E) (f : E → ℕ) : Prop :=
  (∀ i ∈ S, f i ∈ L i) ∧ ∀ i ∈ S, ∀ j ∈ S, Adj g i j → f i ≠ f j

/-- Adjacent identical lists can use the ordinary row number in one fixed ordering. -/
theorem flat (hc : Proper g c) (cw : ∀ i ∈ S, c i ∈ W)
    (size : ∀ i ∈ S, (L i).card = W.card)
    (same : ∀ i ∈ S, ∀ j ∈ S, Adj g i j → L i = L j) :
    ∃ f, Good g L S f := by
  let ord (T : Finset ℕ) (h : T.card = W.card) : ↥W ≃ ↥T :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,h])
  let f (i : E) := if h : i ∈ S then
    (ord (L i) (size i h) ⟨c i,cw i h⟩).val else 0
  refine ⟨f,?_,?_⟩
  · intro i hi
    simp only [f,dite_eq_left hi]
    exact Subtype.property _
  · intro i hi j hj ij eq
    simp only [f,dite_eq_left hi,dite_eq_left hj] at eq
    have aux : ∀ (T U : Finset ℕ) (ht : T.card = W.card) (hu : U.card = W.card),
        T = U → (ord T ht ⟨c i,cw i hi⟩).val = (ord U hu ⟨c j,cw j hj⟩).val → False := by
      rintro T U ht hu rfl he
      exact hc i j ij (congrArg Subtype.val ((ord T ht).injective (Subtype.ext he)))
    exact aux _ _ (size i hi) (size j hj) (same _ hi _ hj ij) eq

/-- A two-row graph is colourable even with a request on one edge
having at most one neighbour in this block. -/
theorem block (hc : Proper g c) (bw : W.card ≤ 2)
    (S : Finset E) (cw : ∀ i ∈ S, c i ∈ W) (size : ∀ i ∈ S, (L i).card = W.card)
    (R : Finset E) (small : R.card ≤ 1) (p : ℕ)
    (req : ∀ i ∈ R, i ∈ S ∧ (nb g S i).card ≤ 1 ∧ p ∈ L i) :
    ∃ f, Good g L S f ∧ ∀ i ∈ R, f i = p := by
  induction S using Finset.strongInductionOn generalizing R p with
  | _ S ih =>
    let blockers (i : E) (x : ℕ) := (nb g S i).filter fun j => x ∈ L j
    by_cases pivot : ∃ i ∈ S, ∃ x ∈ L i, (blockers i x).card ≤ 1 ∧
        ∀ j ∈ R, j = i ∧ x = p
    · obtain ⟨i,hi,x,hx,few,rq⟩ := pivot
      let B := blockers i x
      have bn (j : E) (hj : j ∈ B) : j ∈ S ∧ Adj g i j :=
        mem_nb.mp (mem_filter.mp hj).1
      have on (j : E) (hj : j ∈ B) : j ∈ S.erase i ∧ (nb g (S.erase i) j).card ≤ 1 := by
        obtain ⟨sj,ij⟩ := bn j hj
        have less : nb g (S.erase i) j ⊆ (nb g S j).erase i := by
          intro a ha
          obtain ⟨es,ja⟩ := mem_nb.mp ha
          exact mem_erase.mpr ⟨(mem_erase.mp es).1,mem_nb.mpr ⟨(mem_erase.mp es).2,ja⟩⟩
        have hi' : i ∈ nb g S j := mem_nb.mpr ⟨hi,rev ij⟩
        have h1 := (card_le_card less).trans_lt (card_erase_lt_of_mem hi')
        have h2 := twoNbr hc cw bw sj
        exact ⟨mem_erase.mpr ⟨ij.1.symm,sj⟩,by omega⟩
      have pick : ∃ y, ∀ j ∈ B, y ∈ L j ∧ y ≠ x := by
        by_cases b : B.Nonempty
        · obtain ⟨j,hj⟩ := b
          obtain ⟨sj,ij⟩ := bn j hj
          have large : ({x} : Finset ℕ).card < (L j).card := by
            rw [card_singleton,size j sj]
            exact one_lt_card.mpr ⟨_,cw i hi,_,cw j sj,hc i j ij⟩
          obtain ⟨y,hy,yx⟩ := exists_mem_notMem_of_card_lt_card large
          refine ⟨y,fun a ha => ?_⟩
          have eq : a = j := card_le_one.mp few a ha j hj
          subst a
          exact ⟨hy,fun h => yx (mem_singleton.mpr h)⟩
        · exact ⟨0,fun j hj => (b ⟨j,hj⟩).elim⟩
      obtain ⟨y,hy⟩ := pick
      obtain ⟨f,⟨ins,prop⟩,fr⟩ := ih (S.erase i) (erase_ssubset hi)
        (fun j hj => cw j (mem_erase.mp hj).2) (fun j hj => size j (mem_erase.mp hj).2)
        B few y (fun j hj => ⟨(on j hj).1,(on j hj).2,(hy j hj).1⟩)
      have safe (j : E) (sj : j ∈ S) (ij : Adj g i j) : f j ≠ x := by
        intro eq
        have xj : x ∈ L j := eq ▸ ins j (mem_erase.mpr ⟨ij.1.symm,sj⟩)
        have bj : j ∈ B := mem_filter.mpr ⟨mem_nb.mpr ⟨sj,ij⟩,xj⟩
        exact (hy j bj).2 ((fr j bj).symm.trans eq)
      refine ⟨fun j => if j = i then x else f j,⟨?_,?_⟩,?_⟩
      · intro a sa
        change (if a = i then x else f a) ∈ L a
        split
        · subst a; exact hx
        · rename_i ne; exact ins a (mem_erase.mpr ⟨ne,sa⟩)
      · intro a sa b sb ab
        by_cases ai : a = i
        · subst a
          simpa [ab.1.symm] using (safe b sb ab).symm
        by_cases bi : b = i
        · subst b
          simpa [ai] using safe a sa (rev ab)
        simpa [ai,bi] using prop a (mem_erase.mpr ⟨ai,sa⟩) b (mem_erase.mpr ⟨bi,sb⟩) ab
      · intro j hj
        simp [(rq j hj).1,(rq j hj).2]
    · have empty (i : E) (ri : i ∈ R) : False := by
        obtain ⟨hi,low,pi⟩ := req i ri
        exact pivot ⟨i,hi,p,pi,(card_filter_le _ _).trans low,
          fun j rj => ⟨card_le_one.mp small j rj i ri,rfl⟩⟩
      have same : ∀ i ∈ S, ∀ j ∈ S, Adj g i j → L i = L j := by
        intro i hi j hj ij
        apply eq_of_subset_of_card_le _ (by rw [size i hi,size j hj])
        intro x xi
        by_contra xj
        have sub : blockers i x ⊆ (nb g S i).erase j := by
          intro a ha
          obtain ⟨na,xa⟩ := mem_filter.mp ha
          exact mem_erase.mpr ⟨fun eq => xj (eq ▸ xa),na⟩
        have less := (card_le_card sub).trans_lt (card_erase_lt_of_mem (mem_nb.mpr ⟨hj,ij⟩))
        have up := twoNbr hc cw bw hi
        exact pivot ⟨i,hi,x,xi,by omega,fun a ra => (empty a ra).elim⟩
      obtain ⟨f,hf⟩ := flat hc cw size same
      exact ⟨f,hf,fun i ri => (empty i ri).elim⟩

/-- Group the ordinary row labels by r and the actual colour names by q.
Only labels in W occur. Every edge has the right number of entries per group.
The requested edge i is alone in its group at v. -/
theorem glue [Fintype E] {I : Type} (r q : ℕ → I)
    (hc : Proper g c) (cw : ∀ j, c j ∈ W)
    (width : ∀ t, (W.filter (fun z => r z = t)).card ≤ 2)
    (counts : ∀ t j, ((L j).filter (fun x => q x = t)).card =
      (W.filter (fun z => r z = t)).card)
    {i : E} {v : V} (vi : v ∈ g i) {x : ℕ} (xi : x ∈ L i)
    (agree : r (c i) = q x)
    (free : ∀ j, v ∈ g j → r (c j) = q x → j = i) :
    ∃ f, Proper g f ∧ (∀ j, f j ∈ L j) ∧ f i = x := by
  let D (t : I) := W.filter fun z => r z = t
  let A (t : I) := univ.filter fun j : E => r (c j) = t
  let M (t : I) (j : E) := (L j).filter fun z => q z = t
  let R (t : I) := ({i} : Finset E).filter fun _ => t = q x
  have rows (t : I) (j : E) (sj : j ∈ A t) : c j ∈ D t :=
    mem_filter.mpr ⟨cw j,(mem_filter.mp sj).2⟩
  have sz (t : I) (j : E) (_ : j ∈ A t) : (M t j).card = (D t).card := counts t j
  have on (j : E) : j ∈ A (r (c j)) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have requests (t : I) (j : E) (jr : j ∈ R t) :
      j ∈ A t ∧ (nb g (A t) j).card ≤ 1 ∧ x ∈ M t j := by
    obtain ⟨h,rfl⟩ := mem_filter.mp jr
    obtain rfl := mem_singleton.mp h
    have inside : j ∈ A (q x) := mem_filter.mpr ⟨mem_univ _,agree⟩
    exact ⟨inside,leaf hc (rows _) (width _) inside vi
      (fun a ha va => free a va (mem_filter.mp ha).2),mem_filter.mpr ⟨xi,rfl⟩⟩
  have each (t : I) : ∃ f, Good g (M t) (A t) f ∧ ∀ j ∈ R t, f j = x :=
    block hc (width t) (A t) (rows t) (sz t) (R t)
      ((card_filter_le _ _).trans (by simp)) x (requests t)
  choose F good hits using each
  let f (j : E) := F (r (c j)) j
  have color (j : E) : f j ∈ L j ∧ q (f j) = r (c j) :=
    mem_filter.mp ((good _).1 j (on j))
  refine ⟨f,?_,fun j => (color j).1,hits _ _ (mem_filter.mpr ⟨mem_singleton_self _,agree⟩)⟩
  intro j h jh eq
  have same : r (c j) = r (c h) :=
    (color j).2.symm.trans ((congrArg q eq).trans (color h).2)
  change F (r (c j)) j = F (r (c h)) h at eq
  rw [← same] at eq
  exact (good _).2 j (on j) h (mem_filter.mpr ⟨mem_univ _,same.symm⟩) jh eq

/-- If the true-colour partition is balanced, we can use the list at
the requested edge as the ordinary row alphabet, including its missing row. -/
theorem prescribe [Fintype E] {I : Type} {k : ℕ} (q : ℕ → I)
    (hc : Proper g c) (ck : ∀ j, c j < k)
    (size : ∀ j, (L j).card = k)
    (width : ∀ t j, ((L j).filter (fun z => q z = t)).card ≤ 2)
    (balanced : ∀ t a b, ((L a).filter (fun z => q z = t)).card =
      ((L b).filter (fun z => q z = t)).card)
    {i : E} {v : V} (vi : v ∈ g i) {x : ℕ} (xi : x ∈ L i)
    {m : ℕ} (mk : m < k) (miss : ∀ j, v ∈ g j → c j ≠ m) :
    ∃ f, Proper g f ∧ (∀ j, f j ∈ L j) ∧ f i = x := by
  let p : E → Fin k := fun j => ⟨c j,ck j⟩
  let d : Fin k := ⟨m,mk⟩
  let a : ↥(L i) := ⟨x,xi⟩
  let U := (L i).filter (fun z => q z = q x)
  have alt : ∃ b : ↥(L i), b ≠ a ∧
      ∀ y : ↥(L i), q y.val = q x → y = a ∨ y = b := by
    have big : 1 < (L i).card := by
      rw [size i,← card_range k]
      exact one_lt_card.mpr ⟨_,mem_range.mpr (ck i),_,mem_range.mpr mk,miss i vi⟩
    by_cases extra : ∃ y ∈ U, y ≠ x
    · obtain ⟨y,yu,ne⟩ := extra
      have xu : x ∈ U := mem_filter.mpr ⟨xi,rfl⟩
      have pair : ({y,x} : Finset ℕ) = U :=
        eq_of_subset_of_card_le (by
          intro z hz
          rcases mem_insert.mp hz with rfl | h
          · exact yu
          · rw [mem_singleton] at h
            exact h.symm ▸ xu)
          (by rw [card_pair ne]; exact width (q x) i)
      refine ⟨⟨y,(mem_filter.mp yu).1⟩,fun eq => ne (congrArg Subtype.val eq),?_⟩
      intro z hz
      have zu : z.val ∈ U := mem_filter.mpr ⟨z.property,hz⟩
      rw [← pair,mem_insert,mem_singleton] at zu
      exact zu.elim (fun h => Or.inr (Subtype.ext h)) (fun h => Or.inl (Subtype.ext h))
    · obtain ⟨y,hy,ne⟩ := exists_mem_notMem_of_card_lt_card
        (show ({x} : Finset ℕ).card < (L i).card by simpa using big)
      refine ⟨⟨y,hy⟩,fun eq => ne (mem_singleton.mpr (congrArg Subtype.val eq)),?_⟩
      intro z hz
      exact Or.inl (Subtype.ext (by_contra fun bad =>
        extra ⟨z.val,mem_filter.mpr ⟨z.property,hz⟩,bad⟩))
  obtain ⟨b,ba,cover⟩ := alt
  let iso : Fin k ≃ ↥(L i) := (Fintype.equivFinOfCardEq
    ((Fintype.card_coe _).trans (size i))).symm
  let first := iso.trans (Equiv.swap (iso (p i)) a)
  have fi : first (p i) = a := Equiv.swap_apply_left _ _
  have pm : p i ≠ d := fun eq => miss i vi (congrArg Fin.val eq)
  have ad : a ≠ first d := fun eq => pm (first.injective (fi.trans eq))
  let both := first.trans (Equiv.swap (first d) b)
  have bi : both (p i) = a := by
    change Equiv.swap (first d) b (first (p i)) = a
    rw [fi,Equiv.swap_apply_of_ne_of_ne ad ba.symm]
  have bd : both d = b := Equiv.swap_apply_left _ _
  let h (j : E) := (both (p j)).val
  have hh : Proper g h := by
    intro j l jl eq
    exact hc j l jl (congrArg Fin.val (both.injective (Subtype.ext eq)))
  refine glue (W := L i) q q hh (fun j => (both (p j)).property) (fun t => width t i)
    (fun t j => balanced t j i) vi xi (by simp [h,bi,a]) ?_
  intro j vj agree
  rcases cover (both (p j)) agree with ha | hb
  · by_contra ne
    exact hc j i ⟨ne,v,vj,vi⟩ (congrArg Fin.val (both.injective (ha.trans bi.symm)))
  · exact (miss j vj (congrArg Fin.val (both.injective (hb.trans bd.symm)))).elim


/-- With no request, no missing ordinary row is needed. -/
theorem colorBlocks [Fintype E] {I : Type} {k : ℕ} (q : ℕ → I)
    (hc : Proper g c) (ck : ∀ j, c j < k)
    (size : ∀ j, (L j).card = k)
    (width : ∀ t j, ((L j).filter (fun z => q z = t)).card ≤ 2)
    (balanced : ∀ t a b, ((L a).filter (fun z => q z = t)).card =
      ((L b).filter (fun z => q z = t)).card) :
    ∃ f, Proper g f ∧ (∀ j, f j ∈ L j) := by
  by_cases ne : Nonempty E
  · obtain ⟨i⟩ := ne
    let iso : Fin k ≃ ↥(L i) := (Fintype.equivFinOfCardEq
      ((Fintype.card_coe _).trans (size i))).symm
    let h (j : E) := (iso ⟨c j,ck j⟩).val
    have hh : Proper g h := by
      intro j l jl eq
      exact hc j l jl (congrArg Fin.val
        (iso.injective (Subtype.ext (show h j = h l from eq))))
    let D (t : I) := (L i).filter fun z => q z = t
    let A (t : I) := univ.filter fun j : E => q (h j) = t
    let M (t : I) (j : E) := (L j).filter fun z => q z = t
    have on (j : E) : j ∈ A (q (h j)) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have each (t : I) : ∃ f, Good g (M t) (A t) f := by
      have rows (j : E) (sj : j ∈ A t) : h j ∈ D t :=
        mem_filter.mpr ⟨(iso ⟨c j,ck j⟩).property,(mem_filter.mp sj).2⟩
      obtain ⟨f,hf,_⟩ := block (L := M t) hh (width t i) (A t) rows
        (fun j _ => balanced t j i) ∅ (by simp) 0 (by simp)
      exact ⟨f,hf⟩
    choose F good using each
    let f (j : E) := F (q (h j)) j
    have color (j : E) : f j ∈ L j ∧ q (f j) = q (h j) :=
      mem_filter.mp ((good _).1 j (on j))
    refine ⟨f,?_,fun j => (color j).1⟩
    intro j l jl eq
    have same : q (h j) = q (h l) :=
      (color j).2.symm.trans ((congrArg q eq).trans (color l).2)
    change F (q (h j)) j = F (q (h l)) l at eq
    rw [← same] at eq
    exact (good _).2 j (on j) l (mem_filter.mpr ⟨mem_univ _,same.symm⟩) jl eq
  · exact ⟨c,hc,fun j => (ne ⟨j⟩).elim⟩

open LECC.LocalStar

theorem smallDegree (k : ℕ) (hk : k ≤ 2) : AtDegree k := by
  intro V E inst g _ c hc ck L lk
  obtain ⟨f,⟨ins,pr⟩,_⟩ := block (L := L) (W := range k) hc
    (by simpa using hk) univ (fun j _ => mem_range.mpr (ck j))
    (fun j _ => by rw [lk,card_range]) ∅ (by simp) 0 (by simp)
  exact ⟨f,fun i j => pr i (mem_univ i) j (mem_univ j),fun j => ins j (mem_univ j)⟩

/-- A proper subset of true colours cutting every list in the same positive size. -/
def Split (k : ℕ) (L : E → Finset ℕ) : Prop :=
  ∃ (P : Finset ℕ) (a : ℕ), 0 < a ∧ a < k ∧ ∀ e, (L e ∩ P).card = a

theorem useSplitOrdered [Fintype E] {k : ℕ} (smaller : ∀ i < k, AtDegree i)
    (nl : ∀ e, ¬ (g e).IsDiag) (hc : Proper g c) (ck : ∀ e, c e < k)
    (lk : ∀ e, (L e).card = k) {P : Finset ℕ} {a : ℕ} (ha : 0 < a) (ak : a < k)
    (ea : ∀ e, (L e ∩ P).card = a) :
    ∃ f, Proper g f ∧ (∀ e, f e ∈ L e) ∧ ∀ e, f e ∈ P ↔ c e < a := by
  let X := {e : E // c e < a}
  let Y := {e : E // ¬ c e < a}
  have adj {p : E → Prop} {u v : Subtype p}
      (h : Adj (fun i : Subtype p => g i.val) u v) : Adj g u.val v.val :=
    ⟨fun eq => h.1 (Subtype.ext eq), h.2⟩
  have first : Proper (fun e : X => g e.val) (fun e : X => c e.val) :=
    fun _ _ ij => hc _ _ (adj ij)
  have second : Proper (fun e : Y => g e.val) (fun e : Y => c e.val - a) := by
    intro i j ij eq
    have hi : ¬ c i.val < a := i.property
    have hj : ¬ c j.val < a := j.property
    apply hc i.val j.val (adj ij)
    change c i.val - a = c j.val - a at eq
    omega
  obtain ⟨u,pu,iu⟩ := smaller a ak V X (fun e => g e.val)
    (fun e => nl e.val) _ first (fun e => e.property)
    (fun e => L e.val ∩ P) (fun e => ea e.val)
  obtain ⟨v,pv,iv⟩ := smaller (k-a) (by omega) V Y (fun e => g e.val)
    (fun e => nl e.val) _ second (by
      intro e
      have := ck e.val
      omega) (fun e => L e.val \ P) (by
      intro e
      rw [card_sdiff,inter_comm,lk,ea])
  let f (e : E) := if h : c e < a then u ⟨e,h⟩ else v ⟨e,h⟩
  have cross (i : X) (j : Y) : u i ≠ v j := by
    intro eq
    have hp : u i ∈ P := (mem_inter.mp (iu i)).2
    exact (mem_sdiff.mp (iv j)).2 (eq ▸ hp)
  refine ⟨f,?_,?_,?_⟩
  · intro i j ij
    dsimp only [f]
    split <;> split
    · exact pu _ _ ⟨fun eq => ij.1 (congrArg Subtype.val eq),ij.2⟩
    · exact cross _ _
    · exact (cross _ _).symm
    · exact pv _ _ ⟨fun eq => ij.1 (congrArg Subtype.val eq),ij.2⟩
  · intro e
    dsimp only [f]
    split
    · rename_i he
      exact (mem_inter.mp (iu ⟨e,he⟩)).1
    · rename_i he
      exact (mem_sdiff.mp (iv ⟨e,he⟩)).1

  · intro e
    by_cases he : c e < a
    · exact iff_of_true (by simp only [f,dite_eq_left he]; exact (mem_inter.mp (iu ⟨e,he⟩)).2) he
    · exact iff_of_false (by simp only [f,dite_eq_right he]; exact (mem_sdiff.mp (iv ⟨e,he⟩)).2) he

theorem useSplit [Fintype E] {k : ℕ} (smaller : ∀ i < k, AtDegree i)
    (nl : ∀ e, ¬ (g e).IsDiag) (hc : Proper g c) (ck : ∀ e, c e < k)
    (lk : ∀ e, (L e).card = k) (splitL : Split k L) :
    ∃ f, Proper g f ∧ ∀ e, f e ∈ L e := by
  obtain ⟨_,_,ha,ak,ea⟩ := splitL
  obtain ⟨f,pf,ins,_⟩ := useSplitOrdered smaller nl hc ck lk ha ak ea
  exact ⟨f,pf,ins⟩

/-- Any one edge can avoid any one name. There is no requirement on its degrees. -/
theorem avoid [Fintype E] {k : ℕ} (smaller : ∀ i < k, AtDegree i)
    (nl : ∀ e, ¬ (g e).IsDiag) (hc : Proper g c) (ck : ∀ e, c e < k)
    (lk : ∀ e, (L e).card = k) (splitL : Split k L) (i : E) (x : ℕ) :
    ∃ f, Proper g f ∧ (∀ e, f e ∈ L e) ∧ f i ≠ x := by
  obtain ⟨P,a,ha,ak,ea⟩ := splitL
  let t := if x ∈ P then a else 0
  have tk : t < k := by unfold t; split <;> omega
  let s := Equiv.swap (c i) t
  let d (e : E) := s (c e)
  have hd : Proper g d := fun e j h eq => hc e j h (s.injective eq)
  have dk (e : E) : d e < k := by
    by_cases h : c e = c i
    · simpa [d,s,h] using tk
    by_cases ht : c e = t
    · simpa [d,s,ht] using ck i
    · simpa only [d,s,Equiv.swap_apply_of_ne_of_ne h ht] using ck e
  obtain ⟨f,pf,ins,side⟩ := useSplitOrdered smaller nl hd dk lk ha ak ea
  refine ⟨f,pf,ins,?_⟩
  intro eq
  have test := side i
  rw [eq,show d i = t from Equiv.swap_apply_left _ _] at test
  by_cases h : x ∈ P
  · exact (Nat.lt_irrefl a) (by simpa only [t,ite_eq_left h] using test.mp h)
  · exact h (test.mpr (by simpa only [t,ite_eq_right h] using ha))

/-- Remaining conjecture. Both restrictions are imposed on the same input. -/
def Remaining : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ (V E : Type) [Fintype E] (g : E → Sym2 V), (∀ e, ¬ (g e).IsDiag) →
    ∀ c : E → ℕ, Proper g c → (∀ e, c e < k) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = k) →
    (∀ v, (pal g L v).card ≤ cap k) → ¬ Split k L →
    ∃ f, Proper g f ∧ ∀ e, f e ∈ L e

theorem target_iff_remaining : Target ↔ Remaining := by
  rw [target_iff_local]
  constructor
  · intro h k _ V E inst g hg c hc ck L lk loc _
    exact h k V E g hg c hc ck L lk loc
  · intro h k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro V E inst g hg c hc ck L lk loc
      by_cases cut : Split k L
      · exact useSplit (fun i ik => (degree_iff i).mpr (ih i ik)) hg hc ck lk cut
      · by_cases big : 3 ≤ k
        · exact h k big V E g hg c hc ck L lk loc cut
        · exact smallDegree k (by omega) V E g hg c hc ck L lk

theorem avoidThree [Fintype E]
    (nl : ∀ e, ¬ (g e).IsDiag) (hc : Proper g c) (ck : ∀ e, c e < 3)
    (lk : ∀ e, (L e).card = 3) (splitL : Split 3 L) (i : E) (x : ℕ) :
    ∃ f, Proper g f ∧ (∀ e, f e ∈ L e) ∧ f i ≠ x :=
  avoid (fun j hj => smallDegree j (by omega)) nl hc ck lk splitL i x

#print axioms avoidThree
#print axioms colorBlocks
#print axioms smallDegree
#print axioms avoid
#print axioms useSplit
#print axioms target_iff_remaining

#print axioms block
#print axioms glue
#print axioms prescribe
end
end LECC.PaletteBlocks
```
