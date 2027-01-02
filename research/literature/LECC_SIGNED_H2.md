# 从模 3 删边矩阵到指定臂换色与多处菱形替换

2026-12-26　LECC 研究稿　项目基线 3b4020b 及同日未提交的单边 H2 笔记。内部证明与自查，使用了大量 AI 辅助。尚无独立外审、首创性确认或本稿的 Lean 形式化。

## 结论与原任务

本稿沿用“根据现有成果……”对话末轮的建议，研究模 3 矩阵能否普遍打破指定臂的固定。H1、H2 一律按 Galié 分离稿 §5 定义，不采用项目其他文件中的同名编号。

| 结论 | 对原问题的用途 | 证据范围 |
|---|---|---|
| §1 任意 $k\ge3$ 的系数公式与避色判据 | 若两端星有一列带符号同色计数非零，就能让至少一条指定臂避开原色。适用于不可等量二分的表 | 候选 B / V1。手证允许平行边 |
| §§2–3 静态 H2 与多处替换 | $G_8,N_{10},G_{16}$ 的每条边两端分别通过 H2。任选原图一个匹配，把其中各边换成长度独立任取的菱形链，均可用任意静态三表染色 | 族定理候选 B / V1，有限核算 D / V2 自查。沿用三张种子图的 H1 和 Galié 的替换定理 |
| §4 固定阶数的限制 | 无非平凡紧奇割、指定端点远距、局部色数上界及不可等量二分仍不能保证矩阵非零。任意预先给定的有限阶数都可以失效 | 候选 C / V1。手证，含可染输入及对假想反例的保持性 |
| §5 依赖与核查 | 给出原文、准确量词、有限证书范围与下一处缺口 | 一般 LECC 与三正则全称情形均未解决 |

**在线**　按全套静态表做插值和取色名支持。Galié 的在线检验在若干边上失败，不能据此推断静态 H2 失败。

**核定向**　只用普通分解、逐点互异和多项式系数，不假设非二部线图有满足出度界的核完美定向。

**DP**　真色在全图只有一个名字，平行边也保留各自身份。扭转对应下同一网格值无法统一表达冲突，端口传色亦不适用。

<a id="pairs"></a>
## 1　只看普通边染色，何时已能改变实际列表解

### 1.1　输入和结论

$H$ 为有限无自环 $k$ 正则多重图，有一份普通 $k$ 边染色，$k\ge3$。固定边编号和各点的关联边顺序。对所有一因子分解分别任选一种为各行命名的方式。取每点颜色排列的符号之积 $\sigma$。点数 $n$ 为偶数，整体换名不改变 $\sigma$。记

$$
 S=\sum_{\mathcal F}\sigma(\mathcal F),\qquad
 F_{ih}=\sum_{\mathcal F}\sigma(\mathcal F)[i,h\text{ 在同一行}].
$$

和遍历未给行命名的分解，每份一次，$F_{hh}=S$。任一顶点 $z$ 满足 $\sum_{h\ni z} F_{ih}=S$。改变各点顺序只会给所有量乘同一个符号。

**定理 1。** 删边 $e$，在它的一端 $z$ 记余星为 $U$。若 $S\ne0$，可在 $U$ 的全部 $k-1$ 条边上给任意 $(k-1)$ 表，其他边给任意 $k$ 表，总有解。若 $S=0$ 且 $h\in U$ 的列 $F_{\cdot h}$ 非零，则只保留 $h$ 为 $k$ 表，$U\setminus\{h\}$ 上都允许任意 $(k-1)$ 表，其他边仍为 $k$ 表，仍总有解。两种情形均允许更长的表。

**指定臂推论。** 沿用项目输入 $e=uw,r=uv$，三点互异，$Y=H-\{e,r\}$，$u,w$ 间没有余边。若 $u,w$ 两颗星合计有任何一列 $F_{\cdot h}\ne0$，就能在一份 $Y$ 的解中让同一端至少 $\max(1,k-3)$ 条臂同时各避一个预先指定的颜色。这里由证明选择臂的集合，避开的颜色可逐臂任取。特别地，把一份旧解中各臂的实际颜色当成禁色，便排除全部臂在所有解中各自固定。无须先假设这些颜色两两不同。

证明如下。$S\ne0$ 时在 $w$ 用定理 1 即可。设 $S=0$。若 $w$ 有非零列，由星列和为零可在 $w$ 找到一条异于 $e$ 的非零列 $h$。在 $H-e$ 给 $r$ 补任意 $k$ 表，缩短另 $k-2$ 条 $w$ 臂后应用定理，再忘掉 $r$。若 $w$ 全零，则 $e$ 列为零。$u$ 处若 $r$ 列非零，取 $h=r$ 即可。若 $r$ 也是零列而 $u$ 有非零列，仍可在 $U$ 中选非零列 $h$，此时给 $r$ 补任意 $(k-1)$ 表，尚有 $k-3$ 条旧臂可以缩表。若 $k=3$，星列和为零使这最后一种情况不可能。若 $k\ge4$，则 $k-3\ge1$。当 $w$ 有非零列或 $r$ 列非零时，上述构造保证 $k-2$ 条。

因此，真正全锁必有 $S=0$ 且 $u,w$ 处全部列均为零。判据不要求表的公共色、可分性、图阶或距离上界。其逆命题不成立，见 §4。

### 1.2　带符号计数给出两个矩阵

记 $P_H$ 为每点按固定顺序取 $\prod_{a<b}(X_b-X_a)$ 后相乘的多项式。此处 $a<b$ 指在该点的顺序。平行边对在两个端点各计一次。多项式非零值依然恰好检测正常染色。删边后保留其余边的原相对顺序。

设 $b^0=(k-1)\mathbf1$，$\epsilon=(-1)^{(n/2)\binom k2}$。记 $\mathbf e_i$ 为边坐标的单位向量。对 $i\ne h$ 有

$$
 [X^{b^0}]P_H=\epsilon k!S,\qquad
 [X^{b^0-\mathbf e_i+\mathbf e_h}]P_H
 =\epsilon (k-1)!\,(k F_{ih}-S). \tag{1}
$$

删 $e$ 后只在 $U$ 把上界降为 $k-2$，其余仍为 $k-1$，得向量 $b$。删去两个端点各 $k-1$ 个因子，故 $\deg P_{H-e}=\sum b_i$。令 $p,q$ 为 $e$ 在两个端点的零起始位置，$\eta=\epsilon(-1)^{p+q+k-1}$。对 $h\in U,\ i\notin\{e,h\}$ 有

$$
 [X^b]P_{H-e}=\eta(k-1)! S,\qquad
 [X^{b-\mathbf e_i+\mathbf e_h}]P_{H-e}
 =\eta(k-2)!\,(k F_{ih}-S). \tag{2}
$$

式 (2) 只刻画**短表列**。$k=3$ 且 $S=0$ 时，这些列在模 3 下全部变零。保留整数值能直接判别少缩一条边的命题。原来模 3 成功的单位行要从长表坐标上读出。

### 1.3　证明

**网格公式。** 若多项式次数至多 $\sum t_j$，则 $[X^t]P$ 等于在各坐标大小 $t_j+1$ 的网格上对 $P(x)/\prod_j Q'_j(x_j)$ 求和，$Q_j$ 为该坐标的首一根多项式。逐变量用拉格朗日插值即可，因为任何超过某个坐标上限的单项式必在另一坐标低于目标。非零系数保证在任意这样大小的真实列表上有非零值，把有限个真色单射到有理数即可。

先给所有边同一组 $k$ 个互异有理数 $T$，根多项式为 $Q$。每份普通染色的网格权恰是 $\epsilon\sigma$。分子是同一个范德蒙德行列式的 $n$ 次幂乘局部符号积，分母是 $\big(\prod_{a\in T}Q'(a)\big)^{n/2}$。每份分解有 $k!$ 份命名，这给出式 (1) 首项。

**删一条边的普通网格。** 任一正常 $T$ 染色在两个缺口缺同色，因为任一色覆盖偶数个点。故其唯一复原为 $H$ 的一份普通染色。记缺色为 $a$。删 $e$ 时分子去掉 $(-1)^{p+q}Q'(a)^2$，分母去掉 $Q'(a)$，所以每项变成 $\epsilon(-1)^{p+q}\sigma/Q'(a)$。

为取式 (2) 的第一项，先把 $P_{H-e}$ 乘 $\prod_{g\in U}X_g$，再在每维取 $k-1$ 次。普通网格上乘子为 $B(a)=\prod_{x\in T\setminus\{a\}}x$。将它视为 $a$ 的函数，由初等对称式递推

$$
 B(a)=\sum_{j=0}^{k-1}(-a)^j e_{k-1-j}(T)
$$

可知 $\sum_a B(a)/Q'(a)=(-1)^{k-1}$。固定分解及 $a$ 尚有 $(k-1)!$ 个命名。

为取第二项，用乘子 $X_i\prod_{g\in U\setminus\{h\}} X_g$。固定分解和 $a$，在剩余命名上平均。若 $i,h$ 同行，乘子为 $B(a)$。若 $i$ 与 $e$ 同行，则平均为 $a e_{k-2}(T\setminus\{a\})/(k-1)$，其 $a^{k-1}$ 系数为 $(-1)^{k-2}/(k-1)$。若 $i$ 落入另 $k-2$ 行之一，这些行给同一个平均值。对全部 $k$ 行的平均值求和，结果是 $\big(\sum_{x\in T}x\big)e_{k-2}(T\setminus\{a\})/(k-1)$，次数至多 $k-2$。所以余下每一行的最高系数也等于 $(-1)^{k-2}/(k-1)$。按 $1/Q'(a)$ 求和只保留最高系数，得到式 (2)。

若 $S=0$ 而 $h$ 列非零，取 $F_{ih}\ne0$。必有 $i\ne h,e$，因为对角为零且相邻不同边永不同色。式 (2) 第二项非零。其表长要求比定理 1 还在 $i$ 处少一项，可再任取子表。若 $S\ne0$ 用第一项。定理 1 得证。

**补证式 (1) 的第二项。** 取 $P_H(X)(X_i-d)$，在 $h$ 用 $T\cup\{z\}$，其余用 $T$，其中 $z\notin T$，$d$ 任取。取顶格即所求。固定 $H-h$ 的普通网格染色后，$h$ 仅可用缺色 $a$ 或 $z$。把两项除以原完整普通网格权，除去共同乘子 $x_i-d$，合计为

$$
 W(a)=\frac1{a-z}+\frac{Q(z)}{(z-a)^2Q'(a)}.
$$

第二项来自两端各乘一次 $Q(z)/((z-a)Q'(a))$ 与分母变化。由 $1/Q(z)=\sum_a1/((z-a)Q'(a))$ 及其导数得 $\sum_a W(a)=0$，$\sum_a aW(a)=k-1$。若 $i,h$ 同行，$x_i=a$，其余情形平均为 $(\sum T-a)/(k-1)$。两类分别贡献 $k-1$ 与 $-1$，恢复符号及 $(k-1)!$ 倍得到式 (1)。

<a id="matrix"></a>
## 2　模 3 判据及三张种子图的每一条边

本节与 §3 取简单三正则图。H1 表示整图对一切静态三列表可染。H2 在 $(e,w)$ 表示删 $e$ 后，$w$ 的另两边各给任意二元表，其余各给任意三元表，必可染。称一条边通过 H2 指两个端点分别通过。**每次只在一端缩表**。沿用 §1 的 $b$，在余边上置

$$
 A_{ij}=[X^{b-\mathbf e_i+\mathbf e_j}]P_{H-e}.
$$

**坏表必要条件。** 对每个真色 $c$，令 $s_j(c)=[c\in L_j]$，则坏表迫使 $A s(c)=0$ 在整数上成立。把每个色名换成独立变量 $y_c$，逐坐标模掉 $\prod_{c\in L_j}(X_j-y_c)$。坏表使余式在整个网格恒零，逐维插值知余式为零。由于 $\deg P=\sum b_j$，顶项不受降次影响，故各 $A_{ii}=0$。要得到 $X^{b-\mathbf e_i}$ 须恰降一次，只能在 $j\ne i$ 由 $b_j+1$ 降至 $b_j$，乘子是 $\sum_{c\in L_j}y_c$。比较一次项得结论。这也可直接用 Dvořák 定理 5。

**行组合。** 在模 3 下，只要若干行的线性组合为一个或两个不同坐标的单位向量之和，就能推出 H2。因为每个支持向量在这些坐标的和仅为 $0,1,2$，若模 3 为零就只能全为零，与任取其中一张非空表矛盾。两个坐标须同号。这里对整数系数取模，不限制真实调色板大小。

**种子。** 用 Galié 分离稿的 $G_8,N_{10}$ 与三轨稿例 7.10 的图 $G_{16}$。边编号从 0 开始，取较小端在先的字典序。前两行一对数字是一条边，第三行是面，面之间有两个共同符号时连边。

~~~text
G8   01 02 03 12 14 25 36 37 46 47 56 57
N10  01 02 03 12 14 25 34 36 47 58 59 68 69 78 79
G16  102 207 324 824 548 568 163 016 213 537 435 637 605 507 678 728
~~~

| 图 | 未命名分解正负数 | $F$ 非零列 | H2 单坐标 | H2 双坐标补足 | 两法核对矩阵项 |
|---|---:|---:|---:|---:|---:|
| $G_8$ | 1 与 1 | 12/12 | 24 | 0 | 2,904 |
| $N_{10}$ | 1 与 1 | 15/15 | 30 | 0 | 5,880 |
| $G_{16}$ | 4 与 4 | 24/24 | 46 | 2 | 25,392 |

原文分离稿命题 5.4 后指出 $G_8$ 另九条边的相应游戏输掉。以上静态结论包括这些边。原项目只针对 $G_{16}$ 的第 6 边即 $(2,8)$ 给过 H2 证书。现在三张图共 51 条边，102 个单侧位置都成立。两个双坐标例的行组合如下，行列始终保留原图编号，$\delta_j$ 表示第 $j$ 个单位行。

$$
\begin{aligned}
(e,w)=(16,11):\quad
 &-A_0-A_1+A_2+A_3+A_5+A_6+A_8+A_9+A_{10}+A_{11}+A_{12}+A_{13}+A_{20}\\
 &\qquad\equiv\delta_0+\delta_{22},\\
(e,w)=(18,9):\quad
 & A_0+A_1+A_2-A_5+A_6+A_{10}+A_{12}+A_{14}
 \equiv\delta_5+\delta_{17}.
\end{aligned}
$$

这两处在完整模 3 行空间上未得到单位行。双坐标的证明只依赖所列等式。后文的多处替换会按需要另选行组合。

<a id="matching"></a>
## 3　在一个匹配的多条边上同时插入任意长度的菱形链

**定理 2。** 对以上任一张种子图，任取原图的一个匹配 $M$。对每个 $f\in M$ 独立给定整数 $\ell_f\ge0$，把该边换成串联的 $\ell_f$ 个菱形，长度零保留原边。所得图 $G$ 满足

$$
 |V(G)|=|V(H)|+4\sum_{f\in M}\ell_f,\qquad
 \chi'_\ell(G)=\chi'(G)=3.
$$

三张图最多可以同时选 4、5、8 条边。此处的匹配可为非完美匹配，也不要求包含在某个普通三边分解中。各个新旧边的列表彼此独立。结论不包含任取相邻两边同时替换。

### 3.1　为什么可以在已替换的图上再用种子证书

以下是通用充分条件。对非空匹配 $M$ 选一条 $e\in M$。对 $e$ 的每个端点 $w$，要求原 $(e,w)$ 的矩阵有 §2 的行组合，且

1. 用到的行编号全部在 $M$ 外。
2. 组合结果中的一或两个非零坐标全部在 $M$ 外。组合必须在**所有列**上成立，包含 $M\setminus\{e\}$ 的那些列，后者须精确为零模 3。

则在 $M\setminus\{e\}$ 的各条边上作任意长度菱形替换后，未动的 $e$ 仍在两端分别通过静态 H2。

**局部计算。** 用一个菱形替换 $f=uv$，连接边 $ux,yv$ 编为 $0,1$，侧边 $ax,bx,ay,by$ 编为 $2,3,4,5$，中边 $ab$ 编为 6。四个新顶点的局部次序为 $(0,2,3),(1,4,5),(2,4,6),(3,5,6)$。旧点以连接边占原边位置。因 $M$ 是匹配，$f$ 不在缩表星上，新七边目标指数都从 2 开始。

令 $p,q$ 为两旧点在连接边变量上贡献的指数，均在 $0,1,2$ 内。收缩四个新点的范德蒙德乘积，要求每条新边两端指数和达到其目标。按列是否在这七条内部编号中提高一次，结果为

| 局部目标 | 对 $(p,q)$ 的系数 |
|---|---|
| 没有提高 | $2[p+q=2]$ |
| 提高一条连接边或中边 | $2[p+q=3]$ |
| 提高一条侧边 | $-[p+q=3]$ |

每个新点展开为 $0,1,2$ 的六种排列，权为排列符号。四点相乘共 $6^4$ 项。给定内部五条边的指数和后，余下两个局部指数从连接边目标中扣去即得 $(p,q)$。附录 diamond 函数穷尽这张表，包括所有零格。没有使用真实列表相等的假设。

固定任一未动行 $i$，不在新七边中降低指数。未动列 $j$ 的矩阵元变为 $2A_{ij}$。七条新边各自的列在这些行上变为 $2A_{if}$ 或 $-A_{if}$。因此同一个行组合在七条新边的列上全部仍为零，未动坐标同乘可逆数 2。继续替换连接边时，该连接边对应列也是零，故可逐次重复。规范局部次序若改成另外次序，整个多项式只差一个全局符号，不影响判据。

### 3.2　归纳与覆盖证书

用 Galié 分离稿定理 5.3。其条件是原图 H1 和待替换边两端分别 H2，结论是换一个菱形后仍 H1，且两个连接边各有 H2。其证明从旧余图解得到一个端口颜色对关系。两端分别 H2 保证每行每列非空。菱形可延拓关系若含整行或整列就相交，在统一表的对角线情形用原 H1。随后利用轮图引理分别延拓两个连接边的 H2。不能仅由行列非空推出对角线命中。

先略去 $\ell_f=0$ 的边。空匹配直接使用种子 H1。对任意非空匹配，只要找到一条 $e$ 满足 §3.1 的两端条件，就先按匹配大小归纳完成 $M\setminus\{e\}$。此时 H1 来自归纳，$e$ 的 H2 来自 §3.1。再用上述外部定理沿连接边迭代 $\ell_e$ 次。这里无需假定一次插入后所有别的边仍有 H2。最后由统一三表和三正则度数给出等号。

附录为每个非空匹配实际选出了这样的 $e$ 及两份行组合。表中按大小计，不按图同构合并。

| 图 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 合计 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $G_8$ | 12 | 42 | 43 | 6 | | | | | 103 |
| $N_{10}$ | 15 | 75 | 144 | 91 | 8 | | | | 333 |
| $G_{16}$ | 24 | 228 | 1096 | 2828 | 3830 | 2461 | 586 | 24 | 11077 |

**核查方法。** 依边编号递增加入未占端点的边，因此每个匹配恰有一条生成路径。另按首剩余顶点不匹配或匹配到某一邻点的递推核对总数与去重数。选 $e$ 后在 $M$ 外的行做带单位阵的模 3 消元，保留全部列，提取系数后直接回乘整数矩阵验证。两个端点可用不同证书。计算判据仅用于找到证明，某次找不到不能据此判定 H2 为假。

**后果和局限。** 每次普通菱形插入使原分解有两种扩张，它们相差四个点翻转，新符号因子与口色无关。因此三族的总符号和始终为零。另若采用分离稿 §4 的在线传递定理及其种子结论，$G_8,N_{10}$ 的上述扩张仍不能在线三边染色。本稿没有复验外文的在线求解器。$G_{16}$ 的在线问题依旧未判定。只要插入菱形便有非平凡二边割，所以该族不覆盖主线的全部无小割母图。

<a id="barrier"></a>
## 4　为什么无小割仍救不了整图固定阶检验

项目早期用 $K_{2,3}$ 替点作符号抵消。每个块有非平凡三边割，后来归约排除了这一输入。本节保留无紧奇割，给出一个不同的抵消构造。下文的多项式一律用每个顶点一个范德蒙德，包括重边时的两个端点因子。

**定理 3。** 对每个 $k\ge3$、任意固定整数 $B\ge0$，存在连通 $k$ 正则 Class-1 无自环多重图 $H$，无非平凡大小为 $k$ 的奇岸割。在 $k=3$ 时图简单且所有非空至多三边割均孤立单点。对任意删边集 $D$ 和 $H-D$ 上任意非负整数指数向量 $\alpha$，有

$$
 |D|+\#\{j\notin D:\alpha_j\ne k-1\}\le B
 \quad\Longrightarrow\quad [X^\alpha]P_{H-D}=0. \tag{3}
$$

同一张图上所有满足预算的选择同时成立。给定 §4.3 的输入 $J$，还可保留两条直边、所需距离、局部并集上界和指定臂的真实颜色。对实际可染的不可分例见 §4.6。此定理不保证图按阶数极小。

### 4.1　普通分解符号和为零的辅助层

若 $k$ 奇，取 $B_k=K_{k,k}$。循环移位给普通分解。交换左岸两个点，左岸两点的局部符号交换，右岸 $k$ 处各变号，故普通染色的带符号和为零。

若 $k$ 偶，取两份如下图。每份有相邻两点 $x,y$，并有 $k-1$ 个点 $t_1,\ldots,t_{k-1}$ 分别接到这两点。两份中对应的 $t_j$ 间接 $k-2$ 条平行边。令 $xy$ 用普通色 0，$xt_j$ 用 $j$，$yt_j$ 用 $j$ 在 $1,\ldots,k-1$ 的循环后继。两份相同，剩余 $k-2$ 色分别填到相应平行束。只交换第一份的 $x,y$，两处局部排列交换，另有 $k-1$ 个点的两条边交换，符号相反。可以把 $xy$ 在两点都列在首位，其余按 $j$ 顺排。两种 $B_k$ 都连通、无自环且有零符号和。

### 4.2　四口件的带符号传递

采用项目任意度无紧奇割归约的四口件。把 Petersen 图的辐条换成 $k-2$ 重，外圈下标步长 1，内圈步长 2，删去同下标的 $a_0,b_0$。两条线路的内部次序为 $a_1a_2a_3a_4$ 和 $b_2b_4b_1b_3$。各有四点，线上两端各接一个口。相同下标间保留整束辐条。

复述无符号性质以便单独复核。闭图的任何完美匹配投影后取一、三或五根辐条。三根会使剩下两下标在两个圈上同时相邻，不可能。只取第 $i$ 根时两条余四点路匹配唯一。任意两个不同的单辐条类型恰共一条非辐条边，各非辐条边恰属两个类型。这可由外圈配对 $(i+1,i+2),(i+3,i+4)$ 及内圈配对 $(i+2,i+4),(i+1,i+3)$ 直接核对。若闭图可分解，各单辐条类型的出现次数 $n_i$ 需对所有 $i\ne j$ 满足 $n_i+n_j=1$，矛盾。

四口同用一张 $k$ 表，内部也全用该表。每色在四口出现偶数次。若一对两口异色，另一对用同一无序色对，便可补回删点与其余辐条，违反闭图不可染。因此每条线路的两口必同色。四口全用一个颜色时，只留每束一根辐条，$a_2a_3,b_4b_1$ 也用该色，余八圈用另两色交替，额外颜色填各束。由一口启动换到任意目标色的双色路，必从同线路另一口出去，否则翻转后会破坏已证同色。故两线的传递色可独立任取。

**增加的符号性质。** 固定两条线路的口色，对所有内部扩张把八个内部点的局部符号积求和。这个数与两个口色均无关。上述翻转是一一对应，路径首末口边同色，含口边的边数为奇数，途经的内部点数为偶数。每个途经点局部符号变号，乘积不变。此论证也允许色和目标色在另一线上出现。常数若为零，后面的消去仍然成立。

### 4.3　布线及割

取连通 $k$ 正则 Class-1 母图 $J$，含指定路 $w,u,v$，指定边 $e=uw,r=uv$，另选一条边 $a\notin\{e,r\}$。只为证明图存在可取 $J=K_{k+1}$（$k$ 奇时）或 $K_{k,k}$（$k$ 偶时）。若要保留已有的全锁输入，则取项目局部色数稿 §4 末尾尚未布线的 $J$，它在删边前已配好一份可染的完整表，删边后保持全锁。此用法明确以存在坏图为条件。

取 $k+2$ 份 $J$ 为核心层，另取 $N>\max(3B,2k+1)$ 份 $B_k$ 为辅助层。一条母边在一层中由一条线路实现。每次两层接触，给指定的两条线路放入一个 §4.2 的四口件，各自走其中一条四点路。沿同一线路的相继四口件用一条接线相连，首尾各用一条接线到旧点。不同件内部点新建。具体顺序如下。

- 核心层按局部色数稿 §5。只有第一层的 $e,r$ 是直边。每条母边的其余参与层两两接触一次，同一总序重复 $R\ge2$ 轮。对 $e,r$ 而言其余层数为 $k+1$。
- 辅助层按环编号，环距 $1$ 至 $k$ 的每对相接。每条辅助母边在这一对的对应线路间各放一件，按固定层对次序串联。每条辅助线有 $2k$ 个这样的伙伴。
- 选一条固定辅助母边 $a'$。每对核心层与辅助层再以 $a$ 和 $a'$ 接触一次。把这些件在核心侧全部排在第 1 轮原有接触之后、第 2 轮之前，辅助侧排在原有接触之前，分别按伙伴编号排列。它们仍各自只占本层的一条线路。

核心线上所有边及件复制母边的表。辅助图全部使用 $L(a)$，故跨组接触也是统一表。只研究图时全用普通 $k$ 色。所有新点度为 $k$，保留各旧点的边身份，图连通。三度时每束仅一根，旧点间保留的直边为一条路，因而输出简单。普通分解可以逐层任取并扩张。

**割核查。** 若一个割大小至多 $k$，记线上穿割边数 $t$（含直边），穿割辐条束数 $d$，则 $t+(k-2)d\le k$。每层去掉辐条的骨架连通，至多 $k$ 层有线上穿割。两组各有整层在同一岸。任意两个不同组的这种整层因直接接触，若在异岸须付 $4(k-2)>k$，故所有整层处于同岸。记另一岸为 $Z$。

每条未保留为直边的线路都有一个整层伙伴。核心线的参与层至少 $k+1$，辅助线有 $2k$ 个伙伴。与整层相接的四点不可能全在 $Z$，否则仍要割断四束。若 $Z$ 中有旧点集 $T\ne\emptyset$，每个旧点的每条非直线至少支付一次。两端都在 $T$ 时可由线上的岸外点分开计数。直边组成森林，故

$$
 t\ge k|T|-2|E_{\rm direct}(T)|\ge(k-2)|T|+2.
$$

只可能 $|T|=1,t=k,d=0$。所有穿割线边都在该旧点所在层，其他层全在岸外，未切断的辐条把所有新点也留在岸外。若 $T$ 空而 $d>0$，每条碰到 $Z$ 的线路至少付两条割边，故 $t=2,d=1$，只碰一条线，线上每个入岸点都付一束，仍为单点。若 $T$ 空且 $d=0$，则 $Z$ 按辐条束成对，不能是奇岸；三度时非空即需两条线合计至少四次穿割。割条件得证。

**距离及读回。** 在第一层删去两条直边。核心组内保留旧点名称，只有穿过一整个母边组才能从一种名称换到另一种。每个组按母边定向，起端标 0，轮内点标轮数，终端标 $R+1$。把全部辅助层和跨组件放在 $a$ 组的标号 1 处，它们没有其他通往核心的接口。组内每条边的标号差至多 1。故第一次到达异名旧点至少走 $R+1$ 步。所有新点只见一张表，旧点所见表不增加。第一层的每一份余图解沿线读回原 $J-\{e,r\}$ 的解。反向只需其他核心层有 $J$ 的完整解，辅助层用统一表普通分解即可。因此第一层指定臂可实现的颜色元组原样保留。任何原表族的不可等量二分也由其在余图中仍出现而保留。

### 4.4　系数为什么精确为零

若次数不相等，式 (3) 自动成立。否则每个未删坐标取 $\alpha_j+1$ 个互异数作插值网格。指数正常即 $k-1$ 时，一律取相同的 $T$。把被删边和指数异常的边称为例外。对每条例外，标记其端点所属的旧层，以及该边任一端所处四口件的两层。每条边至多标三层。原因是相邻两件共享连接边所在那一层，束内边只属一件，直边只属一层。

取一份没有被标记的辅助层。其全部旧点、它经过的每个件以及这些件的所有关联边都完整且使用正常网格。为处理分母，给每条正常边的每个端点分配权 $1/\sqrt{Q'(x_j)}$，在复数域固定同一套平方根。乘回即精确的插值权。任何只触及正常边的满度点，非零项必用遍 $T$，故该点的范德蒙德乘上分摊权等于一个与染色无关的常数乘局部排列符号。

先对这层经过的各件的内边求和，暂留口边。由 §4.2，每件仅要求本线两口相同、伙伴线两口相同，乘上一个与两线颜色都无关的常数。共享口边只取一次值，两端权已分别分摊。因而沿整层线路消去接线后，选中层的颜色选择不再受伙伴颜色影响。固定其余变量，选中层剩下的求和正是 $B_k$ 的普通带符号染色和的常数倍。它为零，证毕。最终结论是整数零，在取模前已经消失。

### 4.5　覆盖哪些检测

取 $B\ge k+2$，原图的中心和全一阶矩阵都为零。删任意一边并在任一端缩短其余 $k-1$ 条边时，连被删边在内至多 $1+(k-1)+2$ 个例外，所以相应的顶系数及**整张**一阶矩阵也全为零。变换素数、饱和行空间、同时使用全部单位行或双坐标都不能从零矩阵推出矛盾。

更一般地，删 $d$ 条边后多项式次数为 $D_0$。各表长减一组成 $b$，其中 $l$ 个坐标偏离 $k-1$，设 $\sum b=D_0+s$ 且 $s\ge0$。逐坐标约化后，若 $X^\beta$ 总次数至少 $D_0-t$，贡献它的原单项必有 $\alpha\ge\beta$ 且 $b\ge\beta$。于是

$$
 \|\alpha-b\|_1\le\|\alpha-\beta\|_1+\|b-\beta\|_1\le2t+s.
$$

取 $B\ge d+l+2t+s$ 即排除全部这些系数，与具体列表无关。乘以次数至多 $t$ 的单项式再约化取顶格也无法绕过这一消失，因为降次只会降低总次数。对 $Y$ 使用全长表时 $d=2,s=2k-3$，再缩一条臂时 $l=1,s=2k-4$。故同一个构造覆盖这两种检测。对固定 $k,J,R$，件数关于 $N$ 仅线性增长。

### 4.6　一个有真实解、不可二分且臂可变的例子

取 $k=3,J=K_4$，顶点 $u,w,v,t$。下表直接给出输入和一份完整解。普通分解独立取三组对边。

| 边 | $uw=e$ | $uv=r$ | $ut$ | $wt$ | $wv$ | $vt$ |
|---|---|---|---|---|---|---|
| 列表 | 134 | 124 | 123 | 123 | 123 | 234 |
| 实际解 | 4 | 2 | 1 | 2 | 3 | 4 |

取 $a=ut$。在第一层删 $e,r$ 后，三臂取 $1,2,3$。仅将该层所读回的 $ut$ 改为 3 仍正常，扩张时允许沿线重新填色。其他核心层保留完整解。余图中其他层保留四种三表，若每张表与某组交数相同，逐对比较遗漏色便知四个颜色的归组指示相同，不存在非平凡等量二分。每点最多见四色。§4.3 给出任意要求的距离，§4.4 给出任意固定预算的零系数。这个例子有解且有换色，反驳的是固定阶非零保证。

在假设一般猜想失败时，可改用 §4.3 所指项目构造的 $J$，保持全锁并同样令矩阵全零。这个条件推论不提供真实坏图。即使只为证明正面结论，也不能把“所有被检母图必有一项低阶非零”当作中间定理。允许先识别并消去可传色部分、限制到真正极小图、改变多项式或使用随实例增长的阶数，均超出本反证范围。

<a id="check"></a>
## 5　复核记录与外部依据

### 5.1　外部查新

2026-12-26 实际查询了 list edge colouring / coloring、edge choosability、list chromatic index、cubic edge-paintability、Alon–Tarsi、graph polynomial、precolouring / precoloring、Petersen multipoles、diamond 等。检查 [arXiv math.CO 12 月目录](https://arxiv.org/list/math.CO/2026-12?show=2000)当时可得的 1,841 个题名与跨分类检索结果、[Palomar 登记](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)及美式拼写、DataCite、Crossref 与 GitHub 仓库搜索。Crossref 部分请求限流，DataCite 部分请求超时，GitHub 的一条提交 API 请求受限。没有查到一般精确 LECC、上述指定臂全称结论或三张种子的匹配替换结论已被解决的可靠依据。检索没有穷尽文献，不能作首创性保证。

- **已发表的工具。** [Alon 的网格定理](https://doi.org/10.1017/S0963548398003411)。Dvořák 的[期刊条目](https://doi.org/10.37236/12058)及[预印本定理 5、15 与源文](https://arxiv.org/html/2301.06571v1)，本次读了原文并使用定理 5 的一次系数约束，§2 也重述所需证明。[Schauz 的符号法](https://arxiv.org/abs/1705.00484)、[Fiol–Vilaltella 的端口奇偶](https://arxiv.org/abs/1308.0480)用于对照。没有把中心符号和法或已有矩方程算作本轮新结果。
- **预印本及配套代码。** Galié [分离稿 v3](https://doi.org/10.5281/zenodo.25488563)和[源码包](https://zenodo.org/records/25488563/files/arxiv_03.tar.gz?download=1)，paper.tex 第 532–658 行的 H2、菱形引理和定理 5.3，第 672–682 行的命题及游戏范围，anc/verify.js 的 h2Game 与 G8、N10 边表。$G_8$ 的 H1 见该稿定理及 [Tanaka 固定版本 Lean 主文件](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)。$N_{10}$ 的 H1 引用该稿命题 5.4(a)，涉及计算。本次没有重跑其 7,324 类或在线检验，未重编译外部 Lean 项目。
- **16 点输入。** Galié [三轨稿 v3](https://doi.org/10.5281/zenodo.25488594)及[源码](https://zenodo.org/records/25488594/files/pacchetto_01.tar.gz?download=1)，例 7.10 及 §10(3)。$G_{16}$ 的 H1 沿用项目的[单图稿及证书](https://github.com/Univeroc/cubic16-edge-choosability/tree/56924184feb2a6cebacc40bbaa913dfa7acf4627)，查阅本地同版说明，未重跑 1,858 个支持。公开单图稿与本次新增的多处替换结果分开。本文 §§1、2、4 不依赖三份 H1，§3 各图的结论只依赖各自的 H1。
- **范围参照。** [综述猜想 8.4](https://arxiv.org/html/2606.31702v1#S8.SS2)、[Jafari 的特殊完全图族](https://arxiv.org/html/2608.22895v2)、[McDonald 的 Galvin 定向](https://arxiv.org/abs/1508.01820)、[Bernshteyn–Kostochka 的 DP 下界](https://arxiv.org/abs/1705.04883)。[公开 LECC 规格](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean)本次读取的主命题仍含占位，不能单凭这一点判断全球状态。

### 5.2　内部依赖与实际核验

- 以 [正式进度](../PROJECT_STATUS.md) 为准。对照 共同避色、[局部色数 §§4–5](../A53/LECC_LOCAL_STAR.md#rigid)、[不可等量二分](../A53/LECC_PALETTE_BLOCKS.md)、[无紧奇割](../A53/LECC_TIGHT_CUT_REDUCTION.md) 的实际输入、两种色名与读回条件。§4.3 保留旧的短边布线骨架，增加独立辅助层与符号消去。
- 复读 [单边 H2](Galie16_H2.md)、[单边复核程序](../audit/check_galie16_h2.py)、[B 组的带标记矩阵](../B_COMPONENT/B_FIRST_OBSTRUCTION.md)、[全图计数](../A53/P0_FULL_COUNTS.md)、旧有界阶障碍及[高阶余式](../B_RESEARCH.md)。旧单边证书、$K_{2,3}$ 反对称块、单端强制与普通分组均有先例。本轮增加整数列公式、在其他边已替换时可传递的证书、无紧奇割下的固定阶限制。
- **核算 A。** 各点行列式分别展开，跨越已处理点集的边记录另一端尚需的指数，遇第二端时核对，整型加权。**核算 B。** 固定列 $j$，网格上界取 $t=b+\mathbf e_j$。在 $\prod_l\{0,\ldots,t_l\}$ 上枚举无冲突赋值，分母为各坐标阶乘之积，分子乘二项系数、符号、差因子及 $x_i-t_i$。由网格公式计算 $(X_i-t_i)P$ 的顶项，就同时得到这一列所有 $A_{ij}$。按较小下标在前计每个差因子一次，第二法只在三张简单图使用。两法共享图、边编号及待检目标，既不算外部独立复现，也不构成 Lean 验收。
- 另以固定一个点的行名枚举普通分解，核对 (1)、(2) 的适用列和对角。除三种子外，有两点三平行边、四点双重四圈、$K_4$ 与 $K_{3,3}$。不由这些算例推出任意 $k$。未扩大旧图阶搜索。全部有限检查成功。任何系数、覆盖或回乘不符都应停止使用相应结论，超时不计作否定。
- **停止位置。** 若无新的结构，继续调整模数或增加固定阶数无法解决 §4 的情形。一个具体的重启条件是证明可从任意零列输入中消去造成符号抵消的部分，同时保持同一套真实表的外部可扩张关系，且余图有严格下降量。现在仅知道人为添加的同表线路可读回，尚未证明一般输入具有这种分解。没有构造 LECC 反例。

### 5.3　如何复算

附录是完整的 Python 3.10+ 标准库程序，另存为 [audit/check_signed_h2.py](../audit/check_signed_h2.py)。在项目根目录运行下列第一条命令即可。若需要逐匹配证书，第二条命令会在当前目录生成三个文件，文件按独占新建方式写入，已有文件不会被覆盖。每项依次给匹配、最后替换边、依两端编号排列的两份证书。每份证书由行号及有符号系数对、目标坐标组成。校验器核对所有列。程序不需要网络或预存证书。

~~~powershell
python audit/check_signed_h2.py
python audit/check_signed_h2.py --export
~~~

实际摘要如下。最后一列为非空匹配数。

~~~text
diamond OK
G8  entries 2904  H2 support sizes {1: 24}        nonempty matchings 103
N10 entries 5880  H2 support sizes {1: 30}        nonempty matchings 333
G16 entries 25392 H2 support sizes {1: 46, 2: 2}  nonempty matchings 11077
PASS
~~~

## 附录　完整复核程序

```python
"""Exact checks for the signed pair formula. Python 3.10+, no dependencies."""
from itertools import combinations, permutations, product
from collections import defaultdict,Counter
from math import factorial,prod
from functools import lru_cache
from math import comb
import sys, json

def check(b):
    if not b: raise ArithmeticError("certificate mismatch")

def inv(a):
    return (-1)**sum(i>j for i,j in combinations(a,2))

def graphs():
    yield 'parallel',[(0,1)]*3
    yield 'double4',[(0,1),(0,1),(1,2),(1,2),(2,3),(2,3),(0,3),(0,3)]
    yield 'K4',list(combinations(range(4),2))
    yield 'K33',list(product(range(3),range(3,6)))
    yield 'G8',[tuple(map(int,z)) for z in '01 02 03 12 14 25 36 37 46 47 56 57'.split()]
    yield 'N10',[tuple(map(int,z)) for z in '01 02 03 12 14 25 34 36 47 58 59 68 69 78 79'.split()]
    F='102 207 324 824 548 568 163 016 213 537 435 637 605 507 678 728'.split()
    yield 'G16',[(i,j) for i,j in combinations(range(16),2) if len(set(F[i])&set(F[j]))==2]

def stars(E):
    return [tuple(i for i,e in enumerate(E) if v in e) for v in range(1+max(map(max,E)))]

def counts(E):
    S=stars(E); k=len(S[0]); m=len(E)
    check(all(len(s)==k for s in S) and len(S)%2==0)
    A=[[0]*m for _ in E]; N=Counter(); x=[-1]*m
    for c,i in enumerate(S[0]): x[i]=c
    def rec():
        if -1 not in x:
            z=prod(inv([x[i] for i in s]) for s in S)
            N[z]+=1
            for i,a in enumerate(x):
                for j,b in enumerate(x):
                    if a==b:A[i][j]+=z
            return
        def allowed(i):
            return set(range(k))-{x[j] for v in E[i] for j in S[v]}
        B,i=min(( (allowed(i),i) for i,t in enumerate(x) if t<0),key=lambda p:len(p[0]))
        for a in B:
            x[i]=a;rec()
        x[i]=-1
    rec()
    return N,A

@lru_cache(None)
def table(n):
    return [(a,inv(a)) for a in permutations(range(n))]

def coeff(E,skip,order):
    S=stars(E)
    T=[tuple(i for i in S[v] if i!=skip) for v in order]
    def get(b):
        states={():1}
        for s in T:
            after=defaultdict(int)
            for key,value in states.items():
                if not value:continue
                for perm,sign in table(len(s)):
                    need=dict(key)
                    for j,x in zip(s,perm):
                        if j in need:
                            if x!=need.pop(j):break
                        elif x<=b[j]:need[j]=b[j]-x
                        else:break
                    else:after[tuple(sorted(need.items()))]+=sign*value
            states=after
        return states.get((),0)
    return get

def reduce3(A):
    R={}
    for j,a in enumerate(A):
        v=[x%3 for x in a]+[int(i==j) for i in range(len(A))]
        for i,b in sorted(R.items()):
            if v[i]:v=[(x-v[i]*y)%3 for x,y in zip(v,b)]
        if any(v[:len(a)]):
            j0=next(j for j,x in enumerate(v) if x)
            v=[x*v[j0]%3 for x in v]
            for i,b in list(R.items()):
                if b[j0]:R[i]=[(x-b[j0]*y)%3 for x,y in zip(b,v)]
            R[j0]=v
    return R

def matcher(E):
    def rec(i,O,M):
        yield M
        for j in range(i,len(E)):
            if not O.intersection(E[j]):yield from rec(j+1,O|set(E[j]),M+(j,))
    return rec(0,set(),())

def witness(A,M):
    # Leave all columns in place. Both the rows used and the final
    # nonzero coordinate(s) have to avoid M.
    rows=[i for i in range(len(A)) if i not in M]
    R=reduce3([A[i] for i in rows])
    H=sorted(set(R)-set(M))
    m=len(A)
    def attempt(idx):
        b=[sum(R[i][q] for i in idx)%3 for q in range(m+len(rows))]
        P=[j for j in range(m) if b[j]]
        if len(P)>2 or not P or any(j in M or b[j]!=1 for j in P):return
        L=[(i,x if x==1 else -1) for i,x in zip(rows,b[m:]) if x]
        check(all(sum(t*A[i][j] for i,t in L)%3==int(j in P) for j in range(m)))
        return L,P
    for i in H:
        if sum(R[i][:m])==1:
            v=attempt([i])
            if v:return v
    for i in H:
        v=attempt([i])
        if v:return v
    for i,j in combinations(H,2):
        if all((x+y)%3==int(l in (i,j)) for l,(x,y) in enumerate(zip(R[i][:m],R[j][:m]))):
            v=attempt([i,j])
            if v:return v

def grid_column(E,e,b,j):
    # Interpolate (X_i - t_i) P simultaneously for every row i.
    J=[l for l in range(len(E)) if l!=e]
    adj={l:[q for q in J if q!=l and set(E[q]).intersection(E[l])] for l in J}
    t=b[:];t[j]+=1
    check(sum(t[l] for l in J)==1+sum(map(len,adj.values()))//2)
    den=prod(factorial(t[l]) for l in J)
    D={l:{*range(t[l]+1)} for l in J}
    z={};num=[0]*len(E)
    def rec(w):
        if not D:
            for i in J:num[i]+=w*(z[i]-t[i])
            return
        l=min(D,key=lambda a:len(D[a]))
        V=D.pop(l)
        for x in V:
            z[l]=x
            m=comb(t[l],x)*(-1)**(t[l]-x)*w
            change=[]
            for q in adj[l]:
                if q in D:
                    if x in D[q]:
                        D[q].remove(x)
                        change.append(q)
                else:m*=x-z[q] if q<l else z[q]-x
            rec(m)
            for q in change:D[q].add(x)
            del z[l]
        D[l]=V
    rec(1)
    check(all(n%den==0 for n in num))
    return [n//den for n in num]

def diamond():
    for j in range(-1,7):
        Z=Counter()
        for states in product(table(3),repeat=4):
            t=[0]*7
            for (perm,sg),star in zip(states,[(0,2,3),(1,4,5),(2,4,6),(3,5,6)]):
                for i,x in zip(star,perm):t[i]+=x
            if all(t[i]==2+(i==j) for i in range(2,7)):
                a=2+(j==0)-t[0];b=2+(j==1)-t[1]
                if 0<=a<=2 and 0<=b<=2:Z[a,b]+=prod(q for p,q in states)
        check(all(Z[a,b]==((2 if j in (-1,0,1,6) else -1) if a+b==2+(j>=0) else 0)
                  for a,b in product(range(3),repeat=2)))
    print('diamond OK')

def certify(name,E):
    S=stars(E); k=len(S[0]); m=len(E); n=len(S)
    seed=name in ('G8','G16','N10')
    N,F=counts(E); s=N[1]-N[-1]
    print(name,'signs',dict(N),'nonzero columns',sum(any(r) for r in F),flush=True)
    if seed:check(s==0 and len(set(E))==m)
    order=(0,7,6,8,1,12,13,9,11,5,14,15,2,3,4,10) if name=='G16' else tuple(range(n))
    full=coeff(E,None,order)
    sign=(-1)**((n//2)*(k*(k-1)//2))
    check(full([k-1]*m)==sign*factorial(k)*s)
    mats={}; total=0
    for e in range(m):
        J=[i for i in range(m) if i!=e]
        get=coeff(E,e,order)
        for i in J:
            b=[k-1]*m;b[i]-=1;b[e]+=1
            check(full(b)==sign*factorial(k-1)*(k*F[i][e]-s))
        for w in E[e]:
            U=set(S[w])-{e}
            b=[k-1-(i in U) for i in range(m)]
            d=sign*(-1)**(sum(S[v].index(e) for v in E[e])+k-1)
            check(get(b)==d*factorial(k-1)*s)
            A=[[0]*m for _ in E]
            for h in (J if seed else U):
                g=grid_column(E,e,b,h) if seed else None
                for i in J:
                    c=b[:];c[i]-=1;c[h]+=1
                    A[i][h]=get(c)
                    if h in U and i!=h:check(A[i][h]==d*factorial(k-2)*(k*F[i][h]-s))
                    if seed:
                        check(A[i][h]==g[i]);total+=1
            if seed:mats[e,w]=A
    if not seed:return
    how=Counter(); cert=[]; sizes=Counter()
    for M in sorted(matcher(E),key=len):
        if not M:continue
        sizes[len(M)]+=1
        for e in M:
            codes=[witness(mats[e,w],M) for w in E[e]]
            if all(codes):
                cert.append([M,e,codes])
                if len(M)==1:
                    for w,(L,P) in zip(E[e],codes):
                        how[len(P)]+=1
                        if len(P)==2:print('pair',e,w,L,P)
                break
        else:raise ArithmeticError(('no removable edge',name,M))
    # Independent count of matchings via the first remaining vertex.
    @lru_cache(None)
    def count(t):
        if not t:return 1
        a=min(t);rest=t-{a}
        return count(rest)+sum(count(rest-{b}) for b in rest if (a,b) in E or (b,a) in E)
    check(len(cert)==len({M for M,_,_ in cert})==count(frozenset(range(n)))-1)
    print(name,'entries',total,'H2 support sizes',dict(how),'nonempty matchings',len(cert),dict(sizes),flush=True)
    if '--export' in sys.argv:
        with open(name+'_witness.json','x',encoding='utf8') as f:json.dump(cert,f)

if __name__=='__main__':
    diamond()
    for name,E in graphs():certify(name,E)
    print('PASS')
```
