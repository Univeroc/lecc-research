# 临界秩下的交集结构与可删整行

2027-01-02 · 原任务 switchrank · 图论为手证自查。两组示例用独立方式枚举普通分解、同一脚本内比较结果，未独立外审，未作 Lean 形式化。

本稿沿用[公共行稿](../LECC_SIGNED_COMMON_ROW.md)和[三色起点](../DIRECT_RANK_TWO177.md)。只改本分题文件。**已推进**任意次数的局部充分条件，十点实例能严格区分新条件与公共行稿 §1 的旧树条件。**尚缺**无附加条件排除全部临界秩的论证。一般静态列表边染色猜想仍未解决。

## 0　检索与三项边界

先阅本轮共用 jointcore177 的检索结果、原始论文摘要、Goel 两交稿和局部限制稿、在线反例与协作 Lean 源码。再联网查 [arXiv 美式](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20coloring%22)、[英式](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20colouring%22)、signed 1-factorizations、common palette、[Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring)、[英式](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)及 GitHub 仓库和源码。自行查询时 Palomar 修订 4995。特定整句组合查询为空，检索不穷尽。

[Schauz](https://arxiv.org/abs/1705.00484)用普通一因子分解符号和，[Jafari v2](https://arxiv.org/abs/2608.22895v2)限特定图族。[Goel 禁色稿](https://github.com/david44hello/paper_list_edge_colouring_forbidden_colours)、[偏好划分稿](https://github.com/david44hello/paper_list_edge_colouring_preference_splits)为作者公开稿，星禁色和局部划分前提不能直接套到任意表。[RigidRemovableFactor 源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/RigidRemovableFactor.lean)有自身前提。[在线反例源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample)与[静态待证规格](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean)范围不同。未查得已核实的一般证明或本稿临界秩结论。未声称首创。

在线检查　先给定全套静态表，之后才按所有边的名字作交集和选行。  
核定向检查　删行后用余图的非零符号和，不假定核完美定向。  
DP 检查　同名坐标跨边共享，整行用同一个名字时每条余边至多失去一项。任意局部对应缺少此性质。

## 1　输入与结论

$G$ 是非空有限无自环 $k$ 正则多重图，允许平行边，$k\ge3$，有普通 $k$ 边染色。令 $p=k-1$。每表先任取 $k$ 项，$A$ 是以实边作行、真名作列的零一示性矩阵。普通分解 $F$ 把边集分成 $k$ 个完美匹配，不计行名。符号 $\epsilon_F$ 是各点按固定槽序读行名的排列符号之积。记
$$
 C=\sum_F\epsilon_F,\quad w_M=\sum_{F\ni M}\epsilon_F,\quad
 \nu_{ef}=\sum_{M\ni e,f}w_M,\quad
 r_{ef}=\sum_{M\ni e,f}w_M(k\mathbf1_M-\mathbf1_E).
$$
$C\ne0$ 已可直接收尾。假定 $C=0$。选定一份 $w_M\ne0$ 的普通行 $M$，以及以实边集 $H\supseteq M$ 为点的连通图 $J$。$J$ 的连线 $t=ef$ 要求 $\nu_t\ne0$，且
$$
 m=\gcd_{t\in J}\frac{p}{\gcd(p,\nu_t)}>1 .
$$
单点 $H$ 时直接在 $M$ 用一色。以下 $J$ 非空。公共行稿允许的素数幂 $q=\ell^a\mid p$、$q\nmid\nu_t$ 的同一棵树满足本条件。允许额外加入连线，须重算秩。对任一 $t_0\in J$ 令
$$
 \rho_t=-r_t/\nu_t,\qquad
 d_J=\dim_{\mathbb Q}\operatorname{span}\{[\rho_t]:t\in J\},\quad
 a_J=\dim_{\mathbb Q}\operatorname{span}\{[\rho_t-\rho_{t_0}]:t\in J\},
$$
方括号表示模去 $\operatorname{row}_{\mathbb Q}\nu$。$a_J$ 是归一化各行的仿射维数，与 $t_0$ 无关，$a_J\le d_J\le a_J+1$。

**定理 A。** 以下任一条件保证任意每边至少 $k$ 项的静态列表可染。

1. $a_J\le k-2$。特别地，能以 $k-1$ 条或更少连线连接包含 $M$ 的 $H$ 即可。
2. $d_J\le k-1$ 且 $\alpha(J[M])\le m$。这里 $J[M]$ 是在选定行的实边上取的诱导图，$\alpha$ 表示独立数。若所有 $\nu_t$ 与 $p$ 互素，右端为 $k-1$。
3. §3 的标签条件、§4 的全局计数附加条件也可单独使用。

每种收尾的逻辑相同。假设有坏表，若 $M$ 上有一共同真名，则给 $M$ 全部用它。删去 $M$ 的余图无名普通分解符号和为 $\pm w_M\ne0$，因为固定 $M$ 为最后一行所需的槽置换与其余行无关。每条余边删该名后还有至少 $k-1$ 项，依非零符号和判据可染，矛盾。下文因而始终假定 **$M$ 无共同真名**。若另有已证定理覆盖该余图，行权条件也可换成这种收尾权限。

## 2　交换图与整除

由[双标记交换稿式 (4)、(9)、(10)](../LECC_SIGNED_EXCHANGE.md#mod-p)，$\nu A=0$。若 $t=ef$ 的两表不同，称 $t$ 变化。两表交集 $B_t$ 恰有 $p$ 项，写 $b_t=\mathbf1_{B_t}$。对每个 $\ell\mid m$，在 $\ell$ 局部整环中有
$$
                 \rho_t A\equiv b_t\pmod{\ell^{v_\ell(m)}}.       \tag{1}
$$
确实，整式给 $-r_tA-\nu_t b_t\equiv0\pmod p$，将每个系数先除去 $\nu_t$ 的 $\ell$ 幂再除单位即可。式 (1) 只断言变化连线，未断言等表时也有这一同余式。

把 $J$ 的等表连线缩并。若没有变化，$M$ 已有共同名。否则每个缩并点都接一条变化连线，故 $H$ 中每张表都包含某个 $B_t$。共享一个缩并点的两个不同交集都是某一张 $k$ 元表的 $p$ 元子集，恰相差一次替换。

以所有 $B_t$ 的并为点集，若上述一对交集互换了 $i,j$，就在颜色 $i,j$ 间连边。记此图的连通块为 $C_1,\dots,C_s$，整图的点在此处是真名。因为缩并后连线可以经相继共点的连线互达，所有 $B_t$ 在 $C_h$ 中所取数目是常数 $r_h$。每个 $r_h\ge1$。若 $r_h=|C_h|$，这块名字在全部表上出现，矛盾。因此 $|C_h|\ge r_h+1$。

每一条换名边贡献 $b_t-b_{t'}=\pm(\mathbf e_i-\mathbf e_j)$。每块任选生成树，删除该块一个根坐标后，森林差行的方阵行列式为 $\pm1$，可逐叶展开。因此在任意域上
$$
 \dim\operatorname{span}\{b_t-b_{t'}\}
    =\sum_h(|C_h|-1)\ \ge\ \sum_h r_h=p.                       \tag{2}
$$
等号左侧的上界来自每块坐标和为零。由 (1) 这些差行的模 $\ell$ 秩至多 $a_J$，因为 $\nu A=0$ 且非零模素数子式在有理数上非零。得定理 A 第一项。

假定 $d_J\le p$，则 $d_J=a_J=p$，每块恰漏一个名字。进一步
$$
                        m\mid r_h\quad(1\le h\le s).            \tag{3}
$$
取刚才森林的 $p$ 个差行，在每个 $\ell\mid m$ 处改用相应的 $(\rho_t-\rho_{t'})A$。同一子式在局部整环是单位。它们在有理数上张成全部变化行 $\rho_t A$，且表示系数在局部整环中，因为可只用该子式求解。每个差行在每块的坐标和为零模 $\ell^{v_\ell(m)}$，所以每个 $\rho_t A$ 的对应和也如此。由 (1) 就有 (3)。

**缺名的分布。** 对每个 $h$，$H$ 的每张表在 $C_h$ 中至多漏一项。$M$ 上无共同名迫使每个 $i\in C_h$ 都有一条实边漏它。为同一块各名字选的实边必互不相同。若两条代表边在 $J$ 中相连，该连线必变化，交集却漏同一块的两个名字，矛盾。故
$$
                  \alpha(J[M])\ge\max_h |C_h|\ge m+1 .
$$
这证明定理 A 第二项。特别地，$m=p$ 迫使只有一个 $k$ 元核心 $B$，$H$ 中每表为 $B$ 或 $B-\{i\}+\{u\}$，其中 $u\notin B$。每个 $i$ 需在 $M$ 上有缺名代表，且任意两个不同缺名的代表之间没有连线。这也解释了 [三色稿](../DIRECT_RANK_TWO177.md)的三角形结构。

## 3　用原图的最后一维检验缺名分隔

本节先取某个素数 $\ell\mid p$，要求所选 $J$ 的各 $\nu_t$ 是 $\ell$ 单位。取 $\operatorname{row}_{\mathbb Q}\nu$ 的消元基，令 $P$ 是按该基消去主列的线性映射。可保证 $P$ 在 $\mathbb Z_{(\ell)}^E$ 取局部整值。做法是逐个处理输入行，用前面的主行消去已用主列，再在非零余行中选 $\ell$ 赋值最小的坐标为主元，把该行除以主元。得到的单位主行所有系数都局部整。记
$$
             \lambda_t=P(\rho_t)\bmod\ell,\qquad
             V=\operatorname{span}_{\mathbb F_\ell}\{\lambda_t:t\in J\}.
$$
这是图数据。$\dim V\le d_J$。由 $\nu A=0$，右乘 $A$ 在 $V$ 上给出线性映射，且每个变化连线的 $\lambda_t$ 映到 $b_t$。

假定 $d_J\le p$。无共同名时，(2) 迫使 $\dim V=p$，标签的仿射维数也为 $p$，右乘 $A$ 在 $V$ 上单射，其像恰是各个 $C_h$ 上零和空间的直和。以下任一必须条件失败即得可染。

* **任意块数。** 对每个核心名 $i$，令 $\eta_i\in V^*$ 是右乘 $A$ 后取第 $i$ 坐标。只保留 $\eta_i(\lambda_t)\ne0$ 的连线，$M$ 必不再连通。因为等表步不改变是否有 $i$，保留的变化步两边都有 $i$。$M$ 中既有漏 $i$ 者，也有漏该块其他名而含 $i$ 者。所有 $\eta_i$ 张满 $V^*$。因此可枚举图上全部泛函，若能拆开 $M$ 的泛函张成维数小于 $p$，就能收尾。
* **只有一块。** 每个 $B-\{i\}$ 的变化都对应唯一一个标签 $v_i$。每个 $i$ 都会出现，因为漏 $i$ 的表与相接变化交集都漏 $i$。$k$ 个标签互异，总和为零，任意 $k-1$ 个线性独立。这由 $b_i=\mathbf1_B-\mathbf e_i$ 在 $\mathbb F_\ell$ 上的唯一关系直接得到。删除标签恰为 $v_i$ 的全部连线后，$M$ 必拆开。跨越漏 $i$ 与不漏 $i$ 的一步必须变化且恰有该标签。特别地，如果不足 $k$ 个不同标签各自能单独拆开 $M$，已可收尾。
* **若 $J$ 为所有 $\nu_t\not\equiv0\pmod\ell$ 连线的一个完整分量。** 每个实际变化的标签子图还必须含圈。取产生该标签的两张不同表，只留两表类之间连线。由[整表列消去](../LECC_SIGNED_EXCHANGE.md#mod-p)，这张二部图每个非孤点的相邻权重和模 $\ell$ 都为零，所以每个非孤点至少两邻，有限性给圈。这些连线同为该标签。这里不能把整分量条件省成任意生成树。

这些条件只需原图的有限消元和连通性，不必枚举静态表。若各 $\nu_t$ 含 $\ell$ 因子，则上述 $P(\rho_t)$ 可能不局部整，§2 仍然成立。若另行确认所有 $P(\rho_t)$ 都局部整且 $\ell\mid m$，本节也照用。

## 4　加入整套行计数的秩界

令 $b_M=\mathbf1_M^{\mathsf T}A$，$U=\mathbf1_E^{\mathsf T}A$，
$$
 S=\operatorname{span}_{\mathbb Q}\{b_M-U/k:M\text{ 出现在任一普通分解中}\},\quad K=S^\perp .
$$
这里 $b_M$ 是普通行的计数，$b_t$ 才是连线交集。假定坏表的 $d(L)=\dim S\le p$，例如由[联合计数上界](../LECC_U3_PRIOR.md#joint-direction) $m(G)\le p$ 保证。可用这个假设替换 §2 的 $d_J\le p$，因为每个 $\rho_t A\in S$。也可在已有限制的每个分支分别检查。本节保留 §1 的连通与 $m>1$ 条件。

**定理 B。** 无共同名时必有一个 $k$ 元核心 $B$，无需 $m=p$。更且
$$
 S=\{x:\operatorname{supp} x\subseteq B,\ \sum_{i\in B}x_i=0\}. \tag{4}
$$
所有 $u\notin B$ 在全图每份普通分解的每一行中出现次数相同。若两边 $e,f\in H$ 漏不同核心名，则对每个完整行计数向量 $b$，
$$
             \sum_{N:\,e,f\in N,\ b_N=b}w_N=0 .                 \tag{5}
$$
此式无需 $ef\in J$，也无需 $\nu_{ef}\ne0$。特别地，若在 $M$ 上按全部整数非零 $\nu$ 连线的图独立数小于 $k$，即保证可染。更一般地，若已按图算出某个允许的行计数分组，按任一组式 (5) 左侧非零连线后取并，同样检查。只知某一更细分组的和非零，不一定能推出实际组和非零。

**证明单块。** §2 的森林差行已在 $S$ 中给出 $p$ 维，故它们张满 $S$。取 $\ell\mid m$，删去每块的一个根坐标，森林单位子式说明，模 $\ell$ 后的正交核恰由每块常数函数和块外任意函数组成。每个这类模 $\ell$ 向量可提升到 $K$ 的局部整向量。只要先任取被删的根和块外坐标的提升，再由该单位子式求出其他坐标即可。

任取一次变化，写两表为 $D+\{a\},D+\{b\}$，其中 $D=B_t$。$a,b$ 不可能是同一块中的两个名，因为 $D$ 在每块仅漏一个。因此存在 $u\in K$ 使 $u_a\ne u_b$。用[特征零稿 §3.4 式 (10)](../LECC_SIGNED_CHARACTERISTIC_ZERO.md#transport)。对任意整数 $u\in K$ 置 $z_i=t^{u_i}$，则某个 $R\in S$ 满足
$$
 (z_a-z_b)\left[p^2-
     \left(\sum_{i\in D}z_i^{-1}\right)
     \left(\sum_{i\in D}z_i+R(z)\right)\right]=0 .
$$
当 $u_a\ne u_b$，第一括号内的 Laurent 和是单位，因其与另一个 Laurent 多项式的积为非零常数。比较最高、最低次数且各项系数为正可见 $u$ 在 $D$ 上恒定。其他 $u$ 先加一个区分 $a,b$ 的方向再减去，清分母可推广至全部 $K$。相继共一个缩并点的两个交集至少有 $k-2\ge1$ 个共同名，故 $K$ 上每个向量在交集总并上恒定。于是 $S$ 包含该并内所有坐标差，其维数至少 $p+s-1$。只能 $s=1$，得到 (4)。

**证明逐组消失。** 取 $e,f$ 的表分别为 $H_i+\{u\},H_j+\{v\}$，其中 $H_i=B-\{i\},H_j=B-\{j\}$，$i\ne j$，$u,v\notin B$ 可相同。用[特征零稿式 (4)](../LECC_SIGNED_CHARACTERISTIC_ZERO.md#identities)除以 $\nu$ 之前的原式。其推导不除以 $\nu$，可对照[分组稿 §2.1](../LECC_SIGNED_FIBRES.md#identity)。设 $a=N_F(e), b=N_F(f)$ 为含所标边的普通行，$I=[a=b]$。以 $\langle\cdot\rangle$ 表示按 $\epsilon_F$ 求和。保持 $z_i$ 在 $B$ 上独立，块外各名一律赋值 $t$。由 (4)，每个普通行权重的 $t$ 因子相同，约去后令
$$
 W_N=\prod_{h\in B}z_h^{-b_N(h)},\quad
 c=\langle I W_a\rangle,\quad J_0=p\left\langle I\sum_{N\in F}W_N\right\rangle-kc .
$$
这里同赋值只在已证的多项式恒等式中使用，即使 $H$ 之外某表有多个块外名也无妨。记 $P_i=\prod_{h\in H_i}z_h,\ Y_i=\sum_{h\in H_i}z_h^{-1}$，同样定义 $P_j,Y_j$。原式化为
$$
   P_i t\{J_0-(Y_i+t^{-1})(c t+E_0)\}
   =P_j t\{J_0-(Y_j+t^{-1})(c t+F_0)\},                          \tag{6}
$$
其中 $E_0,F_0$ 不含 $t$。理由是 $k b_a-U$ 在块外为零，$\langle W_a b_b\rangle$ 的块外各项是常数乘 $\langle W_a\rangle=0$，后者来自[单行消去](../LECC_SIGNED_EXCHANGE.md)。交换 $a,b$ 同理。因此两边括号内的线性型在外名处仅剩各自一项 $c t$。

比较 $t^2$ 得 $(P_iY_i-P_jY_j)c=0$。$P_iY_i$ 是在 $H_i$ 上的 $k-2$ 次初等对称式，含 $z_j$ 的项存在而 $P_jY_j$ 不含 $z_j$。故 $c=0$。再比较独立核心变量的 Laurent 系数即得 (5)，因为块外行计数是固定的。定理 B 证毕。

## 5　计算检验与比较范围

以下实边按列出次序从零编号。程序依赖本目录上一级的 [verify_signed_common_row.py](../verify_signed_common_row.py) 及 [check_signed_pairs.py](../check_signed_pairs.py)。前者收集计数，后者分别按首星固定行名和完美匹配枚举全部无名分解，并把星排列符号与交叉数符号校验到全局反号。示例搜索用 NetworkX 3.6.1，最终检验只需 Python 标准库。搜索文件 [rank_search.py](rank_search.py)、[rank_mod_search.py](rank_mod_search.py) 使用模 1009 筛选候选，证明中的秩由有理精确消元取得。

### 5.1　旧树无任何选择可用的十点图

[核验 rank_verify.py](rank_verify.py)。边表为

~~~text
01 03 05 09 13 16 17 24 25 28 29 34 35 45 48 67 68 69 78 79
~~~

$k=4$，共 12 份无名分解，$C=0$，$\operatorname{rank}\nu=4$，20 个非零权行。取
$$
 M=(0,7,12,16,19),\quad T=((0,16),(0,17),(0,19),(7,16),(12,17)).
$$
沿上述次序 $\nu_t=(-5,5,-5,-4,4)$，$w_M=-4$，另算余图符号和为 $4$。$d_T=3$，$a_T=2$，定理 A 第一项收尾。

为什么对旧条件的比较覆盖所有树。$p=3$ 只有模三一种选择。44 条许可连线模去有理 $\nu$ 行空间后，非零余类按比例合并得 16 个方向。任一旧 $d_T\le2$ 的树，其所用方向必落在由其中至多两个方向张成的空间内。对大小 $0,1,2$ 的全部候选共 $1+16+120=137$ 组，取余类落入对应张成空间的所有许可连线，检查其连通分量，没有一个包含任一非零权行。故旧公共行稿 §1 的树判据确实不能处理这张图。没有拿它与特征零、联合计数、额外整除或其他已有方法作全面排他比较。

### 5.2　仿射维数仍为临界值的十四点图

[核验 rank_local.py](rank_local.py) 内有完整边表。$k=4$，112 份无名分解，$C=0$，68 个非零权行，$\nu$ 的有理秩 11、模三秩 10。取所有 172 条模三非零连线，目标行 $M=(0,6,12,14,18,25,27)$，$w_M=-5$，余图符号和为 $5$。所用图上 $d_J=a_J=3$，标签的线性维数、仿射维数也都是 3。$J[M]$ 有 14 条连线，独立数 2，小于 4。21 种标签逐一删除，没有一种能拆开 $M$，亦可用 §3 第二项。仅枚举能拆开 $M$ 的线性泛函时得到 9 个含零泛函，恰好仍张满三维，说明单块标签检验在这份证据上更有力。

这张图另有能用旧树处理的行 $(3,4,8,17,18,23,26)$，只作本节条件的实例。精确复算命令及[输出](rank_results.txt)如下。

~~~powershell
python -B audit/active177/rank_verify.py
python -B audit/active177/rank_local.py
~~~

## 6　剩余问题

只约束局部 $d_J$ 时未证明所有块一定合一。即使只有一个核心，也未排除 $M$ 的 $k$ 个缺名代表互不相连、分隔标签均存在且分组和抵消的情形。§4 不允许从局部秩直接推出全体行计数秩界。§5 为两个有限实例的证据，未推断一般猜想。若 $\nu$ 全零或合格连线无法覆盖目标行，以上条件不会自动提供这样的行。
