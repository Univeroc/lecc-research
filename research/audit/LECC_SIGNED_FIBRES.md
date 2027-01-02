# 按整行计数细分带符号的同行矩阵

2027-01-01 北京时间 · 陈冯鹏宇提出一般静态 LECC 目标，Codex 推导与自查。沿[联合维数与零行 §18](LECC_U3_PRIOR.md#joint-direction)、[特征零节点式 §2.2](LECC_SIGNED_CHARACTERISTIC_ZERO.md#identities)及[双标记交换](LECC_SIGNED_EXCHANGE.md)推进。图论部分是待独立复审的手证。

在线检查　先固定整套静态表，保留每一普通行内所有表色的计数。  
核定向检查　只用带号求和、普通分解和具体的染色构造。  
DP 检查　同一个真名在所有出现位置共用一个变量，合并变量只作用于已成立的恒等式。任意局部对应不保此性质。

<a id="scope"></a>
## 1　结论

$G$ 是非空有限无自环 $k$ 正则多重图，$k\ge3$，有普通正常 $k$ 边染色。平行边分开编号。以下谈可染时均指正常列表边染色。

* **逐表结论。** 若 $m(G)\le1$ 且给定的恰 $k$ 元表有 $d(L)=1$，则可染。无需非零同行图的活跃部分连通，零行位置的数量和分组数均不限。
* **逐图结论。** 若 $C=0$、$m(G)\le1$，且非零同行图的活跃部分连通，则任给每表至少 $k$ 项均可染。这从[原定理 18](LECC_U3_PRIOR.md#joint-direction)去掉了零行分组至多三组或排除其式 (72) 正整数核的要求。不假设存在一条权重非零的可删匹配。$C\ne0$ 本身已有符号和判据。

本节不声称 $m(G)$ 总至多一。特别是整块同行矩阵全零的图自动不满足这个界。逐图结论中保留连通假设的地方是 $d(L)=0$ 分支。

### 1.1　记号与联合维数

一份无名普通分解 $F$ 将边分成 $k$ 份完美匹配，记 $M_F(e)$ 为含 $e$ 的一份。$\mathcal M$ 为这些实际出现过的完美匹配的集合。按各点固定的槽序求行号置换的符号之积 $\epsilon_F$，该值不依赖统一的行名，原因是点数为偶数。记 $\langle X\rangle=\sum_F\epsilon_F X_F$。置
$$
 C=\langle 1\rangle,\quad \nu_{ef}=\langle [M_F(e)=M_F(f)]\rangle,\quad
 w_M=\langle[M\in F]\rangle,\quad b_M=\sum_{g\in M}\mathbf1_{L_g}.
$$
$U=\sum_e\mathbf1_{L_e}$，$d(L)$ 是矩阵 $(b_M-U/k)_{M\in\mathcal M}$ 的有理秩。$\nu$ 的非零行位置称活跃，零行位置集记 $Z$。活跃部分以活跃边为点，用 $\nu_{ef}\ne0$ 的不同边对连线。

对边权 $x$ 令 $\Phi(x)_M=\sum_{e\in M}x_e-\frac1k\sum_e x_e$。假定 $C=0$。在有理空间 $\Phi(\ker\nu)$ 中，取子空间 $D$，按 $M$ 在 $D$ 上的坐标函数分组。对每一组 $\mathcal B$ 均要求
$$
                 \sum_{M\in\mathcal B}w_M\mathbf1_M=0.             \tag{1}
$$
$m(G)$ 是所有这类 $D$ 的最大维数。等价地，取一批边权，看所有匹配上这批权重的和组成的向量，按向量相同分组。若各组满足 (1)，各边权自动落在 $\ker\nu$ 内，因把组式乘相应权重的组值再求和即得。它们经 $\Phi$ 后的秩至多 $m(G)$。这就是原稿式 (69)。

若给定表无解，由[交换稿式 (4)](LECC_SIGNED_EXCHANGE.md)有 $C=0$，且按 $b_M$ 分组满足 (1)。所以 $d(L)\le m(G)$。对 $e,f$ 及计数向量 $b$ 定义
$$
 N^b_{ef}=\sum_{\substack{M\in\mathcal M\\b_M=b}}w_M[e\in M][f\in M].
$$
有 $\sum_b N^b=\nu$。对任意点 $v$、任意边 $g$，$\sum_{e\ni v}N^b_{eg}=0$，因为每行恰过该点一次。这些等式在 $e=g$ 时也使用 (1)。

<a id="identity"></a>
## 2　保留一个有限节点

假设表无解、$d(L)=1$。取某个行计数 $b_0$ 和本原整数向量 $\lambda$，使 $b_M=b_0+n_M\lambda$，$n_M\in\mathbb Z$。理由是各差向量张成一条有理直线，除去一个非零整数差向量的坐标公因数后，任意同线整数向量是它的整数倍。每行总表长相同，故 $\sum_i\lambda_i=0$。记
$$
 p=k-1,\quad t=\prod_i z_i^{-\lambda_i},\quad
 S=\sum_i\lambda_i z_i,\quad x_A=\sum_{i\in A}z_i,\quad
 Y_A=\sum_{i\in A}z_i^{-1},\quad P_A=\prod_{i\in A}z_i .
$$
固定不同实边 $e,f$，记 $A=L_e,B=L_f$，$a=M_F(e), b=M_F(f)$，$I=[a=b]$，$n_*=\sum_{M\in F}n_M$ 是常数。令
$$
\begin{aligned}
 c(t)&=\langle I t^{n_a}\rangle,\quad
 J(t)=p\left\langle I\sum_{M\in F} t^{n_M}\right\rangle-k c(t),\\
 D_0(t)&=\langle I t^{n_a}(k n_a-n_*)\rangle,\\
 E(t)&=D_0(t)-p\langle t^{n_a}n_b\rangle,\qquad
 F_0(t)=D_0(t)-p\langle t^{n_b}n_a\rangle.
\end{aligned}
$$
注意 $c$ 的各项系数正是 $N^{b_0+j\lambda}_{ef}$。由[特征零稿式 (4)](LECC_SIGNED_CHARACTERISTIC_ZERO.md#identities)约去公共行因子 $\prod_i z_i^{-b_0(i)}$ 后得到
$$
 P_A[J-Y_A(c\,x_B+E S)]=P_B[J-Y_B(c\,x_A+F_0 S)].              \tag{2}
$$
**式 (2) 对 $\nu_{ef}=0$ 也成立。** 原稿 §2 开头为后面的除法设 $\nu_{ef}\ne0$，此处只用除法之前的节点式。为明确这一点，下面直接从[交换稿式 (2)–(3)](LECC_SIGNED_EXCHANGE.md)复推。

### 2.1　复推节点式的适用范围

使用真色列 $V_i(z)=(u_i-z)^{-1}$，每点作行列式。若无解，每种真色选择都在某点有重复列。每条边 $g$ 的任意加权可用 $r_g(X)=\sum_{j\in L_g}w_{gj}/(X-z_j)$ 表示，矩阵的异号项为 $(r_g(u_i)-r_g(u_j))/(u_j-u_i)$，同号项为 $-r'_g(u_i)$。令 $D(X)=\prod_i(X-u_i), A_g(X)=\prod_{j\in L_g}(X-z_j)$。普通边取 $r_g=1-D/A_g$，只剩同号项 $D'(u_i)/A_g(u_i)$。

一处标记不可能造成两端异号，因为各行在全部点出现偶数次。单标记的同号项可任意指定，矩阵 $((u_i-z_j)^{-2})$ 的行列式在独立变量上非零，将每个 $z_j$ 配不同节点，清对应平方分母再代入只剩配对项。故普通同号权下，固定一边行号的和仍为零。保留一个行节点为零，其余趋于无穷，提出所有行共有的因子后即得按整个 $b_M$ 分组的 (1)。

在两处标记分别指定节点值函数并交换它们作差。异号项若出现，两个标记端的无序行号对必相同，异号项乘积不随交换而变，故只需计算普通同号项。节点取零和 $\rho$ 乘所有 $p$ 次单位根，$D=X^k-\rho^p X$。第一标记使用 $r_g=A_g(0)(\rho^p-X^p)/A_g(X)$，第二标记使用 $r_g=X-D(X)(X-x_{L_g})/A_g(X)$。二者的分子次数均小于 $k$，节点值与边表无关。同号项先除以普通项，第二标记再去掉与行号无关的 $-x_{L_g}$，合法性来自单标记消去。写 $s_g=A_g(0)$，直接求导两标记分别得到

| 节点 | 第一标记 | 第二标记 |
|---|---|---|
| $0$ | $s_gY_{L_g}$ | $s_g/\rho^p$ |
| $u\ne0$ | $s_g/u$ | $(p-1)u/p+x_{L_g}/p+O(\rho^{-1})$ |

固定零节点分给 $m\in F$。因各行等长，普通项略去全局公共因子后为
$$
 t^{n_m}\left(1+\sum_{j\ne m}\frac{b_j(z)}{u_j}+O(\rho^{-2})\right),
 \qquad b_j(z)=\sum_i b_j(i)z_i .
$$
平均非零节点的所有排列，异行节点比的均值为 $-1/(p-1)$。对 $m$ 求和，取 $\rho^0$ 系数乘 $p/(-1)^k$。

* $m=a\ne b$ 给 $P_A Y_A t^{n_a}(x_B+p b_b(z)-U(z)+b_a(z))$，其中 $U(z)=\sum_i U(i)z_i$。对所有分解求带号和再扣除 $I=1$ 部分，利用 (1) 的 $\langle t^{n_a}\rangle=\langle n_a t^{n_a}\rangle=0$，得到 $-P_A Y_A(c x_B+E S)$。$m=b\ne a$ 同理给 $P_B Y_B(c x_A+F_0 S)$，$m=a=b$ 不贡献。
* $m\notin\{a,b\}$ 的项为 $(P_A-P_B)t^{n_m}(pI-1)$。对允许的 $m$ 求和并带号求和，用 (1) 消去各单行项和 $\langle\sum_m t^{n_m}\rangle$，得到 $(P_A-P_B)J$。最后这项消去可固定任一星，把该星各边的单行式相加。

合并即 (2)。全程没有除以 $\nu_{ef}$。这里真名变量独立，恒等式化成 Laurent 多项式后才可让不同变量相等。

<a id="pair"></a>
## 3　分组后仍有非零项的边对

**引理。** 在无解及 $d(L)=1$ 假设下，若某个 $N^b_{ef}\ne0$，则 $A=B$，或同时满足
$$
 k=3,\qquad |A\cap B|=2,\qquad \operatorname{supp}\lambda=A\cap B.   \tag{3}
$$
这里允许所有计数组加在一起为零。只使用 (2)，无需三次展开。

**一步只换一名。** 先假定 $A=H\cup\{\alpha\}, B=H\cup\{\beta\}$，写 $u=z_\alpha,v=z_\beta$。将 (2) 除去公共因子 $P_H$ 并整理，有
$$
 (u-v)(J+c-cY_H x_H)=S\{E-F_0+Y_H(uE-vF_0)\}.                  \tag{4}
$$
以下论证对任意非零整数 $\lambda$ 都有效，不要求它本原。

若 $\lambda$ 与 $\mathbf e_\alpha-\mathbf e_\beta$ 成比例，则 $t,S$ 只用 $u,v$。取不同 $i,j\in H$，左边 $z_i/z_j$ 的系数为 $-(u-v)c(t)$，右边为零，矛盾。这里 $|H|=k-1\ge2$，非恒定单项式 $t$ 不可能让非零一元 Laurent 多项式变成零。

否则置 $u=v$，此时 $S$ 仍是非零线性型，$t$ 仍是非恒定单项式，$1+uY_H$ 也不为零。故 $E=F_0$ 作为一元 Laurent 多项式恒等成立。回到未合并的独立变量，消去 $u-v$ 得
$$
                    J+c=Y_H(c x_H+E S).                         \tag{5}
$$

若 $|\operatorname{supp}\lambda|\ge3$，取整数向量 $q$，使 $\lambda\cdot q=0$ 且所有 $q_i$ 两两不同。确实，该有理超平面不包含在任何 $q_i=q_j$ 内，有限多个真子空间不能覆盖有理空间，最后统一清分母即可。代 $z_i=s_i w^{q_i}$，各 $s_i$ 独立。$t$ 不随 $w$ 变化，仍非恒定。$Y_H$ 有至少两个不同幂次。右边第二因子不能为零，否则在各不同幂次上有 $c[ i\in H]+E\lambda_i=0$，求和给 $|H|c=0$，矛盾。非零 Laurent 多项式乘积的最高次减最低次等于两因子的相应宽度之和。因此 (5) 的右边有正宽度，左边不含 $w$，矛盾，包括左边为零的情形。

$\sum_i\lambda_i=0$ 排除支撑大小为一。若支撑大小为二且有 $i\in H$ 不在其内，单独让 $z_i$ 变化。$Y_H$ 仍有正宽度，第二因子在 $z_i$ 上的一次项系数为 $c\ne0$，仍矛盾。故只能 $H=\operatorname{supp}\lambda$ 且 $k=3$。

**一步换多名。** 设 $r=|A\setminus B|\ge2$。各留一个 $\alpha\in A\setminus B,\ \beta\in B\setminus A$，将两差集其余名字任意一一配对，每对内的变量取相等。每张表自身的 $k$ 个变量仍两两独立。$\lambda$ 按新坐标相加为 $\lambda'$，式 (4) 对新变量成立，$c,J,E,F_0$ 作为一元多项式不变。

若 $\lambda$ 在对称差内某处非零，留该坐标不配对。则 $\lambda'$ 非零，且在未配对的差异名上非零，违反上段的必要条件。若 $\lambda$ 在对称差上全零，任意配对都保留非零的 $\lambda'$，但至少一个新公共名的系数为零，也违反该条件。引理得证。

<a id="star"></a>
## 4　一个星上的联合分组

仍假设无解、$d(L)=1$。先按整张表相等给实边分班。只在 $k=3$ 且 $\lambda$ 的支撑为二元集 $H$ 时，把所有含 $H$ 的表合为同一班。每一班至少有 $k-1$ 个共同真名。由第 3 节，不同班间对**每个** $b$ 都有 $N^b_{eg}=0$。

对点 $v$ 与一班 $Q$，置 $X=\delta(v)\cap Q$，$Y_X(M)=[M\cap X\ne\varnothing]$。对每条边 $g$，
$$
 \sum_{M:b_M=b}w_M[g\in M]Y_X(M)
       =\sum_{e\in X}N^b_{eg}=0.                                \tag{6}
$$
$g$ 在 $Q$ 外时每项为零。在 $Q$ 内时补成全星，添的全是零项。由 (1) 另得 $Y_X=0$ 的一组也消去。所以按 $(b_M,Y_X(M))$ 联合分组仍满足 (1)，而 $Y_X$ 是边权 $\mathbf1_X$ 在一行上的和。

若 $m(G)\le1$，任意这样的 $Y_X$ 去均值后都与 $n_M-n_*/k$ 成比例。这里先有一个固定非零方向 $d(L)=1$，逐个添入一个 $Y_X$ 即可，无须假定不同星的检验能自动联合。若存在非空真部分星 $X_0$，令 $Y=Y_{X_0}$，$r=|X_0|$。在每份分解中恰有 $r$ 行的 $Y$ 值为一。每个非空真部分星给出的 $Y_X$ 都是 $Y$ 或 $1-Y$，因为二值且非恒定，去均值后仅有一个方向。故任一星最多见两班，见两班时各班所占行组已由同一对组固定。

### 4.1　为什么可以独立计算各班的符号和

若没有分开的星，先按图的连通分量处理，每个分量只见一班，直接用以下第 4.2 节的同班染法即可。若有分开的星，对有标号的普通染色，要求 $Y=1$ 的行取恰好 $1,\ldots,r$ 这些行名。每份无名分解给 $r!(k-r)!$ 个这样的命名，各次符号相同。于是原来的带号计数统一乘 $r!(k-r)!$。

在这个限制下，各班可以独立给内部边分派行名。整星的那一班必须用全行名，分开的星上各班用刚才指定的整组行名，边的两端当然取同一个行名。任何全图染色都给一套合法的分班染色，反过来任何一套这样的分班染色都能拼成符合限制的全图染色，因为每星规定的组不交且并为全体行名。将每星的固定槽序按班排序，符号只差一个固定因子。令 $s_Q$ 为班 $Q$ 的局部符号和，$s_Q(e,f)$ 为另要求 $e,f$ 同行的局部和，则某个固定 $\eta=\pm1$ 满足
$$
 r!(k-r)!\, C=\eta \prod_Q s_Q,\qquad
 r!(k-r)!\,\nu_{ef}=\eta\,s_Q(e,f)\prod_{Q'\ne Q}s_{Q'}
                  \quad(e,f\in Q).                              \tag{7}
$$
这与[原 §17.2 的乘法](LECC_U3_PRIOR.md#joint-direction)同理，这里的分班由整行计数上的 (6) 得到。

### 4.2　染色

$m(G)\le1$ 时 $\nu$ 不会全零。事实上，同一个星上的两条零行边不可能存在。两边的入行指示不能同时为一，各自为一时满足 (1)，故联合仍满足 (1)。在任一分解中这两个指示分别标记不同的单行，$k\ge3$ 使它们去均值后线性独立，矛盾。这也证明了 $Z$ 是匹配。

取一对 $\nu_{ef}\ne0$ 的边，它们在同一班 $Q_*$。由 (7) 和 $C=0$，只有该班的局部和为零，其他班全部位置在 $Z$ 中。故 $Q_*$ 外的边构成匹配，对其中每一边 $g$，它在端点的班只占一个槽。其入行指示都为 $Y$ 或 $1-Y$，又每份分解中恰好只标记一行。因为 $k\ge3$，两组中至多一组大小是一。于是所有这些边在任一普通分解中落在同一行。

在一份普通分解中保留该行，其余 $k-1$ 行全部属于 $Q_*$，分别用 $k-1$ 个不同共同真名。保留行内各边从自己的表选一个未使用的名字，因该行是匹配而互不干扰。若全图或一个分量只有一班，任留一行即可。这样得到反证，逐表结论成立。

### 4.3　补上逐图结论

每张表任选 $k$ 项。坏表必要条件为 $d(L)\le m(G)\le1$，第 4.2 节已排除一维。若 $d(L)=0$，所有 $b_M$ 相同，(2) 在约去公共因子后直接给
$$
 P_A[k(k-2)-Y_Ax_B]=P_B[k(k-2)-Y_Bx_A]\qquad(\nu_{ef}\ne0).
$$
若两表不同，照第 3 节把差异名两两合到只余一对，得到 $(u-v)((k-1)^2-Y_H x_H)=0$，$H$ 至少两名，矛盾。故沿每个非零边对整表相同。活跃部分连通时所有活跃表同为 $B$。用 $B$ 给普通分解命名，再把 $Z$ 中列表不等于 $B$ 的边各改用一个 $B$ 外的表色。$Z$ 是匹配，所得即为全解。

<a id="review"></a>
## 5　检查范围

本轮检索 list edge colouring / coloring、edge choosability、signed 1-factorizations、parity、matching、interpolation 和 list chromatic index。查看 [Palomar 英式](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)与[美式](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring)修订 4872、4878，及 [G8 登记](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json)。该登记针对在线加强。[arXiv 完全图族](https://arxiv.org/abs/2608.22895)只处理特定族，参照 [Schauz](https://arxiv.org/abs/1705.00484)、[Dvořák](https://arxiv.org/abs/2301.06571)。核对 [Goldbach 源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean#L267-L272)的额外前提、[在线反例源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/main/OnlineListEdgeColouring/Main.lean)、[Goel 交集稿](https://github.com/david44hello/paper_list_edge_colouring_two_common_colours)和[颜色支撑稿](https://github.com/david44hello/paper_list_edge_colouring_colour_supports)。未检得已核实的一般静态证明。文献检索不穷尽，不作首创判断。

重新编译旧规格、交换、公共行三个模块时用 D 盘项目的 Lean 4.35.0，21 项公理输出仅有标准公理或其子集。旧模块不包含本稿新增的图论推理。本文未把外部源码阅读或本地复编计为独立审查。
