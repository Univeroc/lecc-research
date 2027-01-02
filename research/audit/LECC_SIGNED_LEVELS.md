# 非零同行连线上两表的指数限制

2027-01-01 · [特征零同行 §§1–3](LECC_SIGNED_CHARACTERISTIC_ZERO.md#identities) · [二维传播](LECC_SIGNED_RESOLVENT.md) · 陈冯鹏宇提出一般目标，Codex 推导及自查。本文是手证，未独立复审。

在线检查　同时使用全部静态表的行计数。  
核定向检查　只调用普通分解的交换等式，不要求核完美定向。  
DP 检查　同一真名在各边共享坐标。任意对应不能保证这一条件。

<a id="statement"></a>
## 1　结论

设非空有限无自环 $k$ 正则多重图有普通 $k$ 边染色，$k\ge3$。平行边分开。假设某套恰 $k$ 元静态表无解。沿用[特征零稿 §1](LECC_SIGNED_CHARACTERISTIC_ZERO.md#result)的记号。$S$ 是全部普通分解中各匹配行的表计数减去平均行计数后的有理张成空间，$K=S^\perp$，包含全一向量。固定一对带号同行和 $\nu_{ef}\ne0$ 的边，记
$$
 A=L_e,\quad B=L_f,\quad H=A\cap B,\quad
 r=|A\setminus B|,\quad p=k-1,\quad q=k-2,\quad \Delta=A-B,\quad
 Z=K\cap\ker A\cap\ker B .
$$
集合也表示示性向量或按此求和的线性型。只讨论 $A\ne B$。令 $\pi$ 为限制到 $A\cup B$。

**定理。** 若 $r\ge2$，以下两种情形至少有一种成立。

1. 每个 $u\in Z$ 在对称差上全零，且 $H$ 上的坐标能固定配成若干相反数对及恒零位置。若 $\Delta\notin S$，更有 $\pi Z=0$。
2. 交换两表后可固定 $i,j\in A\setminus B$，使 $\pi Z$ 恰为 $\mathbb Q(\mathbf e_i-\mathbf e_j)$。无论 $\Delta$ 是否在 $S$ 中，对每个 $v\in K$，在 $(A\setminus\{i,j\})\cup B$ 上的坐标都等于 $B(v)/k$。

这里允许 $u$ 在两表以外有任意坐标，只要求它属于 $Z$。第二种情形没有断言 $\mathbf e_i-\mathbf e_j$ 本身一定在 $K$ 中。

**秩的推论。** 写 $h=|H|=k-r$，$d=\dim S$。上述四个分支分别给出

| 分支 | $\dim\pi K$ 上界 | $d$ 下界 |
|---|---:|---:|
| 1，$\Delta\in S$ | $1+\lfloor h/2\rfloor$ | $k+r-1-\lfloor h/2\rfloor$ |
| 1，$\Delta\notin S$ | $2$ | $k+r-2$ |
| 2，$\Delta\in S$ | $2$ | $k+r-2$ |
| 2，$\Delta\notin S$ | $3$ | $k+r-3$ |

这是因为 $Z$ 在 $K$ 中的余维为一或二，取决于 $\Delta$ 是否属于 $S$。$A,B$ 在全一向量上都取 $k$，因此两者在 $K$ 上成比例就必相等。又 $(\pi K)^\perp$ 延零后正是 $S$ 中支撑在 $A\cup B$ 的部分。尤其若 $d\le k-2$，任何 $r\ge2$ 的连线必须满足 $k\ge3r+2$。这是相对旧全局维数判据新增的限制。

<a id="differentiation"></a>
## 2　节点恒等式的一阶信息

用[特征零稿 §2](LECC_SIGNED_CHARACTERISTIC_ZERO.md#identities)的 $R\in S,\ \Sigma=A+B+R$ 和反对称双线性型 $D$，其任一输入在 $K$ 中时为零。$R(\mathbf1)=0$。写
$$
 x_A=A(z),\qquad Y_A=A(z^{-1}),\qquad P_A=\prod_{i\in A}z_i .
$$
乘除、平方等向量运算逐坐标。后文用到三个输入。

* 对 $u\in Z$，任意 $z$ 有
$$
 p\,\Sigma(uz)\Delta(z)+\Delta(uz)\Sigma(z)-k\Delta(uz^2)+D(uz,z)=0.       \tag{1}
$$
* 各坐标为 Laurent 单项式且每个变量的指数向量均在 $K$ 时，
$$
 P_A\{kq-Y_A(x_B+R(z))\}=P_B\{kq-Y_B(x_A+R(z))\}.                       \tag{2}
$$
* 在上述特化下，若再有 $P_A=P_B,\ x_A=x_B,\ Y_A=Y_B=Y$，置 $W=x_B+R(z)$。那么对**任意**向量 $a$，
$$
 0=\Delta(a)(kq-YW)+W\Delta(z^{-1}a)
            +Y\{\Delta(za)-D(z,a)/k\}.                               \tag{3}
$$
三个相等条件只要求在求导的基点成立。式 (3) 不除以 $Y$，包括 $Y=0$ 的情形。

**式 (3) 的来源。** 必须对[未特化的式 (4)](LECC_SIGNED_CHARACTERISTIC_ZERO.md#identities)求导。将其自变量改成 $z_i(1+\varepsilon a_i)$。各 $W_m$ 在基点取同一个非零值 $W_0$，导数为 $-W_0 b_m(a)$。除以 $\nu W_0$ 后，基点处 $J=kq$ 且 $E(z)=F'(z)=W$，这里 $F'$ 沿用原文，是向量名。两边 $J$ 的导数抵消。对 $E-F'$ 与自变量的配对求导，取值坐标变化产生 $-\Delta(za)$，$c$ 的导数乘 $-\Delta(z)=0$，其余为
$$
 \frac p\nu\langle b_{M_F(e)}(a)b_{M_F(f)}(z)
       -b_{M_F(f)}(a)b_{M_F(e)}(z)\rangle =D(z,a)/k .
$$
中心化用单标记消去。两边再约去 $P_A=P_B$，就得到 (3)。允许在有理函数恒等式成立后将单项式特化为非零复数。

把 (1) 的系数条件写为
$$
 M_{ij}=p\Sigma_i\Delta_j+\Delta_i\Sigma_j-k\Delta_i[i=j]+D_{ij},
 \quad D_{ij}=D(\mathbf e_i,\mathbf e_j),\quad
 u_iM_{ii}=0,\quad u_iM_{ij}+u_jM_{ji}=0\ (i\ne j).                  \tag{4}
$$
因此 $u_i\Delta_i\ne0$ 时 $\Sigma_i=1$。有理方向先统一清分母。

<a id="unequal"></a>
## 3　两表上的指数多重集不同时

取整数 $u\in Z$，且其在 $A,B$ 上的指数多重集不同。定义
$$
 d_0(x)=\sum_i\frac{\Delta_i}{x-u_i}\ne0,\qquad
 z_i=t^{u_i},\quad X=x_A,\quad Y=x_B,\quad U=X+Y,\quad T=U+R(z).
$$
本节星号取 $t\mapsto t^{-1}$，$Y$ 是正向和。将 $z_i=(x-u_i)^{-1}$ 另代入 (1)，如[二维传播 §2](LECC_SIGNED_RESOLVENT.md#poles)即得
$$
 \sum_i\frac{\Sigma_i}{x-u_i}=\frac{2k-3}{x}-\frac{d_0'(x)}{d_0(x)}.       \tag{5}
$$
该式只用到 $u\in Z$ 及 $d_0\ne0$。对每个非零整数 $\ell$，左边留数为 $[t^\ell]T$。右边若有来自 $d_0$ 的极点，因它为单极点，留数是一，此时 $[t^\ell]U\ge1$。否则留数非正。因此 $U-T$ 的所有非常数项系数非负。

### 3.1　从系数界到相等

式 (2) 给
$$
                   (X^*-Y^*) T=(X-Y) U^*,\qquad TT^*=UU^* .
$$
第二式由第一式乘其倒数变换并消去非零多项式得到。$U(t)>0$ 对 $t>0$ 成立，故 $T$ 在此区间无零点，而 $T(1)=2k>0$。另一方面 $R(\mathbf1)=R(u)=0$，所以 $U-T$ 在 $t=1$ 处的值和导数都为零。记 $c_\ell=[t^\ell](U-T)$。则对任意实数 $s$，
$$
 (U-T)(e^s)=\sum_{\ell\ne0}c_\ell(e^{\ell s}-1-\ell s)\ge0 .
$$
结合两个正数乘积相等，得 $T=U$，即 $R(t^u)=0$。

由 (5)，每个非零指数只要出现在两表之中，在两表合计就只能出现一次，且必在对称差上。还有
$$
 \sum_{u_i=\ell}R_i=0\quad\text{对每个 }\ell .
$$
这条等式包括两表之外的位置，后面会使用。$d_0$ 不可能在非零复数处有零点，因为 (5) 左边在那里留数要么为零，要么为正。

### 3.2　非零指数只能各成一对

设 $n,m$ 分别为两表上非零指数的个数。若 $n\ne m$，$d_0$ 在零点有一阶极点，比较 (5) 在零点的留数得 $2k-(n+m)=2k-2$。因每表指数和为零，只有一边的两个位置非零，且互为相反数。

若 $n=m$，则 $n\ge2$。把所有 $2n$ 个非零指数从小到大记为 $\xi_1,\ldots,\xi_{2n}$。零处留数给出 $d_0$ 在零处的阶为 $2n-3$。因无其他零点，存在实数 $c\ne0$ 使
$$
 d_0(x)=\frac{c\,x^{2n-3}}{\prod_{j=1}^{2n}(x-\xi_j)}.
$$
其在 $\xi_j$ 的留数 $\delta_j=\pm1$，符号为 $\operatorname{sgn}(c)\operatorname{sgn}(\xi_j)(-1)^{2n-j}$。在正负两侧分别按绝对值从小到大排列，留数各自交错，且最近的两个留数同号。两边都有指数，因为每表指数和为零。因此两侧的 $\sum \delta_j/\xi_j^2$ 分别严格具有首项符号。故 $d_0'(0)=-\sum_j\delta_j/\xi_j^2\ne0$。只能 $n=2$。两边于是各有一对相反数，记为 $\pm a,\pm b$，其中 $a,b>0$ 且 $a\ne b$。下面排除此种可能。

### 3.3　用完整节点式排除两对

取 $i\in A\setminus B$ 且 $u_i=a$。我们先证
$$
                 D(t^u,\mathbf e_i)=-q(Y-k).                       \tag{6}
$$
对一非零等值组 $P_\ell=\{j:u_j=\ell\}$，若 $\ell\ne a$，把 (4) 的混合项按此组求和。写 $g_\ell=\sum_{j\in P_\ell}D_{ji}$，$s_\ell=\sum_{j\in P_\ell}\Sigma_j$，$d_\ell=\sum_{j\in P_\ell}\Delta_j$。因 $\Sigma_i=\Delta_i=1$，
$$
             (\ell-a)g_\ell=-(p\ell+a)s_\ell-(\ell+pa)d_\ell .
$$
由 §3.1，$\ell=-a$ 时 $s_\ell=d_\ell=1$，得 $g_\ell=0$。$\ell=\pm b$ 时 $s_\ell=1,\ d_\ell=-1$，得 $g_\ell=-q$。其余 $\ell\ne0,a$ 处皆为零。因 $D(u,\mathbf e_i)=0$，有 $g_a=0$，再用 $D(\mathbf1,\mathbf e_i)=0$ 得 $g_0=2q$。这就证明了 (6)，无需假设表外各坐标分别为零。

取一个本原 $(a+b)$ 次单位根 $t$。此时 $X=Y=X^*=Y^*=y=q+t^a+t^{-a}$，$y\ne k$，而 $R(t^u)=0$。在 (3) 取方向 $\mathbf e_i$，用 (6) 得
$$
 0=kq-y^2+y\{t^a+t^{-a}+q(y-k)/k\}
                =\frac qk(y-k)^2 .
$$
这与 $q>0,\ y\ne k$ 矛盾。因此指数多重集不同时只能有一边的一对相反数。

<a id="equal"></a>
## 4　两表上的指数多重集相同时

取整数 $u\in Z$ 使两张表的指数多重集相同。在 (3) 置 $z=t^u$，仍令 $Y=Y_B,\ W=x_B+R(z)$。取对称差内任意 $i$，代入方向 $\mathbf e_i$ 并乘 $z_i/\Delta_i$，得到
$$
        Y\{z_iD(z,\mathbf e_i)/(k\Delta_i)-z_i^2+W z_i\}
                        =kq z_i+W .                              \tag{7}
$$
两处相减，得 $Y\mid kq(z_i-z_j)$。若 $u_i\ne u_j$，右边的 Laurent 宽度不超过 $Y$ 的宽度，因为两表的指数多重集相同，$Y$ 中极端项均有正系数。乘积宽度可加，故商只能是单项式。但 $t=1$ 时右边为零而 $Y(1)=k$，矛盾。于是对称差上所有坐标相等。

若 $r\ge2$，这个共同值只能为零。否则在 $A\setminus B$ 取不同的 $i,j$，由 (4) 得 $\Sigma_i=\Sigma_j=1$，以及 $M_{ij}+M_{ji}=0$。两式相加实际给出 $2k$，不可能。

### 4.1　公共部分的对称性

现设 $u$ 在对称差上全零，仍允许表外位置非零。对任一非零等值组 $P_\ell$，
$$
 D(\mathbf1_{P_\ell},\cdot)=-p\Sigma(\mathbf1_{P_\ell})\Delta.        \tag{8}
$$
逐项验证如下。若 $i\in P_\ell,\ u_j=0$，则 (4) 给 $D_{ij}=-p\Sigma_i\Delta_j$。若 $u_j\ne0$ 且 $j\notin P_\ell$，两个 $\Delta$ 坐标都为零，故由 (4) 得 $D_{ij}=0$。若 $j\in P_\ell$，在 $D(u,\mathbf e_j)=0$ 中，其他非零组的项全部为零，故同组的该列和为零。由此得 (8)。

写 $X=x_B-k,\ V=Y_B-k,\ R_t=R(t^u)$。于是 $V=X^*$。由 (8) 和 $D(\mathbf1,\cdot)=0$，
$$
                  D(t^u,\cdot)=-p(2X+R_t)\Delta .
$$
在 (3) 取对称差内的单位方向，此时该坐标的 $z_i=1$。代入上式并整理即为
$$
                 kp(X-V)+V(qX-R_t)=0.                             \tag{9}
$$
若 $X=0$，两表上的指数都为零。否则 $V\mid X$，两者同宽，故 $X=c t^m V$。因 $B(u)=0$，两者在 $t=1$ 同有二阶零点且二阶导数相等并严格为正，所以 $c=1$。再由 (9) 得 $R_t=qX+kp(t^m-1)$。在 $t=1$ 求导，用 $R(u)=0$ 即得 $m=0$。所以
$$
                 X=V,\quad R_t=qX,\quad D(t^u,\cdot)=-pkX\Delta .
$$
由 $D$ 在 $K$ 上消失，此时必有 $\Delta\in S$。这给出公共部分指数的相反数配对，也给出 $\Delta\notin S$ 时 $\pi u=0$。

<a id="pair"></a>
## 5　若有一对活动坐标

$Z$ 上按有理数计算。由 §§3–4，每个向量的限制都属于下列有限多个子空间之一。第一类要求对称差全零且 $H$ 上按某个固定配对取相反数，其余为零。第二类是某一侧差集内的坐标差直线。有理向量空间不能被有限多个真子空间覆盖，故若有第二类非零限制，$\pi Z$ 就是一条固定的坐标差直线。否则可对所有向量统一选择第一类的配对。

设有整数 $u\in Z$，$\pi u=a(\mathbf e_i-\mathbf e_j)$，其中 $i,j\in A\setminus B,\ a>0$。若 $\Delta\in S$，任意 $v\in K$ 减去 $(B(v)/k)\mathbf1$ 即在 $Z$ 中，定理成立。若 $\Delta\notin S$，再取整数 $v\in K$ 使 $A(v)=0,\ B(v)=b>0$。只需处理这一方向，因为它和 $\mathbf1$ 张成 $K/Z$。

在 (2) 置 $z_\ell=t^{u_\ell}s^{v_\ell}$，$P=s^b,\ C_0=kq$。整理为
$$
       (Y_A-PY_B)W=(1-P)C_0+P Y_B(x_A-x_B),\qquad W=x_B+R(z).         \tag{10}
$$
两边的 $Y_A-PY_B$ 和右端分别作为 $\mathbb Q(s)$ 上的 $t$-Laurent 多项式，最高及最低指数都是 $a,-a$，且极端项均非零。故 $W$ 与 $t$ 无关。这一步排除了表外位置可能带来的额外幂次。

置 $A_0=A\setminus\{i,j\},\ T=\sum_{\ell\in B}s^{-v_\ell},\ M=\sum_{\ell\in A_0}s^{v_\ell}$，下段的星号为 $s\mapsto s^{-1}$。比较 (10) 的 $t^a$ 及常数项，得
$$
 W=s^eT,\qquad e=b+v_i+v_j,\qquad
 C_0(1-P)=M^*W-PT(M+R(z)).
$$
如[二维传播 §3](LECC_SIGNED_RESOLVENT.md#second)，$T\mid 1-s^b$。清去单项式，全部复根均在单位圆上，实系数保证根与倒数配对，故 $T^*$ 与 $T$ 相差一个单位。用 $T(1)=k,\ T'(1)=-b,\ W'(1)=b$ 得 $ke=2b$ 及 $T^*=s^eT=W$。因此 $R(z)=0$。令 $J=TM$，则
$$
                    J^*-C_0=s^b(J-C_0).
$$
$J$ 是正项和且 $J(1)=C_0$。若它有非常数项，左边零次系数严格为负，右边零次系数非负，矛盾。故 $v_\ell=v_h$ 对每个 $\ell\in A_0,h\in B$ 成立。因 $|A_0|=k-2>0$，此值即 $b/k$。定理得证。

## 6　边界与查新

这里给出的是假设坏表存在时的必要条件。$r=1$ 的一般情形未纳入本定理，$\nu_{ef}=0$ 时也不能用本稿的正规化。没有证明任一反例都有非零同行连线或满足全局维数上界。

本轮查 [Palomar](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring) 修订 4884、[G8 登记](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json)、arXiv 两种拼写与 Laurent polynomial、one-factorizations、residue、Alon–Tarsi 和 line graphs 的组合，核对 [Goldbach 连接代码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean#L267-L272)、[在线反例](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/main/OnlineListEdgeColouring/Main.lean)及 [Goel 交集稿](https://github.com/david44hello/paper_list_edge_colouring_two_common_colours)。未查得已核实覆盖本步骤或一般静态 LECC 的外部证明。检索不穷尽。
