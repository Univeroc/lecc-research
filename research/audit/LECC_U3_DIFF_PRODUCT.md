# Vandermonde 逐次降幂空间的截断乘积，至多五个变量

2027-01-01 · 手证配合有限域精确线性代数。附完整 Python 源码和逐块秩。未做独立审稿或 Lean 形式化。

**结论。** 令 $K$ 是任意特征零的域或任意特征 31 的域，$1\le k\le 5$，设

$$
 R_k=K[x_1,\ldots,x_k]/(x_1^k,\ldots,x_k^k),\qquad
 \Delta_k=\det(x_i^{j-1})_{i,j=1}^k,\qquad
 N=\binom k2 .
$$

对 $0\le a_i<k$ 的标准单项式，规定 $D_i x^a$ 在 $a_i=0$ 时为零，否则为 $x^{a-e_i}$。这一步**不乘** $a_i$。取所有逐次降幂的线性张成

$$
 H_k=\operatorname{span}_K\{D_1^{b_1}\cdots D_k^{b_k}\Delta_k:b\in\mathbb N^k\}.
$$

则任意 $0\ne F,G\in H_k$ 都有 $FG\ne 0$ 于 $R_k$。乘法用普通多项式相乘后按变量截断。结论允许两个因子分别取任意线性组合，允许非齐次因子。

**边界。** 当图论问题已经给出两份同变量、属于 $H_k$ 的非零边界多项式，并且拼接就是上述乘法时，可保证至少一个截断系数存活。这里没有证明任意图都能产生这两个非零因子，或任意拼接都有这种形式。$k\ge 6$ 的代数问题和一般静态 LECC 均未由本稿解决。

在线检查　论证读取两份完整的固定多项式，未给逐轮揭示的在线策略。  
核定向检查　乘积和子式只用线性代数，不要求图存在核完美定向。  
DP 检查　两因子的变量名逐个对应。任意局部对应可改变相乘所依据的变量关系，不能直接沿用此处的图论解释。

## 1　次数和基底

$H_k$ 是分次线性空间。取 $F,G$ 各自最低非零齐次项 $F_i,G_j$。积的 $i+j$ 次部分恰是 $F_iG_j$，因为截断理想齐次。若一者为非零常数，结论显然。若 $i+j<k$，没有项会被截掉，用普通多项式环的整性即可。这也处理了 $k=1$。下文只查

$$1\le i\le j\le N,\qquad i+j\ge k.$$

令 $e_r$ 为初等对称多项式。$e_r(D)\Delta_k$ 是次数小于 $N$ 的交替多项式，故对 $r>0$ 为零。确实，换位符号改变，令对应两变量相等即得零，所以非零交替多项式必被整个 $\Delta_k$ 整除。上述两类域的特征都异于二。这里可以直接使用普通多项式代表元，因为降幂不会增加单个变量的次数。

于是线性映射 $f\mapsto f(D)\Delta_k$ 经商环 $K[x_1,\ldots,x_k]/(e_1,\ldots,e_k)$ 分解。在此商环的形式幂级数环中有

$$
 \prod_{j=1}^k(1-x_jt)=1,\qquad
 \prod_{j=i}^k(1-x_jt)^{-1}=\prod_{j<i}(1-x_jt).
$$

取 $t^i$ 的系数，得完全齐次多项式 $h_i(x_i,\ldots,x_k)=0$。按 $x_1>\cdots>x_k$ 的字典序，它的首项是 $x_i^i$。逐次消去含这些首项的单项式，得到 $0\le b_i<i$ 的单项式张成商环。这一步仅需张成性。

现在改按 $x_k>\cdots>x_1$ 的字典序。$\Delta_k$ 的首项指数为 $(0,1,\ldots,k-1)$。每个所选的 $D^b$ 都保留此项，并且在保留下来的项中保持字典序。因此 $D^b\Delta_k$ 首项指数互异，线性无关。它们给出 $H_k$ 的基，维数为 $k!$，在特征零和特征 31 下同时有效。第 $i$ 次的基仅取 $\sum b_s=N-i$ 的指数。

程序另在模 31 下逐次数检查基秩。$k=4$ 的分次维数为 $(1,3,5,6,5,3,1)$，$k=5$ 为 $(1,4,9,15,20,22,20,15,9,4,1)$。

## 2　乘法矩阵的核和子式

固定次数对 $(i,j)$。写 $A$ 为整数矩阵，行是 $R_k$ 的 $i+j$ 次标准单项式，列是两份所选基向量的积。若 $i=j$ 只列无序对并允许重复。以下子式检验先在 $\mathbf F_{31}$ 中做。记 $h=\dim\ker A$。当 $h=0$ 时相应的线性乘法映射单射，直接通过。

### 2.1　不同次数

设两份基的长度为 $n,m$。把核的一组基看成 $n\times m$ 矩阵 $B_1,\dots,B_h$，置

$$B(t)=\sum_{r=1}^h t_rB_r.$$

设 $f,g$ 为两因子的坐标列向量。若存在非零因子相乘为零，核中就有非零秩一矩阵 $fg^\mathsf T$。因此某个非零参数 $t$ 必使 $B(t)$ 的全部二阶子式为零。

逐个二阶子式按 $t_at_b\ (a\le b)$ 取系数，组成行向量。若这些行向量的秩为 $\binom{h+1}{2}$，它们张成了所有二次齐次多项式，特别包含每个 $t_r^2$。共同零点只可能为原点。这个推断在任意扩域中都成立。

### 2.2　相同次数

使用无序对坐标 $z_{uv}$，$u\le v$。把它线性地编码为对称矩阵，主对角为 $2z_{uu}$，非对角为 $z_{uv}$ 及其转置项。两因子乘积的列坐标为

$$
 z_{uu}=f_ug_u,\qquad z_{uv}=f_ug_v+f_vg_u \quad(u<v).
$$

所得矩阵是 $fg^\mathsf T+gf^\mathsf T$，秩至多二。两向量非零时，$z$ 是两个非零形式线性多项式之积的系数向量，因而非零。对称编码也是单射。把核基依此编码成 $B_r$，改查 $B(t)$ 的三阶子式。若三次系数行的秩为 $\binom{h+2}{3}$，就张成全部三次式，包含每个 $t_r^3$，从而也排除非零解。

这说明只查秩一在相同次数时不足以作证。相同次数有共六组非零核，逐组都需处理。

## 3　为何模 31 结果足以推出特征零结论

先说明检验与所选基无关。核基变换对应 $t$ 的可逆线性代换，保持所有同次多项式的张成性。两因子的基变换对应矩阵左右各乘可逆矩阵，所有固定阶子式的张成空间由 Cauchy–Binet 公式及其逆变换保持。对称情形用合同变换，理由相同。

取原整数矩阵 $A$，记其模 31 秩为 $r$。选 $r$ 行和 $r$ 列，使交叉子矩阵行列式不被 31 整除。在分母不被 31 整除的有理数环 $\mathbb Z_{(31)}$ 上，只解这 $r$ 行方程。以所选列为主元，剩下 $h$ 列为自由坐标。由此得到 $h$ 个解向量，模 31 后恰构成原矩阵模 31 核的一组基。

对这组解向量构造第 2 节的子式系数矩阵。模 31 结果满列秩，因为程序验过一组基，而满秩性质与基无关。某个满阶子行列式因此在特征零下也非零。于是即使只用上述 $r$ 行方程，特征零下已能排除所禁止的低秩矩阵。所有方程的核当然包含于这 $r$ 行的核。$h=0$ 时只需直接提升可逆子矩阵。

因此不必假定 $A$ 在两个特征下秩相同，也不必把有限域的特征向量逐个提升到有理数。对任意特征零扩域，同一非零有理数行列式仍非零。

## 4　分块与复算细节

$k=5$ 时，不同次数的最大核维数达 153。程序用指数置换

$$\tau(a,b,c,d,e)=(c,a,b,e,d)$$

作六阶循环分解。$\tau$ 保持截断理想、$H_5$ 和乘法，因为对变量做置换只会让 $\Delta_5$ 多一个符号，且降幂算子也按变量同步置换。取 $\mathbf F_{31}$ 的六次本原单位根 $\omega$，程序检查 $\omega^3=-1,\ \omega^2\ne1$。分别对两份基使用 $\sum_{a=0}^5\omega^{-ra}\tau^a$，$r=0,\dots,5$。每组取无关列后，核实新基的总秩和每个向量的特征值 $\omega^r$。

乘积的权为两个特征值指数之和模六。独立计算各权的核，合并后的总维数再与原基下完整矩阵的核维数核对。权 $r$ 的核参数只在行权与列权之和为 $r$ 的位置出现。因此第 2.1 节任一个子式只会含有参数权之和等于该子式两行、两列权之和的二次单项式。逐权检查满列秩再核对总列数即可。$k\le 4$ 时每个参数、行和列都赋权零。

程序用固定种子调整子式顺序，只要已取的子式满列秩即可停止，剩余子式对结论没有影响。随机次序不参与正确性的概率估计。三阶子式因矩阵对称，每对行三元组和列三元组只取一个顺序。`cubiccheck` 对参数指标的六个位置排列都求和，重复指标使相应列整体乘以重数阶乘之积，即 1、2 或 6，均为模 31 的单位。

NumPy 部分的矩阵元均先化到 $0,\dots,30$。三次系数求和中的绝对值至多为 $36\cdot30^3=972000$，二次系数更小，故 32 位有符号整数足够。多项式乘法用 Python 整数，模秩和核用 FLINT 的 `nmod_mat`。每次取非零核时还查列独立、零残差和维数。没有浮点容差。

## 5　结果与适用范围

下表只计第 1 节需要检查的次数对。核维数指原乘法矩阵在 $\mathbf F_{31}$ 上的核维数。

| $k$ | 总组数 | 直接单射 | 二阶子式满秩 | 三阶子式满秩 | 最大核维数 |
| --- | --- | --- | --- | --- | --- |
| 2 | 1 | 1 | 0 | 0 | 0 |
| 3 | 5 | 5 | 0 | 0 | 0 |
| 4 | 19 | 11 | 8 | 0 | 4 |
| 5 | 51 | 12 | 33 | 6 | 153 |

四变量的八组非零核在 $(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)$，核维数依次为 $1,1,4,4,1,4,1,3$，二次系数秩依次为 $1,1,10,10,1,10,1,6$。

五变量的 $(4,5)$ 次数组给出最大核。六个二次系数块的秩依次为 $2045,1892,2020,1912,2020,1892$，总计 $11781=\binom{154}2$。五变量相同次数 $3,4,5,6,7,8$ 的核维数依次为 $15,15,16,10,10,5$，三次系数秩依次为 $680,680,816,220,220,35$。完整输出中 `ordinary` 和 `symmetric` 后的数是核维数，`injective` 后是列数，`rows` 是实际用到的子式数。

这个方法只给充分条件。如果更高阶的子式系数矩阵未满列秩，还需要另证是否有非零公共零点。不能仅凭秩不足宣布找到了反例。

## 6　查新与复现

本轮检查 [arXiv 美式拼法](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20coloring%22)、[英式拼法](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20colouring%22)、[Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20coloring)与[英式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20colouring)（修订 4723），并查 Vandermonde、余不变量代数、逆系统和截断环零因子的组合。arXiv 部分请求起初超时或返回 429，重试取得两种拼法的列表。Goldbach 目录接口返回 403，直接核对分仓的[条件归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/SubcubicExactConditionalEliminator.lean)、[离线接口](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean)与[单空移动](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OneHoleTransfer.lean)。条件归约仍有列表情形前提。

相关材料有 [Vandermondes in superspace](https://arxiv.org/abs/1906.03315)、[三表支撑预印本源文件](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/main/paper/list_edge_colouring_colour_supports_v1.tex)、[Macaulay2 逆系统源码](https://github.com/Macaulay2/M2/blob/master/M2/Macaulay2/packages/InverseSystems.m2) 和 [SymPy 矩阵源码](https://github.com/sympy/sympy/blob/master/sympy/polys/matrices/domainmatrix.py)。[Harmonic Bases for Generalized Coinvariant Algebras](https://doi.org/10.37236/9610) 本轮仅查到出版元数据。逆系统运算需区分普通求导和本文的逐次降幂。没有在所核材料中找到直接处理本文乘积问题的定理或一般静态 LECC 证明。检索并不穷尽。

实际复算使用 Python 3.11.1、numpy 2.4.6、python-flint 0.9.0。将下方源代码保存为 `LECC_U3_DIFF_PRODUCT.py`，安装依赖后执行

~~~sh
python -m pip install numpy==2.4.6 python-flint==0.9.0
python -I -X utf8 -u LECC_U3_DIFF_PRODUCT.py --detail
~~~

源码 SHA256 为 `1E8F8CC7281CBFF084397519E95708CF7D1D9DD27D5CF1FBF7DDB01C0E67356F`。使用不同换行符会改变散列。

## 7　完整输出和源代码

### 核验输出

~~~text
k 2 dimensions [1, 1]
1 1 injective 1
checked 1 injective 1 quadratic 0 cubic 0 largest kernel 0
k 3 dimensions [1, 2, 2, 1]
1 2 injective 4
1 3 injective 2
2 2 injective 3
2 3 injective 2
3 3 injective 1
checked 5 injective 5 quadratic 0 cubic 0 largest kernel 0
k 4 dimensions [1, 3, 5, 6, 5, 3, 1]
1 3 ordinary 1 quadratic rank 1 (weight,rank,rows) [(0, 1, 31)]
1 4 ordinary 1 quadratic rank 1 (weight,rank,rows) [(0, 1, 30)]
1 5 injective 9
1 6 injective 3
2 2 injective 15
2 3 ordinary 4 quadratic rank 10 (weight,rank,rows) [(0, 10, 40)]
2 4 ordinary 4 quadratic rank 10 (weight,rank,rows) [(0, 10, 40)]
2 5 ordinary 1 quadratic rank 1 (weight,rank,rows) [(0, 1, 30)]
2 6 injective 5
3 3 injective 21
3 4 ordinary 4 quadratic rank 10 (weight,rank,rows) [(0, 10, 40)]
3 5 ordinary 1 quadratic rank 1 (weight,rank,rows) [(0, 1, 31)]
3 6 injective 6
4 4 injective 15
4 5 ordinary 3 quadratic rank 6 (weight,rank,rows) [(0, 6, 30)]
4 6 injective 5
5 5 injective 6
5 6 injective 3
6 6 injective 1
checked 19 injective 11 quadratic 8 cubic 0 largest kernel 4
k 5 dimensions [1, 4, 9, 15, 20, 22, 20, 15, 9, 4, 1]
1 4 ordinary 13 quadratic rank 91 (weight,rank,rows) [(0, 19, 49), (1, 12, 42), (2, 18, 48), (3, 12, 190), (4, 18, 48), (5, 12, 190)]
1 5 ordinary 13 quadratic rank 91 (weight,rank,rows) [(0, 19, 49), (1, 12, 42), (2, 18, 48), (3, 12, 42), (4, 18, 48), (5, 12, 42)]
1 6 ordinary 5 quadratic rank 15 (weight,rank,rows) [(0, 5, 35), (1, 1, 31), (2, 3, 33), (3, 2, 32), (4, 3, 33), (5, 1, 31)]
1 7 ordinary 1 quadratic rank 1 (weight,rank,rows) [(0, 1, 31)]
1 8 ordinary 1 quadratic rank 1 (weight,rank,rows) [(0, 1, 31)]
1 9 injective 16
1 10 injective 4
2 3 ordinary 54 quadratic rank 1485 (weight,rank,rows) [(0, 255, 297), (1, 240, 280), (2, 255, 297), (3, 240, 630), (4, 255, 297), (5, 240, 280)]
2 4 ordinary 50 quadratic rank 1275 (weight,rank,rows) [(0, 230, 1140), (1, 196, 228), (2, 228, 266), (3, 197, 229), (4, 228, 266), (5, 196, 228)]
2 5 ordinary 37 quadratic rank 703 (weight,rank,rows) [(0, 139, 1386), (1, 99, 1386), (2, 132, 162), (3, 102, 1386), (4, 132, 162), (5, 99, 129)]
2 6 ordinary 29 quadratic rank 435 (weight,rank,rows) [(0, 91, 1140), (1, 58, 88), (2, 82, 112), (3, 64, 1140), (4, 82, 1140), (5, 58, 88)]
2 7 ordinary 10 quadratic rank 55 (weight,rank,rows) [(0, 17, 47), (1, 4, 34), (2, 11, 41), (3, 8, 38), (4, 11, 41), (5, 4, 34)]
2 8 ordinary 5 quadratic rank 15 (weight,rank,rows) [(0, 5, 35), (1, 1, 31), (2, 3, 33), (3, 2, 32), (4, 3, 33), (5, 1, 31)]
2 9 ordinary 1 quadratic rank 1 (weight,rank,rows) [(0, 1, 31)]
2 10 injective 9
3 3 symmetric 15 cubic rank 680 rows 896
3 4 ordinary 120 quadratic rank 7260 (weight,rank,rows) [(0, 1239, 1445), (1, 1183, 1380), (2, 1235, 1440), (3, 1185, 1382), (4, 1235, 1440), (5, 1183, 1380)]
3 5 ordinary 89 quadratic rank 4005 (weight,rank,rows) [(0, 725, 845), (1, 614, 716), (2, 716, 4048), (3, 620, 723), (4, 716, 835), (5, 614, 716)]
3 6 ordinary 58 quadratic rank 1711 (weight,rank,rows) [(0, 334, 3329), (1, 243, 283), (2, 318, 371), (3, 255, 297), (4, 318, 371), (5, 243, 283)]
3 7 ordinary 26 quadratic rank 351 (weight,rank,rows) [(0, 93, 123), (1, 36, 66), (2, 69, 1839), (3, 48, 1836), (4, 69, 99), (5, 36, 1836)]
3 8 ordinary 10 quadratic rank 55 (weight,rank,rows) [(0, 17, 47), (1, 4, 34), (2, 11, 41), (3, 8, 38), (4, 11, 41), (5, 4, 34)]
3 9 ordinary 1 quadratic rank 1 (weight,rank,rows) [(0, 1, 31)]
3 10 injective 15
4 4 symmetric 15 cubic rank 680 rows 896
4 5 ordinary 153 quadratic rank 11781 (weight,rank,rows) [(0, 2045, 2385), (1, 1892, 2207), (2, 2020, 2356), (3, 1912, 2230), (4, 2020, 2356), (5, 1892, 2207)]
4 6 ordinary 116 quadratic rank 6786 (weight,rank,rows) [(0, 1220, 1423), (1, 1051, 1226), (2, 1199, 1398), (3, 1066, 1243), (4, 1199, 1398), (5, 1051, 1226)]
4 7 ordinary 59 quadratic rank 1770 (weight,rank,rows) [(0, 344, 401), (1, 255, 297), (2, 323, 376), (3, 270, 315), (4, 323, 376), (5, 255, 297)]
4 8 ordinary 18 quadratic rank 171 (weight,rank,rows) [(0, 47, 1140), (1, 16, 1140), (2, 34, 1140), (3, 24, 1140), (4, 34, 64), (5, 16, 46)]
4 9 ordinary 5 quadratic rank 15 (weight,rank,rows) [(0, 5, 35), (1, 1, 31), (2, 3, 33), (3, 2, 32), (4, 3, 33), (5, 1, 31)]
4 10 injective 20
5 5 symmetric 16 cubic rank 816 rows 1024
5 6 ordinary 150 quadratic rank 11325 (weight,rank,rows) [(0, 1982, 2312), (1, 1803, 2103), (2, 1957, 2283), (3, 1823, 2126), (4, 1957, 2283), (5, 1803, 2103)]
5 7 ordinary 90 quadratic rank 4095 (weight,rank,rows) [(0, 746, 870), (1, 624, 728), (2, 734, 856), (3, 633, 738), (4, 734, 856), (5, 624, 728)]
5 8 ordinary 43 quadratic rank 946 (weight,rank,rows) [(0, 180, 210), (1, 139, 169), (2, 173, 203), (3, 142, 172), (4, 173, 203), (5, 139, 169)]
5 9 ordinary 8 quadratic rank 36 (weight,rank,rows) [(0, 10, 40), (1, 4, 34), (2, 7, 231), (3, 4, 34), (4, 7, 37), (5, 4, 34)]
5 10 injective 22
6 6 symmetric 10 cubic rank 220 rows 384
6 7 ordinary 100 quadratic rank 5050 (weight,rank,rows) [(0, 881, 1027), (1, 805, 939), (2, 875, 1020), (3, 809, 943), (4, 875, 1020), (5, 805, 939)]
6 8 ordinary 50 quadratic rank 1275 (weight,rank,rows) [(0, 230, 268), (1, 196, 228), (2, 228, 266), (3, 197, 229), (4, 228, 266), (5, 196, 228)]
6 9 ordinary 13 quadratic rank 91 (weight,rank,rows) [(0, 19, 49), (1, 12, 42), (2, 18, 48), (3, 12, 42), (4, 18, 48), (5, 12, 42)]
6 10 injective 20
7 7 symmetric 10 cubic rank 220 rows 384
7 8 ordinary 39 quadratic rank 780 (weight,rank,rows) [(0, 140, 630), (1, 120, 150), (2, 140, 170), (3, 120, 630), (4, 140, 170), (5, 120, 150)]
7 9 ordinary 15 quadratic rank 120 (weight,rank,rows) [(0, 22, 52), (1, 18, 48), (2, 22, 52), (3, 18, 48), (4, 22, 52), (5, 18, 48)]
7 10 injective 15
8 8 symmetric 5 cubic rank 35 rows 256
8 9 ordinary 11 quadratic rank 66 (weight,rank,rows) [(0, 12, 36), (1, 10, 36), (2, 12, 36), (3, 10, 36), (4, 12, 36), (5, 10, 36)]
8 10 injective 9
9 9 injective 10
9 10 injective 4
10 10 injective 1
checked 51 injective 12 quadratic 33 cubic 6 largest kernel 153
All product tests passed.
~~~

### LECC_U3_DIFF_PRODUCT.py

~~~python
"""Test the truncated-product property of lowered Vandermondes for k <= 5.

Run with Python 3.10+, numpy and python-flint.
Use --detail to report the rank of every block.
"""

import argparse
from functools import cache
from itertools import combinations as ch
from itertools import combinations_with_replacement as cr
from itertools import permutations, product
from math import comb, factorial

import numpy as np
from flint import nmod_mat

p = 31
omega = next(a for a in range(2, p) if pow(a, 3, p) == p - 1 and pow(a, 2, p) != 1)


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


@cache
def mons(k, d):
    return tuple(a for a in product(range(min(k, d + 1)), repeat=k) if sum(a) == d)


@cache
def delta(k):
    return {
        a: (-1) ** sum(x > y for j, x in enumerate(a) for y in a[j + 1 :])
        for a in permutations(range(k))
    }


def derivative(k, b):
    return {
        tuple(i - j for i, j in zip(a, b)): w
        for a, w in delta(k).items()
        if all(i >= j for i, j in zip(a, b))
    }


def addpoly(P, Q, c=1):
    D = P.copy()
    for a, x in Q.items():
        D[a] = D.get(a, 0) + c * x
        if not D[a]:
            del D[a]
    return D


def multiply(k, P, Q):
    D = {}
    for a, x in P.items():
        for b, y in Q.items():
            c = tuple(i + j for i, j in zip(a, b))
            if max(c) < k:
                D[c] = D.get(c, 0) + x * y
                if not D[c]:
                    del D[c]
    return D


@cache
def basis(k, d):
    N = k * (k - 1) // 2
    # Artin basis b_i < i+1
    return [
        (b, derivative(k, b))
        for b in product(*(range(j) for j in range(1, k + 1)))
        if sum(b) == N - d
    ]


def ordinary_matrix(k, i, j):
    L, M = basis(k, i), basis(k, j)
    polys = [
        multiply(k, P, Q)
        for a, (b, P) in enumerate(L)
        for c, (f, Q) in enumerate(M)
        if i != j or a <= c
    ]
    A = nmod_mat([[D.get(y, 0) % p for D in polys] for y in mons(k, i + j)], p)
    return A


def nullspace(A):
    X, h = A.nullspace()
    check(A.rank() + h == A.ncols(), "kernel dimension")
    if h:
        Y = nmod_mat([[int(X[a, b]) for b in range(h)] for a in range(A.ncols())], p)
        check(Y.rank() == h and A * Y == nmod_mat(A.nrows(), h, p), "kernel basis")
    return X, h


def symmetric_kernel(k, i, A):
    n = len(basis(k, i))
    X, h = nullspace(A)
    B = np.zeros((n, n, h), dtype=np.int32)
    row = 0
    for u, v in cr(range(n), 2):
        B[u, v] = [int(X[row, t]) for t in range(h)]
        if u == v:
            B[u, v] *= 2
        else:
            B[v, u] = B[u, v]
        row += 1
    check(row == A.ncols(), "symmetric index")
    return B % p


def pair_kernel(k, i, j, A):
    n = len(basis(k, i))
    m = len(basis(k, j))
    X, h = nullspace(A)
    if not h:
        return None
    B = np.array([[int(X[row, t]) for t in range(h)] for row in range(n * m)], dtype=np.int32)
    return ([0] * n, [0] * m, [0] * h, B.reshape((n, m, h)))


def cyclic_basis(k, i):
    check(k == 5, "cyclic split only applies to k=5")
    L = ebase(i)
    F = nmod_mat([[P.get(a, 0) for _, P in L] for a in mons(k, i)], p)
    check(F.rank() == len(basis(k, i)) == len(L), "eigenbasis rank")
    for r, P in L:
        check(rotate(P) == modulo({x: c * pow(omega, r, p) for x, c in P.items()}), "eigenvalue")
    return L


def tau(x):
    a, b, c, d, e = x
    return (c, a, b, e, d)


def rotate(F):
    return {tau(x): c for x, c in F.items()}


def modulo(F):
    return {x: c % p for x, c in F.items() if c % p}


def eigen(F, r):
    A = {}
    G = F
    for j in range(6):
        A = addpoly(A, G, pow(omega, (-r * j) % 6, p))
        G = rotate(G)
    return modulo(A)


def pivots(A):
    # independent columns
    R, h = A.rref()
    return [next(i for i in range(R.ncols()) if R[j, i]) for j in range(h)]


@cache
def ebase(i):
    basis_i = [F for b, F in basis(5, i)]
    L = []
    for r in range(6):
        E = [eigen(F, r) for F in basis_i]
        A = nmod_mat([[F.get(a, 0) for F in E] for a in mons(5, i)], p)
        for j in pivots(A):
            L.append((r, E[j]))
    check(len(L) == len(basis_i), "eigenbasis length")
    return L


def ebasis_product(i, j):
    A = cyclic_basis(5, i)
    B = cyclic_basis(5, j)
    n, m = len(A), len(B)
    rows = []
    coltypes = []
    for r in range(6):
        pairs = [
            (s, t) for s, (c, P) in enumerate(A) for t, (d, Q) in enumerate(B) if (c + d) % 6 == r
        ]
        if not pairs:
            continue
        eq = [multiply(5, A[s][1], B[t][1]) for s, t in pairs]
        K = nmod_mat([[P.get(v, 0) % p for P in eq] for v in mons(5, i + j)], p)
        C, h = nullspace(K)
        for a in range(h):
            W = np.zeros((n, m), dtype=np.int32)
            for z, (s, t) in enumerate(pairs):
                W[s, t] = int(C[z, a])
            rows.append(W)
            coltypes.append(r)
    return (
        ([a[0] for a in A], [a[0] for a in B], coltypes, np.stack(rows, axis=2)) if rows else None
    )


def split_kernel(M):
    X, Y, Z, _ = M
    cols = [(a, b) for a in range(len(Z)) for b in range(a, len(Z))]
    rows = [(a, b, u, v) for a, b in ch(range(len(X)), 2) for u, v in ch(range(len(Y)), 2)]
    for r in range(6):
        C = [(a, b) for a, b in cols if (Z[a] + Z[b]) % 6 == r]
        R = [(a, b, u, v) for a, b, u, v in rows if (X[a] + X[b] + Y[u] + Y[v]) % 6 == r]
        if C and not R:
            raise ArithmeticError("no relevant minors")
        if C:
            yield r, C, R


def qrank(M, C, R):
    _, _, _, K = M
    size = len(C)
    # A shuffled prefix is sufficient whenever its columns have full rank.
    rng = np.random.default_rng(57483)
    rng.shuffle(R)
    R = np.array(R, dtype=np.int32)
    C = np.array(C, dtype=np.int32)
    a, b = C.T
    tri = a != b

    def part(Q):
        i, j, s, t = Q.T

        def mult(r, c, u, v):
            A = K[r, c]
            B = K[u, v]
            return A[:, a] * B[:, b] + (A[:, b] * B[:, a]) * tri

        P = mult(i, s, j, t) - mult(i, t, j, s)
        return (P % p).tolist()

    initial = min(len(R), size + max(30, size // 6))
    W = part(R[:initial])
    rank = nmod_mat(W, p).rank()
    if rank == size:
        return rank, initial
    if initial < len(R):
        W.extend(part(R[initial:]))
        rank = nmod_mat(W, p).rank()
    return rank, len(R)


def cubiccheck(B, p):
    n, m, h = B.shape
    if n != m:
        raise ValueError()
    if not h:
        return 0, 0
    ac = np.array(list(cr(range(h), 3)), dtype=np.int32).T
    q = ac.shape[1]
    tri = list(ch(range(n), 3))
    rows = np.array(
        [(a, b, c, d, e, f) for ix, (a, b, c) in enumerate(tri) for d, e, f in tri[: ix + 1]],
        dtype=np.int32,
    )
    rng = np.random.default_rng(559)
    rng.shuffle(rows)

    def detblock(Q):
        a, b, c, d, e, f = Q.T
        A = B[a, d]
        W = B[a, e]
        C = B[a, f]
        D = B[b, d]
        E = B[b, e]
        F = B[b, f]
        G = B[c, d]
        H = B[c, e]
        I = B[c, f]
        M = 0
        for i, j, k in permutations(range(3)):
            x, y, z = ac[i], ac[j], ac[k]
            M += (
                A[:, x] * (E[:, y] * I[:, z] - F[:, y] * H[:, z])
                - W[:, x] * (D[:, y] * I[:, z] - F[:, y] * G[:, z])
                + C[:, x] * (D[:, y] * H[:, z] - E[:, y] * G[:, z])
            )
        return (M % p).tolist()

    W = []
    for start in range(0, len(rows), 128):
        W += detblock(rows[start : start + 128])
        if len(W) >= q + 128 and (len(W) - q - 128) % 512 < 128:
            rank = nmod_mat(W, p).rank()
            if rank == q:
                return rank, len(W)
            if len(W) > q * 10:
                break
    return nmod_mat(W, p).rank(), len(W)


def verify(k, detail):
    N = k * (k - 1) // 2
    dims = []
    for i in range(N + 1):
        L = basis(k, i)
        A = nmod_mat([[P.get(a, 0) % p for a in mons(k, i)] for _, P in L], p)
        check(A.rank() == len(L), "basis")
        dims.append(len(L))
    check(sum(dims) == factorial(k), "dimension")
    print("k", k, "dimensions", dims, flush=True)
    total = 0
    off = 0
    diag = 0
    null = 0
    maxh = 0
    for i in range(N + 1):
        for j in range(i, N + 1):
            if i == 0 or i + j < k:
                continue
            A = ordinary_matrix(k, i, j)
            h = A.ncols() - A.rank()
            total += 1
            maxh = max(h, maxh)
            if not h:
                null += 1
                if detail:
                    print(i, j, "injective", A.ncols(), flush=True)
                continue
            if i == j:
                B = symmetric_kernel(k, i, A)
                q = comb(h + 2, 3)
                rank, used = cubiccheck(B, p)
                check(rank == q, (k, i, "cubic rank", rank, q))
                diag += 1
                if detail:
                    print(i, i, "symmetric", h, "cubic rank", rank, "rows", used, flush=True)
            else:
                M = ebasis_product(i, j) if k == 5 else pair_kernel(k, i, j, A)
                check(M is not None and len(M[2]) == h, "block dimensions")
                q = comb(h + 1, 2)
                report = []
                for r, C, R in split_kernel(M):
                    rk, used = qrank(M, C, R)
                    check(rk == len(C), (k, i, j, r, "quadratic rank", rk, len(C)))
                    report.append((r, rk, used))
                check(sum(rk for _, rk, _ in report) == q, "coverage of quadratic columns")
                off += 1
                if detail:
                    print(
                        i,
                        j,
                        "ordinary",
                        h,
                        "quadratic rank",
                        q,
                        "(weight,rank,rows)",
                        report,
                        flush=True,
                    )
    check(total == null + off + diag, "accounting")
    print(
        "checked",
        total,
        "injective",
        null,
        "quadratic",
        off,
        "cubic",
        diag,
        "largest kernel",
        maxh,
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--detail", action="store_true")
    args = parser.parse_args()
    for k in (2, 3, 4, 5):
        verify(k, args.detail)
    print("All product tests passed.")
~~~
