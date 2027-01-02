# 从一组边对的计数得到可删去的整行

2027-01-01 · [双标记交换](LECC_SIGNED_EXCHANGE.md#mod-p) · [行差空间](LECC_U3_PRIOR.md#one-direction) · [核验程序](verify_signed_common_row.py) · [记录](verification_signed_common_row.txt)。手证，未独立外审。

在线检查　需要事先知道整套静态表，才能在一行上选共同真名。  
核定向检查　用普通分解的符号和确保一个严格更小的余图可染，不假设核完美定向。  
DP 检查　一行在全图使用同一真名，删行后每条边最多失去这一种名。任意局部对应不保证只损失一种。

## 1　只读原图的条件

设 $G$ 为非空有限 k 正则无自环多重图，允许平行边，普通 k 边可染，$k\ge3$。沿用交换稿的无名分解 F、符号 $\epsilon_F$ 和 $C=\sum_F\epsilon_F$。$C\ne0$ 已能处理，以下设 $C=0$。遍历所有出现在至少一份普通分解中的完美匹配 M，定义
$$
 w_M=\sum_{F\ni M}\epsilon_F,\quad
 \nu_{ef}=\sum_{M\ni e,f}w_M,\quad
 r_{ef}=\sum_{M\ni e,f}w_M(k\mathbf1_M-\mathbf1_E).
$$
$r_{ef}$ 是以实边为坐标的整数行向量。所有权重和矩阵均在**不计行名**的约定下构造。

取一个素数幂 $q=\ell^a\mid k-1,\ a\ge1$。在实边集合的一个非空子集 H 上选一棵树 T，树边是实边对 $\{e,f\}$，须满足 $\nu_{ef}\not\equiv0\pmod q$。这些实边对一定没有公共端点，树的连通性不指原图邻接。令
$$
 d_T=\operatorname{rank}_{\mathbb Q}
       \begin{pmatrix}\nu\\ (r_{ef})_{\{e,f\}\in T}\end{pmatrix}
                       -\operatorname{rank}_{\mathbb Q}\nu .
$$

**定理。** 若 $d_T\le k-2$，则任何假设无解的静态 k 元表在 H 上至少有 $k-d_T$ 个共同真名。若另有一个 $w_M\ne0$ 的普通行 $M\subseteq H$，则 G 对任意每表至少 k 项的静态表可染。

这里允许 T 用 M 之外的实边作中间点，允许 $\nu$ 有零行或有其他分量。只检查所选树的各行。定理不要求所有完美匹配的总张成维数小。

## 2　为什么一个共同名字足以收尾

固定 $w_M\ne0$。删去 M 后得到 $(k-1)$ 正则图，余图的无名普通分解与整图所有含 M 的分解一一对应。给 M 固定第 k 行，其余行名用 $1,\ldots,k-1$。在每个点把 M 的位置挪到最后的置换与余图分解无关，故余图的无名符号和为 $\pm w_M\ne0$。由[交换稿 (2) 的常数项](LECC_SIGNED_EXCHANGE.md)或普通符号和判据，它对任意至少 $k-1$ 项的静态表可染。

若 M 各边都有同一真名 c，先给它们都用 c。余图每表删 c 后至少 $k-1$ 项，能染完。因而任意坏表都满足
$$
                 w_M\ne0\ \Longrightarrow\
                    \bigcap_{g\in M} L_g=\varnothing.              \tag{1}
$$
本步没有借用未知的低度猜想。实际上 $w_M$ 只负责保证余图收尾；若有其他独立证明覆盖该余图，条件 (1) 也相应成立。

## 3　从交换同余式取得每一条变化的方向

用矩阵 A 表示全图真名出现与否，$A_{gc}=[c\in L_g]$，$U=\mathbf1_E^{\mathsf T}A$。假定有坏表。由[交换稿式 (4)](LECC_SIGNED_EXCHANGE.md)，$\nu A=0$。对任一树边，若 $L_e\ne L_f$，其交集恰有 $k-1$ 个名字。记该交集的零一指示行为 $b_{ef}$。令
$$
        T_{ef}=\sum_{M\ni e,f}w_M\mathbf1_M^{\mathsf T}A .
$$
[交换稿式 (10)](LECC_SIGNED_EXCHANGE.md#mod-p) 给
$$
   \nu_{ef}U-T_{ef}\equiv\nu_{ef}b_{ef}\pmod{k-1}.
$$
因为 $k\equiv1\bmod q$，有
$$
     r_{ef} A=kT_{ef}-\nu_{ef}U
                  \equiv -\nu_{ef} b_{ef}\pmod q .               \tag{2}
$$
写 $\nu_{ef}=\ell^{t}u$，$0\le t<a,\ \ell\nmid u$。由整数同余 (2)，$r_{ef}A$ 每个坐标都被 $\ell^t$ 整除。在整数上先除得到整数向量 $v_{ef}$，再取模 $\ell$，有
$$
                  v_{ef}\equiv-u b_{ef}\pmod\ell.
$$
这里从未在模合数的环中约掉非单位。由于 $\nu A=0$，所有 $v_{ef}$ 在有理数上张成的维数至多 $d_T$。一组整数向量的模素数秩不会大于其有理数秩，直接看非零子式即可。故
$$
 \dim_{\mathbb F_\ell}\operatorname{span}
        \{b_{ef}:\{e,f\}\in T,\ L_e\ne L_f\}\le d_T .             \tag{3}
$$

## 4　失去一个初始颜色要花一个维数

树从任一根边 $e_0$ 开始，按父先子后访问实边。把根表的名字按它们**第一次缺席**的先后次序记为 $c_1,\ldots,c_s$。从未缺席的名字不计。每步子表从父表至多换掉一项，故两个名字不可能在同一步首次缺席。

第 i 个首次缺席的树边对应交集指示向量 $b_i$，它在 $c_i$ 上为零，在所有还未缺席的根名上为一。取 $h=\min(s,k-1)$。在根表里还有一个 $c_*$ 未列入 $c_1,\ldots,c_h$，它在前 h 次缺席中都还在。对 $b_1,\ldots,b_h$ 检查 h 个坐标差
$$
               b_i(c_j)-b_i(c_*)\qquad(1\le i,j\le h).
$$
它们给出下三角矩阵，对角全是 $-1$。故在每个域上都线性独立，不必知道先前缺席的名字是否再次出现。由 (3) 得 $\min(s,k-1)\le d_T$。当 $d_T\le k-2$，必有 $s\le d_T$，所以至少 $k-d_T$ 个初始真名一直在。结合 (1) 证明定理。

## 5　几个可直接使用的版本

* **树较小。** 如果树至多有 $k-1$ 个顶点，$d_T\le |T|\le k-2$，其中 $|T|$ 表示树边数。不必求秩。
* **只看非零权重的行。** $\operatorname{row}\nu$ 包含在 $k\mathbf1_M-\mathbf1_E$ 对 $w_M\ne0$ 的张成中，因为固定一个 e，所有含 e 行的权重和为 $C=0$。所以这个张成维数减 $\operatorname{rank}\nu$ 是每棵树的 $d_T$ 的上界。把所有行都用上便是[行差空间](LECC_U3_PRIOR.md#insert-exchange)给出的上界。
* **逐行联合条件。** 也可直接在 (3) 以前使用实际表的所有中心化行计数 $k\mathbf1_M^{\mathsf T}A-U$ 的有理秩代替 $d_T$，因为每个 $v_{ef}$ 是它们的有理线性组合。由[异行稿 §18](LECC_U3_PRIOR.md#joint-direction)，坏表时该秩还不超过 $m(G)$。所以可用 $m(G)\le k-2$ 加上同一个分量中含 $w_M\ne0$ 的行作为充分条件。
* **拆名与删去单个位置。** 保留原图，先将每个真色支撑按有边连通分量拆名。仍为坏表，任何拆名后的解能还原。令 $D_H$ 为所有能写成 $M\setminus H=\{g\}$ 且 $w_M\ne0$ 的实边 g。若 $d_T\le k-2$，H 上的任何共同真名都不能出现在 $D_H$ 上，否则违反 (1)。所以即使没有这样的一行完全在 H 内，只要从原图删去 $D_H$ 会把 H 中两条实边分到不同的有边连通分量，也已证明可染。这个补充来自异行组的单边缺位观察。

## 6　一个次数无界的用法

令 $p$ 为素数，$k=p+1,\ r=k-3$。取六个点 $u,v,A,B,C,D$，边如下。

* $uv$ 与 $AB$ 各 r 条平行边，$CD$ 有 $r+1$ 条。
* $u,v$ 分别向 $A,B,C$ 各引一条边。
* $DA,DB$ 各一条。

这是 k 正则图。对每条 $uv$ 边所在的普通行，$D$ 必与 A、B 或 C 配对。A、B、C 两两之间只有 AB 可以配对，所以该行其余两边必为 AB 与 CD。全部 r 个这样的行用尽 AB，并在 CD 中留下恰一条。其余三行分别含 DA、DB 和剩下的 CD，各由 $u,v$ 与 A、B、C 中还空着的两个点匹配。$u$ 要分别用 A、B、C 各一次，有两种无固定点排列，$v$ 随之确定。

这两种安排交换 u 与 v 便互换。交换时固定每条 $uv$ 边的身份，并在 u,v 处取对应的星次序，其局部符号积不变。A、B、C 各换两个槽，故两种安排异号，$C(G)=0$。

固定 CD 中的一条实边 g。令 $M=\{uA,vB,g\}$。含 M 的普通分解构造只剩将 r 条 AB 与 r 条 CD 分别双射给 r 条 $uv$ 边。交换任意两条平行边的安排，在两个端点各换一次槽，符号不变。因此
$$
 |w_M|=(r!)^2,\qquad \nu_{uA,g}=\nu_{vB,g}=w_M.
$$
后两式因为三边中的任一所列配对已唯一确定 M。$r=p-2$，故两数不被 p 整除。取 M 上以 g 为根的两条树边。$k\ge4$ 时 $2\le k-2$ 直接适用。$k=3$ 时两条树边对应的 $r_{ef}$ 完全相同，秩差至多一，仍适用。

该族为六点多重图，次数无界、点数固定。未认定此前不存在其他证明。

## 7　有限核验与不能省略的前提

[代码](verify_signed_common_row.py)内有五个明确的实边表。按星约束递归求全部普通分解，另用完美匹配枚举校对每一份分解及符号到全局反号。用精确有理消元求秩，对删除所选行后的余图另求全部分解并核其符号和。执行 `python -X utf8 audit/verify_signed_common_row.py`，对应[输出](verification_signed_common_row.txt)如下。行差为全体行的张成维数减 $\operatorname{rank}\nu$，下一列只用非零权重行。

| 顶点数 | k | 无名分解数 | 行差 | 非零权重行差 | q | 树上差额 $d_T$ | $\lvert w_M\rvert$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 10 | 4 | 8 | 5 | 5 | 3 | 2 | 2 |
| 8 | 4 | 8 | 4 | 2 | 3 | 2 | 2 |
| 10 | 4 | 24 | 2 | 2 | 3 | 2 | 3 |
| 10 | 5 | 180 | 3 | 3 | 4 | 3 | 2 |
| 10 | 6 | 4160 | 2 | 2 | 5 | 2 | 4 |

首行是简单图。四个所选边对加到同色矩阵的行空间后，维数只增加二，尽管全部非零权重行的差额为五。只比较本文各项充分条件，不断言这些实例未被其他方法覆盖。

单个素数幂下的非零边对可能完全没有，也可能不能连接一份给定的普通行。即使抽象维数很小，也不能直接去掉连接或余图收尾的前提。上述结论是独立可检查的充分条件，**未给出所有图都能找到这样的普通行及树的证明**。

本轮检索 list edge coloring / colouring、perfect matching、signed sum、1-factorizations 和 Alon–Tarsi，arXiv、Palomar 修订 4839 及 [Goldbach 代码](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/main/lean/Conjectures/ListEdgeColouring)。参照 [Schauz](https://arxiv.org/abs/1705.00484)、[Jafari v2](https://arxiv.org/abs/2608.22895v2)、[Goel](https://github.com/david44hello/paper_list_edge_colouring_two_common_colours)。GitHub 用户仓库列表接口受限，原文可读。未找到已核实的一般静态结论，检索不穷尽。

## 8　少份分解的实际范围与多标记检验

在线检查　以下消去依赖事前给定各条边的整张表。  
核定向检查　普通分解计数和交错和均不使用线图核完美定向。  
DP 检查　差商对所有边只用同一组节点，原始行列式在同名真色上有相等列。任意对应没有这项共同结构。

查 [arXiv 的两种拼写](https://arxiv.org/abs/2608.22895)、1-factorizations / 1-factorisations、sign、parity、alternating、Alon–Tarsi、[Schauz 原稿](https://arxiv.org/abs/1705.00484)、Palomar 修订 4844、[Goldbach 的 Lean 库](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/main/lean/Conjectures/ListEdgeColouring)及 Goel 现行两交稿。一个旧链接失效，部分查询限频。未检得已核实的一般结论。

### 8.1　两份的次数限制

[同缺稿引理 47](LECC_U3_SAME.md#four-high)给出大于两点的四正则图的无名一因子分解数为偶数。它使[恰两份定理](LECC_SIGNED_EXCHANGE.md#two)的非空范围比字面小。若有恰两份 $F,F'$，取 $M\in F\setminus F'$。如果 $k\ge5$，从 $F$ 的其余行中任选四行，其并有一份分解，因而至少有两份。替换这四行就得到不同于 $F$、仍然含 $M$ 的分解，它不可能是 $F'$，矛盾。两个顶点时只有一份。所以大于等于三度时，恰两份只能出现在 $k=3,4$。证明原命题不依赖此计数。该限制影响研究价值的判断，不影响蕴涵的正确性。

更一般地，固定一份分解中的 $k-4$ 行，每一种补全数均为偶数。固定 $r\ge4$ 个待补行时，若 $r\ge5$，取其中任意一行保留，总有另一种补法仍保留它。另外，$r$ 行总分解数乘 $\binom r4$ 是偶数。对于固定一组待补边，把所有无名完整分解按其中选定的 $r-4$ 行分组双计即可。更宽的计数下界见引理 47 后。

### 8.2　任意多标记的交错和

沿用[交换稿 §2](LECC_SIGNED_EXCHANGE.md)的记号。在不同实边 $e_1,\dots,e_s$ 上分别标记次数小于 k 的 $T_1,\dots,T_s$，令 $a_u=\sigma(M_F(e_u))$。假设表坏，则
$$
 \sum_F\epsilon_F\mathbb E_\sigma\,
 W\det\big(A_{e_u}(T_j)_{a_u}\big)_{1\le u,j\le s}=0.              \tag{4}
$$

**证明。** 对 $s!$ 种分配标记权的方式，按置换奇偶作交错和。先固定各顶点的行号排列。所有未标记实边均为两端同行。对每条两端不同行的标记边，在行号集合上按其两端行号连一条边，保留平行边。每个行号在原来所有端点中出现偶数次，除去同行的边所用端点后仍为偶数次。故该辅助图若有边就含有圈，允许两条平行边组成的圈。交错和是标记位置与标记权之间的行列式乘未标记的公共因子。异行位置 $i,j$ 的整行为
$$
           \left(\frac{T_b(t_i)-T_b(t_j)}{t_j-t_i}\right)_{b=1}^s .
$$
沿圈定向，各行乘对应的非零分母再相加为零，所以有异行的项全消失。余下全是普通分解，逐行除去普通对角因子得到 (4)。这里是在原始未归一化矩阵中先消去异行项，并不假设任意指定的星行号也能给出此恒等式。

当 $s>k$，多项式空间本身维数不足，式子平凡。常数标记在每条边上都是普通标记，沿此列展开退回较小等式。故 $s=k$ 也不增加条件。在三度时它不能直接超越双标记。对 $3\le s<k$ 暂只记为必要条件，不把它记作新的可染图类。



## 9　整数核证明与 Lean

[Lean 源码](LECC_SIGNED_COMMON_ROW.lean)导入[总规格](GeneralListEdgeColoringSpec.lean)与[交换稿的局部形式化](LECC_SIGNED_EXCHANGE.lean)。下面给另一份证明，直接用整数，不必导入维数理论。$N=\nu,\ R=-r$，取与 §1 相同的图及覆盖 H 的连边，允许定向成从根可达的边集。

**允许逐边对改变模数。** 取同一素数 $\ell$。对每个使用的边对，允许选择自己的 $m,a$，满足 $\ell^a\mid m,\ \ell^a\nmid \nu_{ef}$。只要求交换式 (9) 对该模数及左端线性型
$$
 V=(R_{ef}A)\cdot z=\nu_{ef}U-kT_{ef}
$$
成立。在 §1 中可取 $m=k-1$。在[异行稿 §19](LECC_U3_PRIOR.md#divide-rows)的情形，还可以直接取 $m=\ell^{\delta+1},\ \delta=v_\ell(\nu_{ef})$。由于 $\ell\mid k-1$，两个乘积 $(k-1)\nu_{ef}$ 与 $(k-1)R^{\rm rem}_{ef}$ 都消失，后一个使用异行稿 (77)，上标 rem 区分[交换稿 (7)](LECC_SIGNED_EXCHANGE.md)的三次余项和此处的整数行向量。将 (8) 直接模 m 即可，不能先将左端线性型中的 k 改成一。此处理不要求先在有理数约分。Lean 的 `residue_variable`、`extract_variable`、`fixed_law` 对应这两种入口。

**整数核证书。** 假定有 d 个整数行 $B_i$ 使任一整数向量 x 满足
$$
        Nx=0,\ Bx=0\quad\Longrightarrow\quad
        R_{ef}x=0\quad(\text{所有使用的边对}).
$$
这就是源码的 `Gap`。有理秩差至多 d 时可选 d 个新行补足，数量不够补零。此处行数较少的约束只涉及普通图。若要使用额外的分支条件，也可以给 N 另加所有已知消掉真名示性列的行，此时用于检验模数的 $\nu$ 项保持原数值，不能任意替换。当前源码用同一个 N，不包含任意加行这一变式。

取根表中任意至少 $d+2$ 个真名作为 S。在 S 上给一个未知整数列 u，解 $d+1$ 个齐次方程
$$
                  \sum_{c\in S} u_c=0,\qquad BA_Su=0 .
$$
取非零整数解，除掉所有系数公有的 $\ell$ 因子。$A_S$ 表示只保留 S 中列的 A。源码中 `integer_kernel` 对方程数归纳，选非零元消主列再乘回主元，`primitive` 在非零坐标的绝对值中取最小。由于 $NA=0$，以 $x=A_Su$ 代入整数核证书得到 $R_{ef}A_Su=0$。

设某一步前，所有满足 $\ell\nmid u_c$ 的真名都在父表内。若这一步丢掉其中之一，则由两表至多差一项，至多丢掉这一名。两表交集上的 $u_c$ 之和模 $\ell$ 非零。另一方面，已证式 (10) 的**所有**坐标，包括两表以外的零坐标。与 u 相乘求和可知 $\nu_{ef}$ 乘这个和模 m 为零。因 $\ell^a\mid m,\ \ell^a\nmid\nu_{ef}$，推出这个和为零模 $\ell$，矛盾。因此所有非零模 $\ell$ 的根名都一直存在。又因总和为零，这样的名字至少两个。

`two` 因而表明根表中任取 $d+2$ 项，至少有两项到达所有指定实边。若 $d+2\le k$，先取整个根表得到至少一个幸存者，再取所有丢失者加一个幸存者，必须不足 $d+2$ 项，即得 §1 的界。`common_bound` 可用于所有从根可达的目标边，不要求目标本身为匹配。

**形式化边界。** `restore` 在 $\{e:e\notin M\}$ 上用每张表删去共同色后的解恢复原图。`criterion` 对每表至少 k 项先任缩，再将坏表必要条件、整数核证书和余图的列表可染性连到 `LECC.General.Proper`。尚未在这个模块证明从图生成有理交换式、各例证书以及 $w_M\ne0$ 给出的余图可染性。不得把形式化范围提升到完整图论定理。

正式路径在新的空输出目录按总规格、交换、公共行次序编译，Lean 4.35.0，警告视错。三模块 21 处公理检查，公共行模块占 13 处，均仅标准公理或其子集。

<a id="char-zero"></a>
## 10　特征零下的共同色问题

在线检查　整套静态表先固定，以下给真名同时赋独立权。  
核定向检查　只依赖普通分解的带号和与可独立验收的余图染色，没有核完美定向假设。  
DP 检查　同一个真名跨边共享变量及数值，余图每表至多删同一个名字。任意对应不保此结构。

2027-01-01 续接检索。查 list edge coloring / colouring、edge-choosability、signed 1-factorizations / factorisations、Alon–Tarsi、determinant、interpolation，arXiv、Palomar 修订 4854、GitHub。参照 [Schauz](https://arxiv.org/abs/1705.00484)、[Dvořák](https://arxiv.org/abs/2301.06571)、[Jafari v2](https://arxiv.org/abs/2608.22895v2)、[Goel 两共同色稿](https://github.com/david44hello/paper_list_edge_colouring_two_common_colours)、[Goldbach 源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/main/lean/Conjectures/ListEdgeColouring)、[在线反例](https://github.com/truth-mines/online-list-edge-colouring-counterexample)及[待证规格](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean)。Goel 稿的大度简单计数保留相邻表交上界，在线反例不否定静态命题。未检得已核实的一般证明，OpenAlex 受限，未核首创。
