# 三正则图的整除检验

2027-01-01 · 接[双标记交换式 (8)](LECC_SIGNED_EXCHANGE.md)、[单行消去](LECC_U3_SAME.md#cauchy)。[程序](verify_exchange_cubic.py) · [记录](verification_exchange_cubic.txt)。手证，未独立审查。

在线检查　每个名字的总出现次数和普通行上出现次数都取自整套静态表。  
核定向检查　只用普通分解在各顶点的标签和符号。  
DP 检查　同名在全图用同一变量，并明确使用含有同一真名的完美匹配。任意对应不能保留这两步。

## 1　结论

固定有限连通无环三正则多重图 G，有普通三边染色。沿用交换稿的无名分解 F、符号 $\epsilon_F$、$C$ 和 $\nu$。对整数边向量 d 写
$$
 Q_e(d)=\sum_F \epsilon_F\left(\sum_{g\in M_F(e)}d_g\right)^2,
 \qquad s(d)=\sum_g d_g .
$$

**定理 1。** 假设 $\nu$ 模三没有零行。若一套给定的静态三列表无解，则有一张实际列表 R，恰好 R 中的三个名字在全部表中的出现次数均为 $2\bmod 3$，其他名字的出现次数均为 $0\bmod 3$。特别地，存在一个零一边向量 d 满足
$$
  \nu d=0,\qquad Q_e(d)=0\quad(\forall e),\qquad s(d)\equiv2\pmod3. \tag{1}
$$
如果预先将每个真名的支撑按连通分量拆名，这套新表也坏，可以要求 d 的支撑连通。R 中三个真名的相应支撑还有公共边，但只取一个就足够得到 (1)。

**定理 2。** 若 $\nu$ 模三没有零行且下面任一条件成立，则 G 对任意静态三列表可染。

* 存在整数列 a 和正整数 b，使得 $\nu a\equiv b\mathbf 1\pmod{3b}$。
* 在 $\ker_{\mathbb F_3}\nu$ 上，二次型 $s^2$ 属于各个 $Q_e$ 的线性张成。
* 更一般地，可在整数核逐坐标模三后得到的子空间上检验第二项，或只要求各 $Q_e$ 的公共零点都满足 $s=0$。

第一项把 (1) 左乘 $a^{\mathsf T}$，可在整数上先约 b。第二、三项的直接理由是 (1) 会给出 $s(d)^2=1$。若 $C\ne0$ 可直接使用普通符号和判据。表更长时任选三项。**未证明没有零行就必有上述检验。**

## 2　交换恒等式在三度时的化简

对每边表记 $x_e,y_e,w_e$ 为其真名变量的三个初等对称式。设 U 为全图所有表项之和，P 为所有表项的平方和，均计重数。在 F 中令 $a=M_F(e), b=M_F(f)$，$I=[a=b]$。每行的总和 $X_a$、二次式 $Y_a,h_a$ 和 $H=\sum h_a$ 同交换稿 §3。尖括号为对 F 的带号和，记
$$
 K=\langle X_aX_b\rangle,\qquad T=\langle I X_a\rangle,\qquad
 H_{ef}=\langle I H\rangle,\qquad G_e=\langle H X_a\rangle.
$$

若 $a\ne b$，余下第三行的和是 $U-X_a-X_b$。从 $2H=P+\sum X_i^2$ 展开得
$$
 X_aX_b=H-(P+U^2)/2+U(X_a+X_b)-X_a^2-X_b^2 .
$$
若 $a=b$，右侧还要加 $3X_a^2-2UX_a-H+(P+U^2)/2$。单行消去使 $\langle X_a\rangle,\langle X_a^2\rangle$ 等于零。对一颗星的三条边分别使用单行消去再相加得 $\langle H\rangle=0$。因此
$$
 K=3\langle I X_a^2\rangle-2UT-H_{ef}+(P+U^2)\nu_{ef}/2 .
$$
代回[交换稿 (7)–(8)](LECC_SIGNED_EXCHANGE.md)，取 $k=3,p=2,q=1$，模三有
$$
 0=G_e-G_f+(x_e-x_f)(K-UT+H_{ef})
    +\nu_{ef}\bigl(U(y_e-y_f)+y_ex_f-x_e y_f\bigr).
$$
此处 $K-UT+H_{ef}=-(P+U^2)\nu_{ef}$ 模三。相邻边不能在同一普通行，故 $G_e=G_f$ 模三。图连通使这个差项对所有边对都消失。由此，在形式多项式环 $\mathbb F_3[z_c]$ 上得到
$$
 \boxed{\quad
 \nu_{ef}\left((y_e+P+U^2)(x_f+U)-(y_f+P+U^2)(x_e+U)\right)=0 .
 \quad}                                                           \tag{2}
$$
取模只在已有整数等式上进行，这里的 2 在模三下可逆。

## 3　分类与整图

令 n 表示全图各真名总次数的模三列向量。对一张三元表 A 记
$$
 r_A=n+\mathbf1_A,\quad \ell_r=\sum_i r_i z_i,\quad
 P_r=\sum_i r_i z_i^2 .
$$
每个 $r_A$ 的坐标和都为零。对 $A=L_e$ 有
$$
 \ell_{r_A}=x_e+U,\quad y_e+P+U^2=P_{r_A}-(\ell_{r_A}+U)\ell_{r_A}.
$$
因为 $2=-1$，后一式正是 $y_e=P_{\mathbf1_A}-x_e^2$ 的展开。

把不同实边当作点，若 $\nu_{ef}$ 模三非零，就在辅助图 J 把两点相连。坏表使 $C=0$，因而 $\nu$ 的对角为零。对原图任一顶点，三条关联边的 $\nu$ 行相加为零，这是因为每份普通行在该顶点恰用一条边。若这三行在 J 中分属不同分量，则至少有一行单独在一个分量中。其非零列坐标与另外两行分离，无法相消。由无零行，三条边在同一分量，进而由原图连通，J 连通。

若已有 $r_A=0$，就得到定理 1 的 R。以下假设所有 $r_A\ne0$。(2) 使
$$
             P_{r_A}/\ell_{r_A}-\ell_{r_A}                        \tag{3}
$$
在 J 的相邻点相同，故对全部实际表取值相同。分母非零是此处的假设。所有表相同当然可染，故至少两张不同。

取两个不同的 r,s。若 $\ell_s=-\ell_r$，则 $P_s=-P_r$，代入 (3) 要求 $2\ell_r=0$，不可能。其余情形两线性型不成比例。交叉相乘并用线性型的素性得 $\ell_r\mid P_r$。此论证对每个 r 都适用。

因此 $P_r$ 是两个线性型的乘积。在奇特征下其对称矩阵的秩至多二，而其对角矩阵的秩恰是 r 的非零坐标数。由 r 非零及坐标和为零，它必为 $\mathbf e_i-\mathbf e_j$。代回 (3) 得 $2z_j$，于是所有实际表的 j 相同。若两表 A,B 不同，比较
$$
                  \mathbf1_A-\mathbf1_B=\mathbf e_i-\mathbf e_l
$$
即知 $A\setminus B=\{i\}, B\setminus A=\{l\}$。固定 A，所有其他表就都含同一对真名 $A\setminus\{i\}$。取其中一个共同名，按任一普通三边分解用于第一行。从其余边表删去这个名字，每条边至少还有两项。剩余两行组成偶圈的并，允许平行二圈。各圈若表全等可交替染。否则从相邻两表有差的一处开始，首边用末边没有的一项，沿圈贪心。矛盾。

得到 R 后，取其中任一名的支撑 d。由[交换稿 (4)](LECC_SIGNED_EXCHANGE.md) 的一次和二次函数分别得到 $\nu d=0$ 及 $Q_e(d)=0$，均为整数式。定理得证。

## 4　计算范围与一个取模次序的例子

[复算程序](verify_exchange_cubic.py) 读[原乘积目录](verification_signed_products.txt)，用完美匹配枚举重新取无名普通分解。每个匹配用端点交叉数的奇偶取符号，与固定各星边序的符号最多差全体共同因子。见[原同色稿](LECC_SIGNED_PAIRS.md)。先检验是否有零行，再解 $\nu a=\mathbf1$ 模三。未判定而无零行的记录计算 $\ker_{\mathbb F_3}\nu$ 的基 K，令 $P_F$ 是每份分解的同行零一矩阵。对每条 e 构造
$$
 A_e=\sum_F\epsilon_F (P_F K)_{e,*}^{\mathsf T}(P_F K)_{e,*},
 \qquad v=\mathbf1^{\mathsf T}K.
$$
求线性组合 $\sum a_e A_e=v^{\mathsf T}v$。每个解回代检查。程序只处理边数至多 39、分解数至多 100 的输入，矩阵运算在每次求和或乘积后及时按三取余，乘加数在有符号 64 位范围内。命令为 `python -X utf8 audit/verify_exchange_cubic.py`。

[输出](verification_exchange_cubic.txt)中 1174 条记录有 328 条模三带零行，本定理不管。余下 846 条中 835 条全一列在模三列空间里，11 条用平方项。原乘积规则对这 846 条也都通过。这里改用普通分解及行矩，**没有新增 846 个图**。每个平方项的输出为零起始边号和系数。

为检验是否可直接假定上面这个模三张成总成立，另找一个 26 点、22 份无名分解的三正则图，graph6 编码如下。

~~~text
YhCGGC@_G?g@C@@?c?G?@?OC?GGC?G??C?_@??CG???`??@???P_??A_
~~~

它的普通符号和为零，模三无零行。全一列不在模三列空间，$v^{\mathsf T}v$ 也不在 $\{A_e\}$ 张成中。程序分别给出非零总和核向量，以及一项对偶检验，构造线性泛函在所有 $A_e$ 上为零、在目标上为一。仅否定这一张成结论，不否定若干二次型的联合零点检验。用脚本的边序和符号取
~~~text
[-3,-12,0,1,0,10,0,17,0,-20,0,-10,0,-27,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,-27,0,0,0,-27,0,0,0]
~~~
为 a。直接有 $\nu a\equiv27\mathbf1\bmod81$，故定理 2 第一项可用。该例说明先保留整数等式能补回模三直接求核时丢掉的约束。

本轮检索 arXiv 的 list edge coloring / colouring、cubic、1-factorizations、Kotzig、Pfaffian，Palomar 两种拼写修订 4832。读 [Goldbach 源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/main/lean/Conjectures/ListEdgeColouring)、[Goel 两表交集稿](https://github.com/david44hello/paper_list_edge_colouring_two_common_colours#abstract)、[重复三表稿](https://github.com/david44hello/paper_list_edge_colouring_repeated_triples)及既有试错记录。GitHub 的仓库列表 API 限流，原稿可取。未找到可直接引用的一般静态证明，检索不穷尽。没有作首创性认定。
## 5　条件性 Lean

[模块](LECC_SIGNED_EXCHANGE_CUBIC.lean) 导入[项目总规格](GeneralListEdgeColoringSpec.lean)。Lean 4.35.0 在单独输出目录按警告视错编译，两模块通过。本模块六项公理输出仅使用 propext、Classical.choice、Quot.sound。实际结论使用 LECC.General.Proper，平行边仍保有不同的边编号。

主定理 `criterion` 的输入是一个普通三色见证、一族普通三行分解和符号、模三无零行、整数或平方证书、三元表和特殊的坏表必要条件。任一对相邻边须有一条与二者都相邻的边，三正则图在共享端点的第三条边满足。整数证书允许 b 非单位，先在整数环约掉 b。平方证书只要求整数核值上的二次型等式。输入中还要求若表坏，则总符号和为零、每个支撑满足两个整数矩，且 (2) 在对真名集合取零一赋值时成立。

核验部分从证书推出所有支撑的总数模三为零。这时 (2) 在任意非零矩阵项上迫使两表完全相同，因为异表一定能找到名字集在一张表里取二项，在另一张表里取一项。再由星上三行带号和为零，直接推出相邻边的表相同，按普通标签在各自的表中取相应下标即可。无需在 Lean 中构造辅助图的连通路径。

未形式化行列式的原始展开、坏表必要条件的生成、任一目录图的证书构造或 §3 的完整余数分类。整图无条件结论仍按手证。
