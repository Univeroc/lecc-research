# 任意次数下二维局部核的传播

2027-01-01 北京时间 · 沿[特征零同行稿 §§2–4](LECC_SIGNED_CHARACTERISTIC_ZERO.md#local-kernel)继续。陈冯鹏宇提出一般问题，Codex 推导及自查。以下是可逐项审查的手证，尚未独立复核。结论不依赖任何有限图目录。

在线检查　$K$ 使用整套静态表的全部普通行计数。  
核定向检查　使用两个代数恒等式和普通行，无核完美定向要求。  
DP 检查　同一真名在全图共享坐标，使同一向量的幂次能在两表间比较。

<a id="result"></a>
## 1　可用于主线的结论

按[前稿 §1](LECC_SIGNED_CHARACTERISTIC_ZERO.md#result)，$G$ 是有普通 $k$ 边染色的非空有限无自环 $k$ 正则多重图，$k\ge3$。平行边有独立身份。每边固定恰 $k$ 元表。设这些表无解。$F$ 取全部无名一因子分解，$\epsilon_F$ 是每点固定槽序下的行号置换符号之积。$M_F(e)$ 为 $F$ 中含 $e$ 的那一行，
$$
 \nu_{ef}=\sum_F\epsilon_F[M_F(e)=M_F(f)],\qquad
 w_M=\sum_F\epsilon_F[M\in F].
$$
设 $b_M=\sum_{g\in M}\mathbf1_{L_g}$，$U=\sum_g\mathbf1_{L_g}$。取所有实际行的 $b_M-U/k$ 的有理张成空间 $S$，$K=S^\perp$。对真名集 $A$ 记
$$
 K_A^0=\{u\in K:\operatorname{supp}u\subseteq A,\ \sum_i u_i=0\}.
$$

**定理。** 以实边为点，非零 $\nu_{ef}$ 的不同边对为连线。若一个分量中有一条边的表 $A$ 满足 $\dim K_A^0=b\ge2$，则该分量中每一张表的局部核都恰为 $K_A^0$，因此至少有 $b+1$ 个共同真名。

这使[前稿 §5 的加权判据](LECC_SIGNED_CHARACTERISTIC_ZERO.md#start-cover)能对所有 $k\ge3$ 统一取起点要求 $\tau=2$。若该分量还含一份 $w_M\ne0$ 的完整普通行，即可固定共同名并按[公共行 §2](LECC_SIGNED_COMMON_ROW.md)完成余图。未证任一假想坏表总有合适分量与整行，尤其 $\nu$ 全零时这里不提供它们。

### 1.1　仅用的输入

固定 $\nu_{ef}\ne0$ 的一条连线，$A=L_e,\ B=L_f,\ H=A\cap B$。集合也表示示性向量，向量相乘按坐标进行。设 $p=k-1,\ q=k-2,\ \Delta=A-B$。沿用[前稿式 (1)–(5)](LECC_SIGNED_CHARACTERISTIC_ZERO.md#identities)中的 $R\in S,\ \Sigma=A+B+R$ 及反对称双线性型 $D$，其任一输入在 $K$ 中时为零。$\mathbf1\in K$，故 $R(\mathbf1)=0$。记
$$
 x_A=\sum_{i\in A}z_i,\quad Y_A=\sum_{i\in A}z_i^{-1},\quad P_A=\prod_{i\in A}z_i .
$$
令 $Z=\{u\in K:A(u)=B(u)=0\}$。所需两式是
$$
 p\,\Sigma(uz)\Delta(z)+\Delta(uz)\Sigma(z)-k\Delta(uz^2)+D(uz,z)=0
          \quad(u\in Z,\ z\text{ 任意}),                            \tag{1}
$$
$$
 P_A\{kq-Y_A(x_B+R(z))\}
    =P_B\{kq-Y_B(x_A+R(z))\}.                                     \tag{2}
$$
(2) 用于 $z_i$ 是一个或多个变量的 Laurent 单项式、各自的整指数向量均在 $K$ 中。最后还用到[前稿 §3.2](LECC_SIGNED_CHARACTERISTIC_ZERO.md#transport)的公共部分引理，即 $A\ne B$ 且 $K_H^0\ne0$ 时 $K_A^0=K_B^0=K_H^0$。该引理另用未特化的节点恒等式，不能只由 (2) 替代。对于有理向量一律先清分母。

<a id="poles"></a>
## 2　零和方向如果能移出一张表，就只动两个坐标

取 $u\in Z$ 整数，支撑在 $A$ 内，在 $A\setminus B$ 上不全为零。下面证明
$$
                      u=a(\mathbf e_i-\mathbf e_j),
 \qquad i,j\in A\setminus B,\quad i\ne j,\quad a\ne0.             \tag{3}
$$
先在 (1) 比较 $z_i^2$，得 $k u_i\Delta_i(\Sigma_i-1)=0$。故 $A\setminus B$ 上 $u_i\ne0$ 的位置满足 $\Sigma_i=1$，即 $R_i=0$。

**取倒数。** 在 (1) 代 $z_i=(x-u_i)^{-1}$，记 $d(x)=\sum_i\Delta_i/(x-u_i)$。$d$ 不为零，因为 $A\setminus B$ 上任一非零值都给出一个正留数的极点，$B\setminus A$ 上全是零。由 $uz=xz-\mathbf1$，$D(uz,z)=0$。还有
$$
 \Sigma(uz)=x\Sigma(z)-2k,\quad \Delta(uz)=x d,\quad
 \Delta(uz^2)=-x d'-d.
$$
代回，消去 $kx d$ 后得到
$$
               \sum_i\frac{\Sigma_i}{x-u_i}=
                         \frac{2p-1}{x}-\frac{d'(x)}{d(x)}.       \tag{4}
$$
每个非零数 $\ell$ 上，左边的留数为 $\sum_{u_i=\ell}\Sigma_i$。若 $\ell$ 出现在 $A\setminus B$，则 $d$ 有一阶极点，右边留数是一。否则 $d$ 在那里没有极点，右边留数是零或负的零点阶数。将 $A\setminus B$ 上每个活动位置的一扣去，得到
$$
                  \mu_\ell:=\sum_{i\in H:\ u_i=\ell}\Sigma_i
                         \le0\qquad(\ell\ne0).                   \tag{5}
$$
在零处 $d$ 有一阶极点，其留数是 $A\setminus B$ 非零位置数的相反数。故 (4) 还给出
$$
                    \sum_{u_i=0}\Sigma_i=2p=2k-2.                \tag{6}
$$

**取正实数幂。** 令 $z_i=t^{u_i}$，$t>0,\ t\ne1$，$P_A=P_B=1$。置
$$
 X=x_A-x_B=\sum_{i\in A\setminus B}(t^{u_i}-1),\qquad
 Y=Y_A-Y_B=\sum_{i\in A\setminus B}(t^{-u_i}-1).
$$
$A\setminus B$ 上坐标和为零且不全零，故由严格算术几何平均不等式，$X,Y$ 都为正。(2) 给
$$
                Y(x_B+R(z))=Y_B X.
$$
于是 $2x_B+R(z)>x_B>0$。左边作为 $t$ 的 Laurent 多项式，非零幂 $\ell$ 的系数恰为 $\mu_\ell$，因为 $R_i$ 在 $A\setminus B$ 的活动位置全为零。由 (5)，若任何正幂有负系数，令 $t\to\infty$ 矛盾，负幂则令 $t\to0^+$。因此所有这些系数都为零，$2x_B+R(z)$ 恒为它在 $t=1$ 处的值 $2k$。$x_B$ 是正项和且有界，故 $H$ 上 $u_i$ 全零。

由 (6) 及 $\sum_i\Sigma_i=2k$，非零位置的 $\Sigma_i$ 之和为二。这些位置都在 $A\setminus B$，每处贡献一，恰有两处。其坐标和为零，得到 (3)。

<a id="second"></a>
## 3　两个坐标之外不能再有一个改变总和的方向

设 $\mathbf e_i-\mathbf e_j\in K$，$i,j\in A\setminus B$ 不同。则
$$
                        B(v)=0\quad(v\in K_A^0).                 \tag{7}
$$
假设反面，取整数 $v\in K_A^0$，必要时变号令 $b=B(v)>0$。在 (2) 取 $z_\ell=s^{v_\ell}t^{[\ell=i]-[\ell=j]}$。由 §2 首段 $R_i=R_j=0$，所以 $R(z)$ 不含 $t$。写
$$
 A_0=A\setminus\{i,j\},\quad M=\sum_{\ell\in A_0}s^{v_\ell},\quad
 T=\sum_{\ell\in B}s^{-v_\ell},\quad P=s^b,\quad W=x_B+R(z).
$$
星号表示 $s\mapsto s^{-1}$，因而 $x_B=T^*$。$P_A=1,\ P_B=P$。比较 $t^1$ 项及常数项依次得到
$$
 W=s^d T,\qquad d=b+v_i+v_j,\qquad
 kq(1-P)= M^* W-P T (M+R(z)).                                   \tag{8}
$$
**须保留最后一项中的 $R(z)$。** 它要由整除关系消去。

在 $s=1$ 处，$T(1)=k,\ T'(1)=-b,\ W'(1)=b$，后者用 $R(v)=0$。因此 $kd=2b$。(8) 给 $T\mid 1-s^b$ 于有理 Laurent 多项式环中。于是 $T^*$ 与 $T$ 相差一个单位。确实，清去最低幂后，$T$ 的全部非零复根都是单位根，复共轭保重数且等于取倒数。若为单项式也成立。由 $s=1$ 的值和导数，单位只能是 $s^{2b/k}=s^d$。故 $W=T^*$，$R(z)=0$。

令 $J=TM=\sum_{\ell\in A_0,\ h\in B}s^{v_\ell-v_h}$。有 $J(1)=kq$，(8) 现在成为
$$
                       J^*-kq=s^b(J-kq).                        \tag{9}
$$
若 $J$ 有一个非常数项，则 $J-kq$ 在零次的系数严格为负，其余系数非负。左边的零次系数严格为负，右边零次系数是原来的 $-b$ 次系数，非负，矛盾。因此所有 $v_\ell-v_h$ 都为零。$|A_0|=k-2\ge1$，故 $B$ 上 $v$ 为常数。而 $B\setminus A$ 非空且 $v$ 支撑在 $A$ 内，故常数为零，与 $b>0$ 矛盾。

<a id="transport"></a>
## 4　传播与假设边界

若 $A=B$，无需处理。若不同，$K_A^0$ 内再加 $B(u)=0$ 一条方程，仍有非零解 $u$。若 $K_H^0=0$，每个这样的非零解都必须在 $A\setminus B$ 上有非零坐标。第 2 节给出一对坐标，第 3 节于是给出 $B$ 在整个 $K_A^0$ 上恒零。现在 $K_A^0$ 的每一非零向量都正比于某个差集内的坐标差。有限多条直线不能覆盖维数至少二的有理向量空间，矛盾。

所以 $K_H^0\ne0$。应用 §1.1 所列的公共部分引理，两端局部核相等。沿路归纳无维数损失。共同核全体向量的支撑并在每一张表内，在 $s$ 个坐标上零和子空间的维数至多 $s-1$，得到至少 $b+1$ 个共同名字。

使用的查新包括[此前细分稿 §5](LECC_SIGNED_FIBRES.md#review)、两种拼写的 [Palomar](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring) 修订 4882、arXiv 的 Laurent / determinant 与列表边染色组合、[Dvořák 原文](https://arxiv.org/abs/2301.06571)及 [Goldbach 连接代码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean)。未查得能确认覆盖此步骤或一般静态 LECC 的外部证明，非穷尽检索。
