# 二部内岸的真实解权重，任意三表的 K₂,₃

2027-01-01 · [边界插值](LECC_BOUNDARY_GRID.md)和[真实解权重](LECC_BOUNDARY_STAR.lean)的补充。主要结果为手证，附符号恒等式、小规模实例核对和[三种延拓规则的局部 Lean 证明](#lean)，未经独立审稿。

**结果。** 令 $K_{2,3}$ 的两点侧为两行，三点侧为三列，每列接一个口。任意六张内部三元表都允许选取有理数**常数权重**，使真实内部解的加权和给出非零 $\mathcal H_3$ 多项式。只用内边表，预先不读三张口表。在[等表时旧插值全部抵消](LECC_BOUNDARY_GRID.md#example)的情形，新权重仍有效。

* 当三列的两行之差并不相同时，主线的原插值已给出一个二次多项式。
* 当这三个差相同时，本文另外构造常数权重，所得最高齐次部分恰为 $\Delta_3$。
* 任意 $k\ge2$ 的 $K_{k-1,k}$，若每列内部同表，允许不同列用不同的表，存在常数权重，最高齐次部分为 $\Delta_k$。若每行内部同表，允许不同行用不同的表，能取 $\Delta_k$ 本身作证书，给出多项式权重。

[既有的缩星规则](LECC_STAR_PORTS.md#k23)利用全长表少边权限，穷尽六表得到严格缩图。本文直接证明一岸能给出所需权重，未调用该穷举。[后续手证](LECC_U3_DIFF_SEPARABLE.md)在三列差相同的分支还给出严格缩星。任意二部内岸是否都满足同样结论仍未解决。

在线检查　固定所有内边表，内部解的权重必须由这些表共同确定。  
核定向检查　构造只需交换、插值和二部匹配分解，不假定线图有核完美定向。  
DP 检查　列表中的同名颜色共用数值。行列两端独立变换冲突对应时，这一做法没有给出所需的读回。

## 1　对象和两项工具

内图为 $K_{k-1,k}$。每个列点有 $k-1$ 条内边并接一口，口分别记为 $X_1,\ldots,X_k$。行点已经满度。各表长度为 $k$，有更长的表可先缩取。把真色名赋不同有理数，以下也用色名表示相应数值。对每份真实的内部正常列表解 $f$ 令

$$
 A_f(X)=\prod_{i=1}^k\prod_{b=1}^{k-1}(X_i-f(b,i)),\qquad
 S(X)=\sum_f w_f A_f(X).
$$

若 $S(y)\ne0$，则同一份真实内部解避开各自的口色 $y_i$。不同列的口在这一岸无需互异。$S$ 对应主线的 `score`，此处 `clashes` 为 1。常数权重指 $w_f\in\mathbb Q$，允许为负。多项式权重指 $w_f\in\mathbb Q[X_1,\ldots,X_k]$。

令 $V(x)=(1,x,\ldots,x^{k-1})^\mathsf T$，$T$ 把列向量下移一位，首项补零。$\Delta_k=\det(V(X_1),\ldots,V(X_k))$。$\mathcal H_k$ 是 $\Delta_k$ 逐变量降幂后所有结果的线性张成，降一次不乘指数，常数降一次变零。

**行列式。** 任取 $U_i=I+\sum_{r=1}^{k-1}u_{ir}T^r$。则

$$
 D(X)=\det\big(U_1V(X_1),\ldots,U_kV(X_k)\big) \tag{1}
$$

属于 $\mathcal H_k$，且最高齐次部分为 $\Delta_k$。逐列展开，$T^rV(X_i)$ 恰为第 $i$ 个变量降 $r$ 次的结果。选了非零次下移的项次数都严格降低。

**从取值获得权重。** 设每列内表并为 $M_i$，$P$ 的每个变量次数至多 $k-1$。如果在 $\prod_iM_i$ 的每个 $P(y)\ne0$ 格都能选到一份真实内解 $f_y$ 避开 $y$，则有多项式权重给出 $S=P$。事实上，逐变量插值给

$$
 P(X)=\sum_{y:P(y)\ne0}P(y)\prod_i\prod_{a\in M_i\setminus\{y_i\}}
                  \frac{X_i-a}{y_i-a}. \tag{2}
$$

每项都被 $A_{f_y}$ 整除，因为在该列用到的 $k-1$ 个内色互异，属于 $M_i\setminus\{y_i\}$。用商按解分组即得，权重在变量 $X_i$ 上的次数至多为 $|M_i|-k$。当各 $M_i$ 恰有 $k$ 色时，这就是常数权重。下文也在单独选的三个值上用插值的唯一性证明常数张成。

## 2　任意 k 的两类完全二部内岸

所需的二部匹配分解是初等的。最大度至多 $q$ 的二部图，可补孤立点使两部大小相同，再在两部缺度之间任意逐一连边补成 $q$ 正则，允许平行边。每个顶点子集向对部发出的边数给出 Hall 条件，故可逐次抽完美匹配，限制回原图即分成 $q$ 个匹配。

### 每列同表

第 $i$ 列的 $k-1$ 条边都用 $C_i$，$|C_i|=k$。在 (1) 中取 $u_{ir}=(-1)^r e_r(C_i)$，$e_r$ 为初等对称函数。对 $y_i\in C_i$，第 $i$ 列的第 $r$ 个分量，从零编号，为

$$
 \sum_{j=0}^r(-1)^j e_j(C_i)y_i^{r-j}
   =(-1)^r e_r(C_i\setminus\{y_i\}).
$$

因此整列是 $\prod_{a\in C_i\setminus\{y_i\}}(t-a)$ 按降幂排成的系数向量。如果有一个真色属于全部 $k$ 个剩表，在该色取值就是消去每列的非零线性泛函，行列式必为零。

所以 $D(y)\ne0$ 时，每个颜色在剩表中出现至多 $k-1$ 次。作列点和真色点之间的二部图，每个剩表元素给一条边。每列度为 $k-1$，每色度至多 $k-1$。按上面的匹配分解给边标行，每个匹配在每个列点恰有一边，同一行没有重色。这就是避开 $y$ 的真实内解。由 (2) 得到常数权重。

### 每行同表

第 $b$ 行的全部内边用 $R_b$，$|R_b|=k$。此时每组两两不同的口色 $y_1,\ldots,y_k$ 都能延拓。作行点与真色点之间的二部图，各行连向本行的全部颜色，再临时增添第 $k$ 行，连向 $\{y_1,\ldots,y_k\}$。每行度为 $k$，每色度至多 $k$。分成 $k$ 个匹配，按新增行上颜色 $y_i$ 所在匹配给匹配编号 $i$。删除新增行，把第 $i$ 个匹配上的真色填到原来各行的第 $i$ 列，便同时满足行、列和口上的约束。

故取 $P=\Delta_k$ 可直接读回真实解，(2) 给出多项式权重。此方法没有证明这里任意 $k$ 都能取常数权重。

## 3　K₂,₃ 未发生抵消时

令两行的列表为 $A_i,B_i$，$i=1,2,3$。定义

$$
 a_i=\sum A_i,\quad b_i=\sum B_i,\quad
 c_i=h_2(A_i),\quad d_i=h_2(B_i),\quad \eta_i=a_i-b_i,
$$

其中 $h_2$ 为二次完全齐次对称函数。可给第 $m$ 个真色赋 $3^m$，从 $m=0$ 开始。这样两列 $\eta$ 相等，当且仅当两列在各真色上的出现次数之差都分别相等。若两套差向量不同，取最高个不同位 $m$，该位贡献绝对值至少 $3^m$，所有低位总绝对值至多 $2\sum_{j<m}3^j=3^m-1$。

**若三列的 $\eta_i$ 不全相同**，使用原插值。对 $r=(r_i),s=(s_i)$ 表示的两行着色给常数权重

$$
 w_{r,s}=
 \frac{\Delta_3(r)\Delta_3(s)\prod_i(s_i-r_i)}
 {\prod_i\left(\prod_{v\in A_i\setminus\{r_i\}}(r_i-v)\right)
         \left(\prod_{u\in B_i\setminus\{s_i\}}(s_i-u)\right)}. \tag{3}
$$

不合行、列要求的赋值自动得零。记其加权和为 $Q$。为单独检验，下面写出非恒定项的完整展开。对 $(i,j,l)$ 循环取 $(1,2,3)$，令

$$
 B_i'=\sum_r\eta_r-3\eta_i,\qquad
 L_i(a,c)=2a_ja_l-a_i(a_j+a_l)+2c_i-c_j-c_l .
$$

则

$$
 Q-Q(0)=
 \sum_i B_i'(X_i^2+X_jX_l)
 +\sum_i (L_i(a,c)-L_i(b,d))X_i . \tag{4}
$$

验证时对第 $i$ 列放两组四项向量

$$
 u=(0,-1,X_i-a_i,a_iX_i-c_i),\qquad
 v=(0,-1,X_i-b_i,b_iX_i-d_i).
$$

$u_m$ 是在 $A_i$ 上对 $t^m(X_i-t)$ 作三元拉格朗日最高系数求和的结果，$v$ 同理。在 (3) 展开两行的行列式，再把列因子 $s_i-r_i$ 分成两项，得到

$$
 Q=\sum_{\pi,\sigma}\operatorname{sgn}\pi\,\operatorname{sgn}\sigma
       \prod_i (u_{\pi_i}v_{\sigma_i+1}-u_{\pi_i+1}v_{\sigma_i})_i ,
$$

其中 $\pi,\sigma$ 都把 $0,1,2$ 排在三列。逐项合并即为 (4)，附录程序另作符号展开。二次系数和为零，一次系数和也为零。常数、$X_i-X_j$、$(X_i^2+X_jX_l)-(X_j^2+X_iX_l)$ 均为 $\Delta_3$ 降幂后得到的项或其相反数。因此 $Q\in\mathcal H_3$。至少一个 $B_i'$ 非零，故 $Q$ 确为二次。

这一步也适用于任意使三列 $\eta_i$ 不全相同的互异编码。如果需要与其他非零证书共用色名，可用独立真色变量后选一组共同有理数专化，使要求非零的有限个多项式和真色差全都非零。

## 4　K₂,₃ 的三列差相同，改用常数权重

现在三列在每个真色上的出现次数之差分别相同。于是

$$
 A_i=U\sqcup C_i,\qquad B_i=V\sqcup C_i,\qquad
 |U|=|V|=h,\qquad |C_i|=3-h. \tag{5}
$$

这里 $U,V$ 分别固定，是两行各自独有的颜色，两者不交，并且都与每个 $C_i$ 不交。$C_i$ 可随列变化。下面的四种构造对任意互异有理数编码都有效。

### h 为零

各列同表，直接用第 2 节。

### h 为一

设 $U=\{u\}, V=\{v\}$。若三列的 $C_i$ 都为同一个 $\{p,q\}$，选取三列的有序内色对

$$
 (u,p),\quad(p,q),\quad(q,v).
$$

任意排列列次序都给真实内解。三对的首一二次多项式 $\prod_{t\in\text{该对}}(X-t)$ 线性无关，在 $p,q$ 取值先后分离第三个和第一个，剩下第二个。对三列次序带符号求和即三多项式的取值行列式，是 $\Delta_3$ 的非零常数倍，除掉该常数即可。

以下设 $|\bigcap C_i|\le1$。取 (1) 中的列

$$
 W_i(X_i)=\left(1,\ X_i-\sum C_i,\ \prod_{t\in C_i}(X_i-t)\right)^{\mathsf T}. \tag{6}
$$

设 $D=\det(W_1,W_2,W_3)$。我们在三个三元集合 $A_i=C_i\cup\{u\}$ 的积上做消元。每个变量次数至多二，故只要证明 $D$ 的格上值是若干 $A_f$ 的格上值的有理线性组合，就得到了多项式本身的等式。

称格 $y$ 的命中数为 $m=|\{i:y_i\in C_i\}|$。欲对每个 $D(y)\ne0$ 的格单独实现只在该格取一的函数。某份真实解若在格上仅这一处非零，除以其值即可。若还在已实现的格上非零，先减掉那些格的贡献。下文所谓列用一个色对，暂时只给两色集合，必须通过下述分行检查才能成为真实解。

**分行检查。** 各列选两个不同颜色，每色最多出现两次时，按第 2 节作列与真色之间的二部图，最大度二，可分成两个匹配。若只用 $u,v$ 中一个且只用一次，整体交换两个匹配就能让它在指定行。若 $u,v$ 同时在同一列，它们在不同匹配，也可整体交换至指定行。若分处不同列则在下面单独给出分行。

**命中一次。** 设仅命中第 $i$ 列，另两列用各自的 $C_j,C_l$。

* 若 $C_i\setminus\{y_i\}=\{r\}$ 且 $r$ 不属于三列交集，在第 $i$ 列用 $\{u,r\}$。各色最多出现两次，按分行检查可行。在 $A$ 格上每列都只剩目标值可用，所以单格实现。
* 若 $r$ 属于三列交集，交集只有它。第 $i$ 列改用 $\{u,v\}$。该列在 $A_i$ 里可用 $y_i$ 或 $r$。第二个格已经由上一种情形单独实现，因为 $C_i\setminus\{r\}$ 中的元素不在三列交集内。减掉它即可。

**没有命中。** 此时 $y=(u,u,u)$。三列交集为空时，各列用整个 $C_i$ 就能单独实现。交集为 $\{p\}$ 时，任选一列 $i$，在这里用 $\{v,r\}$，其中 $C_i=\{p,r\}$，其他列用各自的 $C_j,C_l$。所有颜色最多出现两次，$v$ 只用一次。仅有的额外格在第 $i$ 列取 $p$，刚已实现。

**命中两次。** 设命中 $i,j$，余下一列为 $l$。写 $C_i\setminus\{y_i\}=\{r\}$，$C_j\setminus\{y_j\}=\{s\}$。若 $r=s$，则 (6) 在第 $i,j$ 列的取值都为 $(1,-r,0)^\mathsf T$，$D(y)=0$。故仅需考虑 $r\ne s$。

按行序用 $(u,r)$ 和 $(s,v)$ 填 $i,j$ 两列。第 $l$ 列使用 $C_l$ 的两色，第一行避开 $s$，第二行避开 $r$。$r\ne s$ 保证可排。此时 $i,l$ 在格上只允许目标值，$j$ 还允许 $u$，多出的格只命中一次，已经实现。

**命中三次。** (6) 各列最后一项全为零，故无需处理。

这样通过格上插值的唯一性，$D$ 本身就在真实 $A_f$ 的常数张成内。这里 $v$ 在 $A$ 格以外，不能把这个格直接当作 (2) 的整列色域。上述消元同时处理了它造成的额外非零格。

### h 为二

设 $C_i=\{t_i\}$，令 $Z_i=X_i-t_i$。要实现 (1) 的三列 $(1,Z_i,X_i Z_i)^\mathsf T$。取不同列 $i,j$，第三列为 $l$。任选 $a\in U,b\in V$，两集合内剩余元素记 $a',b'$。下表分别列出两份真实解，括号内按两行顺序。

| 解 | 第 $i$ 列 | 第 $j$ 列 | 第 $l$ 列 |
| --- | --- | --- | --- |
| $f$ | $(a,t_i)$ | $(t_j,b)$ | $(a',b')$ |
| $g$ | $(t_i,b)$ | $(a,t_j)$ | $(a',b')$ |

即使 $t_i=t_j$，这两份解也都满足行、列互异。相减给

$$
 A_f-A_g=(a-b)(X_i-X_j)Z_iZ_j(X_l-a')(X_l-b').
$$

除去非零常数 $a-b$，分别对 $a',b'$ 的两种取值作差。最后两个一次因子的二次差变成非零常数，所以 $(X_i-X_j)Z_iZ_j$ 属于常数张成。三对循环求和并调整符号，正好得到目标行列式。

### h 为三

两行使用不相交的三色 $U=\{a,b,c\}$ 和 $V=\{d,e,f\}$。任选两行的配对，再作列排列，都是合法内部解。只须证明总能配出三个线性无关的首一二次多项式，随后作列排列的带符号和，就能像 $h=1$ 的第一种情形那样得到 $\Delta_3$。

以 $D(d,e,f)$ 表示三对 $(a,d),(b,e),(c,f)$ 分别取行向量 $(1,\text{两色之和},\text{两色之积})$ 的行列式。它与三个二次式的系数行列式只差固定符号。直接相减有

$$
 D(d,e,f)-D(e,d,f)=
 -(d-e)\left(2ab-(a+b)(c+f)+2cf\right).
$$

若全部配对的行列式都为零，则在三种不同的 $f\in V$ 上，右侧括号作为 $f$ 的一次式均为零。故 $2c=a+b$ 且 $2ab=(a+b)c$，推出 $(a-b)^2=0$，矛盾。

四种情形都得到常数权重，最高次为 $\Delta_3$。这也完成开头任意六表的手证。

## 5　同一列多个口和均匀平行边

上面的每列同表结论有一个多重图推广。先给出只使用取值的通用步骤。

### 5.1　同一顶点的口一起插值

设第 $i$ 个口点有 $r_i\ge1$ 个口，记其编号集合为 $I_i$，各口点合计 $k$ 个口。该点上的所有 $k-r_i$ 条内边同用 $k$ 元表 $C_i$。其余内点此处没有额外假设。固定各口的全局次序，令

$$
 B(X)=\prod_i\prod_{\substack{p<q\\p,q\in I_i}}(X_q-X_p),
 \qquad
 A_f(X)=\prod_i\prod_{p\in I_i}\prod_{a\in R_i(f)}(X_p-a),
$$

其中 $R_i(f)$ 是真实内部解 $f$ 在该点使用的颜色集。$B$ 就是主线的 `clashes`，只要求同一内点的口互异。

设 $D$ 在同一口点的变量内交替，每个变量次数至多 $k-1$。在每个格 $y\in\prod_i C_i^{I_i}$ 上，只要 $D(y)\ne0$，就有真实内解 $f$ 避开 $y$。那么存在常数 $w_f$ 使

$$D=B\sum_f w_f A_f. \tag{7}$$

证明时，把每个非零格按同点的口置换分组。令本组在点 $i$ 的口色集为 $Y_i$。同点口必互异，故 $|Y_i|=r_i$。选代表格的一份可行 $f$，即有 $R_i(f)=C_i\setminus Y_i$。于是 $BA_f$ 在整个格上恰在本组非零。同组内 $D$ 和 $BA_f$ 的变号一致，因此比值为常数。按组求和就得到相同取值。$BA_f$ 在每个口上的次数为 $(r_i-1)+(k-r_i)=k-1$，逐变量插值的唯一性给出 (7)。

**全同表的任意内岸。** 若所有内边同用 $C$，并有一份普通 $k$ 边染色使 $k$ 个口全异，那么 (7) 可取 $D=\Delta_k$。对于 $C$ 中的任意全异格，只要整体重命名普通行就能实现。此处甚至无需二部性。

### 5.2　各列可用不同的表

设 $q\ge2$，有 $q$ 个列点，$q-1$ 个行点。第 $i$ 列到每个行点都恰有 $m_i$ 条平行边，其中 $m_i\ge1$，满足

$$\sum_i m_i=k,\qquad r_i=k-(q-1)m_i\ge 0.$$

该列接 $r_i$ 个口，合计为 $k$ 个。若某列没有口，规定它的 $Y_i=\varnothing$，第 5.1 节对其余口点使用。每列内部都用自己的 $C_i$。取第 2 节的行列式，在同列的每个口都用该列的 $U_i$。它自动在同列内交替。

若此行列式在格 $y$ 非零，记 $Y_i$ 为本列口色集。列剩表 $R_i=C_i\setminus Y_i$ 的大小恰好为 $(q-1)m_i$。没有色同时属于所有 $q$ 个 $R_i$，否则这个真色会让全部 $k$ 个口的系数多项式同时为零。每个颜色在各列剩表中因而出现至多 $q-1$ 次。

把列与剩表颜色相连。将第 $i$ 个列点的邻边任意分成 $m_i$ 份，每份 $q-1$ 条，每份给单独一个副本。副本与颜色的二部图最大度为 $q-1$，可拆成 $q-1$ 个匹配。每个匹配在每个副本处恰用一条边。以匹配编号作行号，合并副本后便得到每行从第 $i$ 列恰取 $m_i$ 项，行内各色不同，原列内颜色也不同。把这些项给到原来各条有身份的平行边，即得真实内解。

因此 (7) 适用，给出常数权重，最高次为 $\Delta_k$。当所有 $m_i=1$ 时退回第 2 节。本证明在每列到各行的重数不相同时没有给出分配方法。

## 6　怎样用于拼接，哪里仍未证明

设另一岸对同样 $k$ 个口给出了非零的 $\mathcal H_k$ 多项式，且在口色取值不为零时能读回同一份真实内解。两岸均用同一真色编码，可在有限个非零条件下共同专化。另一岸多项式的最高非零齐次部分也在 $\mathcal H_k$。

* 当本岸最高次为 $\Delta_k$，由[整除分支](LECC_U3_DIFF_PRODUCT_GENERAL.md#lean)或[主线平方和](LECC_BOUNDARY_GRID.md#grid)，两岸最高齐次部分的乘积在每个变量按 $k$ 截断时仍非零。
* 在第 3 节的 $K_{2,3}$ 二次情形，用[三变量乘积](LECC_U3_DIFF_PRODUCT.md)即可。这里也可直接核对剩余的低维乘法。次数和小于三时普通乘法不被截断。一因子为 $\Delta_3$ 时用前条。剩余次数对仅 $(1,2),(2,2)$，前者由[线性分支](LECC_U3_DIFF_PRODUCT_GENERAL.md)直接给出。后者把两因子分别写成 $\sum_i b_i(X_i^2+X_jX_l)$ 和 $\sum_i c_i(X_i^2+X_jX_l)$，各自系数和为零。若截断积消失，则对 $i\ne j$ 看 $X_i^2X_j^2$ 的项，得 $b_ic_j+b_jc_i+b_lc_l=0$，其中 $l$ 为余下的指标。用两组系数和为零可写为 $2b_lc_l-b_ic_i-b_jc_j=0$。再看 $X_i^2X_jX_l$ 的项，得 $2b_ic_i+b_jc_l+b_lc_j=0$，即 $3b_ic_i-b_jc_j-b_lc_l=0$。故所有 $b_ic_i=0$。两组非零且各自和为零时，每组支撑至少二，无法在三个指标中不交。

于是两岸多项式的乘积有一个最高次非零系数且每个变量指数小于 $k$。由组合零点定理，对随后给出的任意 $k$ 张 $k$ 元割边表，有一组共同赋值能同时读回两岸的真实解。图上拼接的 Lean 入口见 [glueCut 和 glueScores](LECC_BOUNDARY_PRODUCT.lean)。该入口需要给定最高次系数，本文构造权重和验证最高次的部分为手证。

**限制。** 单有二部图的列表边染色结论，能解决满长内表上的某一份内部染色。固定口色后两侧端点的剩余度数与可用表长不同，Galvin 定理和最大端点度数列表界不能直接保证所需的同时延拓。这里未证明所有二部内岸存在上述权重，未证明任意其他岸都有非零证书，也没有由此证明三正则图或一般静态 LECC。

## 7　查新和复算

本轮查 [arXiv 美式拼法](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20coloring%22)、[英式拼法](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20colouring%22)、[Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20coloring)和[英式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20colouring)（修订 4732），兼查 bipartite、multigraph、precoloring / precolouring、$K_{2,3}$、Alon–Tarsi、Vandermonde、matching signs 和相关代码。arXiv 两种拼法和多项式交叉检索可读，二部专题组合查询部分超时或返回 429。Crossref 若干专题请求也返回 429。

核对 [Galvin 定理的出版信息](https://doi.org/10.1006/jctb.1995.1011)、[Galvin 与局部表长的 Lean 源码](https://github.com/jtraverso/galvin-dinitz/blob/main/GalvinMultigraph/Local/Main.lean)、[Yokoi 的局部条件和二部证明](https://arxiv.org/html/1707.05417)、[预染延拓的图类限制](https://arxiv.org/abs/1709.04027)、[Dvořák 的 Alon–Tarsi 方法](https://arxiv.org/abs/2301.06571)、[Mathlib Hall 源码](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/Combinatorics/Hall/Basic.lean)以及 Goldbach 分仓[条件归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/SubcubicExactConditionalEliminator.lean)、[离线接口](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean)、[单空移动](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OneHoleTransfer.lean)。前述条件归约仍需列表前提。未在所读资料中找到上述权重结论或一般静态证明。检索不穷尽。

[复算程序](LECC_U3_DIFF_K23.py)用 Python 3.11.1 和 SymPy 1.14.0，在整数多项式环核对 (4) 及两条交换恒等式。另以固定互异数值对 $h=1$ 的八种共色对形状、$h=2$ 的三种相等模式和 $h=3$ 的一种情形，逐一生成所有真实 $A_f$ 的 27 维系数向量，检查有理数秩和目标在常数张成中。这些定值测试只检验实例，任意色名的结论依赖前述手证。未重新穷举旧稿的六表空间。

~~~sh
python -m pip install sympy==1.14.0
python -I -X utf8 LECC_U3_DIFF_K23.py
~~~

### 核验输出

~~~text
Two-hub contraction identity over Z: passed
Private-colour swap identities over Z: passed
h=1, C=((0, 1), (0, 1), (0, 1)), live=18, scalar span rank=11, target in span
h=1, C=((0, 1), (0, 1), (0, 2)), live=34, scalar span rank=16, target in span
h=1, C=((0, 1), (0, 1), (2, 3)), live=70, scalar span rank=19, target in span
h=1, C=((0, 1), (0, 2), (0, 3)), live=42, scalar span rank=16, target in span
h=1, C=((0, 1), (0, 2), (1, 2)), live=50, scalar span rank=19, target in span
h=1, C=((0, 1), (0, 2), (1, 3)), live=64, scalar span rank=19, target in span
h=1, C=((0, 1), (0, 2), (3, 4)), live=86, scalar span rank=19, target in span
h=1, C=((0, 1), (2, 3), (4, 5)), live=116, scalar span rank=19, target in span
h=2, C=((0,), (0,), (0,)), live=24, scalar span rank=16, target in span
h=2, C=((0,), (0,), (1,)), live=40, scalar span rank=20, target in span
h=2, C=((0,), (1,), (2,)), live=48, scalar span rank=20, target in span
h=3, C=((), (), ()), live=36, scalar span rank=19, target in span
All checks passed.
~~~

### LECC_U3_DIFF_K23.py

~~~python
"""Check identities and a few concrete scalar-weight spaces for K_{2,3}.

Run with Python 3.10+ and SymPy. The proof in the companion report does not
depend on finite enumeration. Here only the h=1 pattern representatives and
a few additional assignments receive direct exact column-space checks.
"""

from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod

import sympy as sp
from sympy.polys.matrices import DomainMatrix


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def signed(r):
    return (-1) ** sum(i > j for n, i in enumerate(r) for j in r[n + 1 :])


def matrix(x, a, b, c, d):
    u = [0, -1, x - a, a * x - c]
    v = [0, -1, x - b, b * x - d]
    return [[u[i] * v[j + 1] - u[i + 1] * v[j] for j in range(3)] for i in range(3)]


def identities():
    X = sp.symbols("x:3")
    a, b = sp.symbols("a:3"), sp.symbols("b:3")
    c, d = sp.symbols("c:3"), sp.symbols("d:3")
    m = [matrix(*r) for r in zip(X, a, b, c, d)]
    pm = [(r, signed(r)) for r in permutations(range(3))]
    q = sp.Poly(
        sum(p * z * prod(m[i][f[i]][g[i]] for i in range(3)) for f, p in pm for g, z in pm),
        *X,
    )
    test = 0
    for i in range(3):
        j, l = (i + 1) % 3, (i + 2) % 3
        quad = sum(a) - sum(b) - 3 * (a[i] - b[i])

        def part(r, t, i=i, j=j, l=l):
            return 2 * r[j] * r[l] - r[i] * (r[j] + r[l]) + 2 * t[i] - t[j] - t[l]

        lin = part(a, c) - part(b, d)
        test += quad * (X[i] ** 2 + X[j] * X[l]) + lin * X[i]
    check(sp.Poly(test, *X) + q.coeff_monomial(1) == q, "all nonconstant coefficients")
    print("Two-hub contraction identity over Z: passed")
    x, y, u, v = sp.symbols("x y u v")
    check(
        sp.expand((x - u) * (y - v) - (x - v) * (y - u) - (u - v) * (x - y)) == 0,
        "h=2 swap",
    )
    i, j, l = a
    r, s, t = b

    def det(w):
        return sp.Matrix([[1, p + q, p * q] for p, q in zip(a, w)]).det()

    check(
        sp.expand(
            det((r, s, t))
            - det((s, r, t))
            + (r - s) * (2 * i * j - (i + j) * (l + t) + 2 * l * t)
        )
        == 0,
        "h=3 swap",
    )
    print("Private-colour swap identities over Z: passed")


def pair_shapes():
    """Up to permutation of three columns and of at most six common colours."""
    done = set()
    for c in combinations_with_replacement(combinations(range(6), 2), 3):
        n = len(set(sum(c, ())))
        if set(sum(c, ())) != set(range(n)):
            continue
        if any(
            tuple(sorted(tuple(sorted(p[i] for i in v)) for v in c)) in done
            for p in permutations(range(n))
        ):
            continue
        done.add(c)
    return sorted(done)


def proper(a, b):
    for r in product(*a):
        if len(set(r)) != 3:
            continue
        for s in product(*b):
            if len(set(s)) == 3 and all(x != y for x, y in zip(r, s)):
                yield r, s


def values(c, h):
    common = set.intersection(*map(set, c))
    if h == 1 and len(common) < 2:
        return [(sum(v), prod(v)) for v in c]
    if h == 2:
        return [(v[0], 0) for v in c]
    return [(0, 0)] * 3


def rank(mat):
    return DomainMatrix.from_list_sympy(len(mat), 27, mat).rank()


def concrete(c, h):
    z = [1, 3, 7, 17, 53, 67, 89, 113, 157, 173, 229, 257]
    cols = [tuple(z[i] for i in v) for v in c]
    a = [v + tuple(z[6 : 6 + h]) for v in cols]
    b = [v + tuple(z[9 : 9 + h]) for v in cols]
    exps = list(product(range(3), repeat=3))
    rows = []
    for r, s in proper(a, b):
        f = [[x * y, -x - y, 1] for x, y in zip(r, s)]
        rows.append([prod(q[j] for q, j in zip(f, e)) for e in exps])
    shifts = values(cols, h)
    t = [[[1, 0, 0], [-u, 1, 0], [v, -u, 1]] for u, v in shifts]
    target = [
        sum(
            signed(p) * prod(t[i][p[i]][e[i]] for i in range(3)) for p in permutations(range(3))
        )
        for e in exps
    ]
    r = rank(rows)
    check(any(target) and rank(rows + [target]) == r, (c, h, r))
    print(f"h={h}, C={c}, live={len(rows)}, scalar span rank={r}, target in span")


if __name__ == "__main__":
    identities()
    shapes = pair_shapes()
    check(len(shapes) == 8, "h=1 shape count")
    for v in shapes:
        concrete(v, 1)
    for v in [(0, 0, 0), (0, 0, 1), (0, 1, 2)]:
        concrete(tuple((i,) for i in v), 2)
    concrete(((), (), ()), 3)
    print("All checks passed.")
~~~

<a id="lean"></a>
## 8　三种口色规则的 Lean 核验

[新增 Lean 文件](LECC_U3_DIFF_K23.lean)与[严格缩星稿 §5](LECC_U3_DIFF_SEPARABLE.md)配套。在三个口上，令 $H(y)$ 表示存在一份真实内解，满足内部列表、内部相邻、口与内边冲突及同点口互异的全部约束。`PortRule H` 表示下列三种充分条件至少有一种成立，真色名为任意自然数。

* 每组三个互异的口色都可行。
* 各口给定两个忽略色 $u_i,v_i$，允许重复。只要某个位置的口色不在这两个色中，便可行。
* 各口给定一个忽略色 $d_i$。只要有两个未忽略位置的口色不同，便可行。

`translated` 展开 (1) 的三列 $(1,X_i-a_i,X_i^2-a_iX_i+b_i)^\mathsf T$。三种情形分别取 $(a,b)=(0,0)$、$(u+v,uv)$ 和 $(d,0)$，其中真色先用同一数值编码。第二种情形若全被忽略，最后一行全为零。第三种情形若未忽略位置都取同一颜色，最后一行是第二行的倍数。`portCertificate` 给出满足 `Reads` 和 `Leading` 的多项式。`glueFromPortRule` 把一岸的这条规则与另一岸已有的三口多项式合用。`glueFromBothRules` 允许两岸分别使用任一条规则，直接得到任意三张每张至少三项的割边表上的整图正常列表解。

这部分只从已给定的三类延拓条件出发。没有在 Lean 中证明每份 $K_{2,3}$ 赋表都落入这些条件，也没有把第 3、4 节的常数张成或一般 $k$ 的匹配分配做成形式证明。三类条件在任意六表上的旧有限覆盖见[缩星稿](LECC_STAR_PORTS.md#k23)。

实测在新建的空编译输出目录中用 Lean 4.35.0 和同版 mathlib 按下列顺序编译项目源文件，输出目录加入 `LEAN_PATH`，每个依赖用 `lean -DwarningAsError=true -o <输出目录>/<模块名>.olean <模块名>.lean`，最后一份直接运行 `lean -DwarningAsError=true LECC_U3_DIFF_K23.lean`。

~~~text
GeneralListEdgeColoringSpec
LECC_BOUNDARY_GRID
LECC_BOUNDARY_LOWER
LECC_BOUNDARY_DELTA
LECC_BOUNDARY_STAR
LECC_BOUNDARY_PRODUCT
LECC_BOUNDARY_THREE
LECC_U3_DIFF_K23
~~~

七个依赖文件共 31 条公理报告。新增文件 11 条，全部只依赖标准三项。以下附新增文件的完整输出和源码，七个已有依赖均在本目录。

### Lean 公理报告

~~~text
'LECC.Boundary.Three.translated_leading' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.Boundary.Three.evalTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.Boundary.Three.evalTranslated' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.Boundary.Three.evalPairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.Boundary.Three.evalDistinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.Boundary.Three.boxHit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.Boundary.Three.twoHit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.Boundary.Three.PortRule.translate' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.Boundary.Three.portCertificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.Boundary.Three.glueFromPortRule' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.Boundary.Three.glueFromBothRules' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

### LECC_U3_DIFF_K23.lean

~~~lean
import LECC_BOUNDARY_THREE

/-!
# Three-port rules as explicit certificates for gluing

The predicates below concern actual simultaneous extensions at the
three old vertices. No list for the three eventual cut edges occurs in
the construction of the polynomial on this side.
-/

noncomputable section
namespace LECC.Boundary.Three
open Finsupp MvPolynomial Finset LECC.General
open scoped Classical

/-- The determinant with i-th column (1, xᵢ − aᵢ, xᵢ² − aᵢ xᵢ + bᵢ). -/
def translated (a b : Ix → ℚ) : P :=
  det 1 + (quad (a 1 - a 2) (a 2 - a 0) +
    lin (a 0 * (a 2 - a 1) + b 1 - b 2) (a 1 * (a 0 - a 2) + b 2 - b 0) +
    scalar (a 0 * (b 2 - b 1) + a 1 * (b 0 - b 2) + a 2 * (b 1 - b 0)))

theorem translated_leading (a b : Ix → ℚ) : Leading (translated a b) := by
  unfold translated
  refine ⟨.cube 1 one_ne_zero, _, rfl, .inr ?_⟩
  apply Nat.lt_succ_of_le
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    exact max_le (quad_bound _ _) ((lin_bound _ _).trans (by decide))
  · exact (scalar_bound _).trans (by decide)

theorem evalTerm (x : Ix → ℚ) (i j k : ℕ) (s : ℚ) :
    eval x (term i j k s) = s * x 0 ^ i * x 1 ^ j * x 2 ^ k := by
  unfold term idx
  rw [monomial_add_single, monomial_add_single, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, eval_X, eval_C]

theorem evalTranslated (a b x : Ix → ℚ) :
    eval x (translated a b) =
      (x 0 ^ 2 - a 0 * x 0 + b 0) * ((x 2 - a 2) - (x 1 - a 1)) +
      (x 1 ^ 2 - a 1 * x 1 + b 1) * ((x 0 - a 0) - (x 2 - a 2)) +
      (x 2 ^ 2 - a 2 * x 2 + b 2) * ((x 1 - a 1) - (x 0 - a 0)) := by
  simp only [translated, det, quad, lin, scalar, map_add, evalTerm]
  ring

theorem evalPairs (d x : Ix → ℚ) :
    eval x (translated d 0) =
      (x 1 - d 1) * (x 2 - d 2) * (x 2 - x 1) +
      (x 2 - d 2) * (x 0 - d 0) * (x 0 - x 2) +
      (x 0 - d 0) * (x 1 - d 1) * (x 1 - x 0) := by
  simp only [evalTranslated, Pi.zero_apply]
  ring

theorem evalDistinct (x : Ix → ℚ) :
    eval x (translated 0 0) =
      (x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1) := by
  simp only [evalPairs, Pi.zero_apply]
  ring

/-- Three alternatives for a relation of actual admissible triples.
In the second alternative either ignored name can be repeated when needed. -/
inductive PortRule (H : (Ix → ℕ) → Prop) : Prop where
  | distinct (ok : ∀ y, y 0 ≠ y 1 → y 0 ≠ y 2 → y 1 ≠ y 2 → H y)
  | one (u v : Ix → ℕ) (ok : ∀ y, (∃ i, y i ≠ u i ∧ y i ≠ v i) → H y)
  | two (d : Ix → ℕ) (ok : ∀ y, (∃ i j, y i ≠ d i ∧ y j ≠ d j ∧ y i ≠ y j) → H y)

theorem boxHit (u v y : Ix → ℕ) (z : ℕ → ℚ)
    (nz : eval (z ∘ y) (translated (fun i => z (u i) + z (v i))
      (fun i => z (u i) * z (v i))) ≠ 0) :
    ∃ i, y i ≠ u i ∧ y i ≠ v i := by
  by_contra bad
  have root (i : Ix) : z (y i) ^ 2 - (z (u i) + z (v i)) * z (y i) +
      z (u i) * z (v i) = 0 := by
    by_cases hu : y i = u i
    · rw [hu]
      ring
    have hv : y i = v i := by
      by_contra hv
      exact bad ⟨i, hu, hv⟩
    rw [hv]
    ring
  apply nz
  simp only [evalTranslated, Function.comp_apply, root, zero_mul, zero_add]

theorem twoHit (d y : Ix → ℕ) (z : ℕ → ℚ)
    (nz : eval (z ∘ y) (translated (z ∘ d) 0) ≠ 0) :
    ∃ i j, y i ≠ d i ∧ y j ≠ d j ∧ y i ≠ y j := by
  by_contra bad
  have van (i j : Ix) :
      (z (y i) - z (d i)) * (z (y j) - z (d j)) * (z (y j) - z (y i)) = 0 := by
    by_cases hi : y i = d i
    · simp [hi]
    by_cases hj : y j = d j
    · simp [hj]
    have eq : y i = y j := by
      by_contra eq
      exact bad ⟨i, j, hi, hj, eq⟩
    simp [eq]
  apply nz
  simp only [evalPairs, Function.comp_apply, van, zero_add]

theorem PortRule.translate {H : (Ix → ℕ) → Prop} (r : PortRule H) (z : ℕ → ℚ) :
    ∃ a b : Ix → ℚ, ∀ y, eval (z ∘ y) (translated a b) ≠ 0 → H y := by
  cases r with
  | distinct ok =>
    refine ⟨0, 0, ?_⟩
    intro y nz
    rw [evalDistinct] at nz
    apply ok
    · intro he
      exact nz (by simp [he])
    · intro he
      exact nz (by simp [he])
    · intro he
      exact nz (by simp [he])
  | one u v ok =>
    exact ⟨(fun i => z (u i) + z (v i)), (fun i => z (u i) * z (v i)),
      fun y nz => ok y (boxHit u v y z nz)⟩
  | two d ok =>
    exact ⟨z ∘ d, 0, fun y nz => ok y (twoHit d y z nz)⟩

variable {V W E F : Type} (g : E → Sym2 V) (b : Ix → V) (L : E → Finset ℕ)
  (h : F → Sym2 W) (d : Ix → W) (M : F → Finset ℕ)

theorem portCertificate (z : ℕ → ℚ)
    (rule : PortRule (fun y => ∃ f, Side g b L y f)) :
    ∃ R, Reads g b L z R ∧ Leading R := by
  obtain ⟨a, c, side⟩ := rule.translate z
  exact ⟨translated a c, side, translated_leading a c⟩

theorem glueFromPortRule {z : ℕ → ℚ} (hz : Function.Injective z)
    (rule : PortRule (fun y => ∃ f, Side g b L y f))
    {S : P} (c : Reads h d M z S) (s : Leading S)
    (T : Ix → Finset ℕ) (sz : ∀ i, 3 ≤ (T i).card) :
    ∃ f, Proper (sewn g b h d) f ∧ ∀ e, f e ∈ Sum.elim (Sum.elim L M) T e := by
  obtain ⟨R, a, r⟩ := portCertificate g b L z rule
  exact glueThree g b L h d M hz a c r s T sz

theorem glueFromBothRules
    (rule : PortRule (fun y => ∃ f, Side g b L y f))
    (other : PortRule (fun y => ∃ f, Side h d M y f))
    (T : Ix → Finset ℕ) (sz : ∀ i, 3 ≤ (T i).card) :
    ∃ f, Proper (sewn g b h d) f ∧ ∀ e, f e ∈ Sum.elim (Sum.elim L M) T e := by
  have hz : Function.Injective (fun n : ℕ => (n : ℚ)) := Nat.cast_injective
  obtain ⟨S, c, s⟩ := portCertificate h d M (fun n : ℕ => (n : ℚ)) other
  exact glueFromPortRule g b L h d M hz rule c s T sz

#print axioms translated_leading
#print axioms evalTerm
#print axioms evalTranslated
#print axioms evalPairs
#print axioms evalDistinct
#print axioms boxHit
#print axioms twoHit
#print axioms PortRule.translate
#print axioms portCertificate
#print axioms glueFromPortRule
#print axioms glueFromBothRules
end LECC.Boundary.Three
end
~~~
