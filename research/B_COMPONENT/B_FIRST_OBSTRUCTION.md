# B 组｜第一类障碍的整图反向构造与核验

2026-12-25。承接 [A 组的存在性归约](../A53/P0_FIRST_OBSTRUCTION.md)。内部证明稿 V1，计算为同一作者自查，无独立审查。未找到第一类障碍，未解决三正则 LECC。§6.3 排除删根端点后二部的真实母图。§6.5 给出保持普通三边可染时的严格缩图条件。§6.6 证明一种真实接口若能实现，就可直接拼成完整坏图，并给出骨架、配表和普通三边染色。尚无实现该接口的真实图。

## 1　要构造的对象

有限连通无自环三正则多重图 \(H\) 有普通三边分解，指定根 \(r=uv\)，令 \(X=H-r\)。平行边独立编号。\(X\) 的每条边各给恰三个不同的全局色。给定 \(x\ne y\)，每份正常列表染色都要在两端同时用到 \(x\)，且至少一端用到 \(y\)。无解也满足。以下把前半句单独称为两端强制。它本身就足以作构造目标，因为一端强制已可经 A 稿 §4 的四副本获得真实第一类障碍，无解时原图直接可用。

在线　一次使用全部静态列表及色的相等关系，不能推出在线策略。  
核定向　只在 §6 明确二部的图上使用稳定匹配核，未假定非二部母图的线图有核完美定向。  
DP　相邻边的相同色名必须代表同一个变量，沿偶圈也须如此。

## 2　把三种逃逸合成一次精确检验

用独立不定元 \(z_c\) 表示全局颜色，给每条边一个变量 \(t_e\)。设 \(P_H\) 是所有顶点关联边按固定次序的范德蒙德积之积。内边取
\[
 q_e(T)=\prod_{c\in L(e)}(T-z_c).
\]
根边单独取
\[
 q_r(T)=(T-z_x)^2(T-z_y).
\]

**等价式。** 第一类障碍成立，当且仅当 \(P_H\) 逐变量模 \(q_e(t_e)\) 的联合余式为零。根上的重数只用作检验，没有把重复项称为合法三列表。

**证明。** 在 \(\mathbb Q(z_c)\) 上先对内部各边插值，各坐标的三个根互异。固定内部网格点，若内部冲突，则整式为零。若是正常染色，余下的多项式是非零常数乘
\[
 \prod_{c\in F_u}(T-z_c)\prod_{c\in F_v}(T-z_c).
\]
因每端不重复，该式被 \(q_r\) 整除恰是两个端点都用到 \(x\)，至少一个用到 \(y\)。内边插值是同构，故对所有网格点成立等价于联合余式为零。没有在重复根上插值。证毕。

**一阶约束。** 令 \(m=|E(H)|\)，\(\mathbf b=2\mathbf1\)。写
\[
 D_{ij}=[t^{\mathbf b-\mathbf e_i+\mathbf e_j}]P_H.
\]
若存在障碍，则对每个色 \(c\)，
\[
 \sum_{j\ne r}D_{ij}\mathbf1_{c\in L(j)}
    +(2\mathbf1_{c=x}+\mathbf1_{c=y})D_{ir}=0 \qquad(i\in E(H)).
\]
理由是将 \(t_iP_H\) 约化后取 \(t^\mathbf b\) 系数。总次数只多一，只能有恰一个坐标从三次降到二次，系数是其三根之和。再比较色变量的一次项。这个检验使用同一套列表上的全部三种失败。单端强制或仅有两端强制时，不能直接插入 \(y\) 的一项。

## 3　两端强制带来的另两组方程

以下结论不需要指定 \(y\)。令 \(I=E(X)\)，\(b=2\mathbf1_I\)，每端 \(s\in\{u,v\}\) 的两条内边记作 \(a_s,d_s\)。取
\[
 F_s(t,Z)=P_X(t)(t_{a_s}-Z)(t_{d_s}-Z).
\]
两端强制等价于两份 \(F_s(t,z_x)\) 分别在原内边列表网格上恒零。固定同一色变量，允许它在两式有不同的系数。设
\[
 B^s_{ij}=[t^{b-e_i+e_j}]F_s(t,0)\quad(i,j\in I),\qquad
 B^s_{ir}=[t^{b-e_i}Z]F_s(t,Z).
\]
这里 \(e_i\) 表示坐标单位向量。把最后一列标成 \(r\)，它记录指定色身份，不是新增列表。
若 \([t^b]F_s(t,0)\ne0\)，直接排除。否则两端强制要求
\[
 w_c=(\mathbf1_{c\in L(j)})_{j\in I}\oplus\mathbf1_{c=x}
 \in K:=\ker B^u\cap\ker B^v
 \quad\text{对所有色 }c.
\]
确实，\(\deg P_X=2|I|-2\)，\(t_i F_s\) 比最高格只多一次。与 §2 的推导相比，还要计入本身带一次 \(Z\) 的项。二次 \(Z\) 项的边变量总次数不足。两端的 \(w_c\) 必须相同。最后一列和内边列的行和满足 \(3\sum_{j\in I}B^s_{ij}+B^s_{ir}=0\)，可用同时平移所有色及 \(Z\) 核对，前提为顶系数零。


### 3.1　两个图上自带的零向量

约定 \(s\) 是当前受检端，\(t\) 是对端。若 \(B^s\) 对应的顶系数为零，则它的核含下列两个向量。下列线性空间均在有理数域上取。

- \(p_s\) 在接 \(s\) 的两条内边取一，在标记位取一，其余为零。
- \(q_t\) 在接 \(t\) 的两条内边取一，在标记位取零，其余为零。

**证明 \(p_s\)。** 只给接 \(s\) 的两条内边使用首一模多项式 \(T^2(T-Z)\)，其余使用 \(T^3\)。计算 \(t_iF_s\) 的最高格系数。对任意一元多项式 \(f\) 有
\[
 [T^2]\big((T-Z)f(T)\bmod T^2(T-Z)\big)=[T]f(T).
\]
因为先将 \(f\) 除以 \(T^2\)，余项一次以下。对两条边分别应用，所得系数与 \(Z\) 无关。一次项恰是 \(B^s p_s\) 的第 \(i\) 项。这里直接使用首一除法，没有给真实边配重复色表。

**证明 \(q_t\)。** 记接 \(t\) 的两条内边变量为 \(C,D\)，调整一次整体符号写 \(F_s(t,0)=(D-C)R\)。在 \(R\) 中每个 \(C,D\) 的次数至多二，即使有边与根平行也成立。若行 \(i\) 不属于这两边，取 \(C^3D^2\) 和 \(C^2D^3\) 的两项系数在相加时抵消。若 \(i=C\)，对角项是零，非对角项只来自 \(DR\) 的 \(C^1D^3\) 项，等于 \(CR\) 的最高格系数。若 \(i=D\)，同理对应 \(-DR\)。

后两个最高格系数均为零。把每个内变量统一在 \(\{-1,0,1\}\) 上插值，最高格系数等于网格点值除以各坐标的 \(Q'\) 之积再求和，\(Q(T)=T^3-T\)。这由逐变量取二次系数及总次数至多 \(2|I|\) 得出。任何 \(R\ne0\) 的点，除 \(s,t\) 外各点三色全用，\(s\) 用 \(-1,1\)。每色出现的边端总数为偶，且母图阶数偶，故 \(t\) 的两个边端也必须各用 \(-1,1\) 一次。因此整个网格上 \(DR=-CR=(D-C)R/2\)，所求两系数均为顶系数的一半或其相反数。证毕。

于是对两端检验都有 \(h=p_s+q_t\in K\)，标记位是一，内边取该边与根的公共端点数，平行边计二。

## 4　一个不依赖图阶的选图条件

**命题。** 若存在两端强制，则 \(\dim K\ge5\)。若只在指定端 \(s\) 强制，也必有 \(\dim\ker B^s\ge5\)。这里的维数在有理数域计算。该结论针对由图决定的空间，不给出调色板下界五。

### 4.1　直接逃逸与四张表

若有一组颜色 \(J\) 在每张表上恰好出现一次，就能让某端避开 \(x\)。固定普通三边分解 \(M_0,M_1,M_2\)，根在 \(M_0\)。若 \(x\in J\)，用 \(J\) 内唯一允许色染 \(M_0-r\)，余下偶圈用各表的两个组外色。若 \(x\notin J\)，改用 \(J\) 染 \(M_1\)，余下是偶圈和一条连接 \(u,v\) 的路径，路径从 \(u\) 开始避开 \(x\) 贪心即可。平行二圈删根后只剩一条边也成立。偶圈二列表可染，因为全同表时可交替，否则从相邻异表中的第一条取第二条没有的颜色，沿反向贪心闭合。

把内边列表写成行，颜色写成列，得到零一矩阵 \(T\)。可以只在任一行基上找上述 \(J\)，因为每行和都是三，其他行表示为基行线性组合时系数和为一。实用色必在某张基表上出现。

至多三张表总可恰好命中。有公共色就用它。没有公共色而有一色在两表出现，若第三表有私色，取此二色即可。若没有这样的选择，三张表要么两两不交，要么每张表中每个颜色都恰出现两次。后者的总出现次数九为奇数，不可能。更细地，只有一对相交时第三表全私有，恰有两对相交时两个度一的表都存在私色。三对都相交时任何私色均可与另两表的交色配对。


### 4.2　行秩四的分类

反设相关空间 \(W\) 维数至多四。两端检验取 \(W=K\)，单端检验取 \(W=\ker B^s\)。§4.1 的构造可以指定从 \(s\) 一端避开 \(x\)，故 \(T\) 的行秩至少四。由于每个带标记列都在 \(W\)，秩正好四，带标记列张成整个 \(W\)，删除标记位的投影在 \(W\) 上单射。于是 \(x\) 确实出现，否则其标记列违反单射性。

四张不同的三元基表若不能被恰好命中，仅可能有两型，允许换行与换名。
\[
 \mathrm I:\quad abc,\ abd,\ acd,\ bcd;\qquad
 \mathrm {II}:\quad abc,\ ade,\ bde,\ cde .
\]

证明如下。把四行当作四点，一个颜色的出现位置是一组点。每点度三，可有重复的组。没有四点组，没有两组互补。先排除单点组。若有单点组 \(1\)，只看完全避开 1 的那些组。点 \(2,3,4\) 各至少还出现一次，否则有一行与第一行相同。不能有三点组，也不能精确覆盖三点。故两点组只可能组成三角形或两条不同边所成的路，允许重复。确实，若只有一种两点组，剩余一点必须有单点组，若没有两点组则可全取单点组。

- 三角形时没有余下的单点组。与 1 同组的其余两个组不能是两点组，因为其补边出现了。它们各从另外三点消耗零或二次度数。原度数和九减去偶数仍为奇数，不能由三角形的边组成。
- 路时记两叶为 \(i,j\)，中点为 \(k\)。叶上不能有单点组。叶度数之和至多为中点剩余度数，至多三。故与 1 同组的另外两个组须消耗至少三次叶度。若正好三次，两个叶度之和还剩三，中点度数必须仍为三，故消耗一次叶度的组只能是 \(1i\) 或 \(1j\)，其补边出现，矛盾。若消耗四次，两个组都是 \(1ij\)，两叶各剩一次，中点剩三次，必有单点组 \(k\)，又与 \(1ij\) 互补。

故各组大小为二或三。设两种组的数目为 \(a_2,a_3\)，则 \(2a_2+3a_3=12\)。二点组两两相交，故它们有公共点或支撑在三个点上。六个二点组不能给出四点均度三。三个二点组和两个三点组时，若无公共点，第四点度至多二。若有公共点，两个三点组都避开它，其他点各出现于一个二点组，恰为 II。四个三点组时各点各被遗漏一次，即 I。分类得证。

I 型只有四个实用色，所有实际行只能是所列四类。II 型的 \(d,e\) 在基行上相同，故整图上也相同，实际行也只有所列四类。标记行在带标记列组成的矩阵中是四个基行的线性组合，故 II 型 \(x\) 不能为 \(d,e\)。

### 4.3　根位置约束与还原

先证两端检验。每类表的边上 \(h\) 取同一个数，因为 \(h\in K\) 是带标记列的线性组合。记这四个数为 \(h_i\)。它们非负，和至多四，因为四类都出现，而全部内边的 \(h\) 之和为四。若根没有平行边，则 \(h_i\le1\)。若有一条平行边，则恰有一类高度二，只有该一条边属此类。若有两条平行边，全图只有两点，无法有四个基行。

**I 型。** 按遗漏色编号。标记行在四行上的系数为遗漏 \(x\) 的一行取 \(-2/3\)，其余取 \(1/3\)，逐色相加即是标记行。代入 \(h\) 得
\[
 \sum_i h_i-3h_x=3.
\]
于是 \(h_x=0,\ \sum_i h_i=3\)。

无平行根时，四条接根内边全含 \(x\)，其他内边都是同一张不含 \(x\) 的表。把普通三色双射到该表。六种双射中，\(u\) 的每一条接边各至多拒绝两种，因此至少两种使 \(u\) 合法。\(v\) 的两接边普通色不同，同时不合表至多发生于一种双射。故可选一份使 \(u\) 合法且 \(v\) 至多一边不合表。必要时只把这一边改成 \(x\)，合法且 \(u\) 避开 \(x\)。

有平行根时，平行边独占高度二的类型，该表遗漏某色 \(c\ne x\)。取不含根也不含该平行边的普通匹配，它的全部边都允许 \(c\)。统一染 \(c\)，剩余为偶圈及过根圈删根后的路径，删 \(c\) 后从 \(u\) 开始避 \(x\) 补齐。

**II 型。** 设 \(x=a\)，依次按 \(abc,ade,bde,cde\) 编号为 \(0,1,2,3\)。标记行等于四行按 \((1,2,-1,-1)/3\) 线性组合。于是
\[
 h_0+2h_1-h_2-h_3=3.
\]

无平行根时只有 \(h_0=h_1=1,h_2=h_3=0\)。用 \(d\) 染 \(M_0-r\)。余图是普通 \(M_1,M_2\) 形成的偶圈，各边删 \(d\) 后至少两色。找一条 \(abc\) 边，它接某个根端 \(s\)。若另一条也是 \(abc\)，直接在两条表上都删 \(a\) 后用偶圈二列表定理。若另一条是 \(ade\)，先给它 \(e\)，背离 \(s\) 沿圈贪心，留 \(abc\) 边最后染。末边只需在 \(b,c\) 中避开远端一色。其他圈各自补齐。

有平行根时，高度二不可能落在第 2、3 类，因左边至多 \(1+2-2\)。若落在第 0 类，则不含根和该平行边的普通匹配都允许 \(d\)，同 I 型补齐。若落在第 1 类，则 \(h_2+h_3=1+h_0\)，结合 \(\sum h_i\le4\) 知 \(h_0=0\)，交换 \(b,c\) 后设 \(h_2=1\)。两条其余接根边均为 \(bde\)，平行边是 \(ade\)，远处只有 \(abc,cde\)。用 \(c\) 染 \(M_0-r\)，余下偶圈中的这三条连续边依次为 \(bde,ade,bde\)。先对其余边删去 \(c\)，沿其余路径和其余偶圈补色，再将平行边染 \(d\)，两侧各从 \(b,e\) 中避开另一邻色。两侧属同一普通匹配，故不会相邻。两端均避开 \(a\)。

**单端。** 改用 \(p_s\) 代替 \(h\)。这时四个数均为零或一，和至多二。I 型等式要求和至少三，矛盾。II 型只可能 \(h_0=h_1=1\)，于是接 \(s\) 的两条边分别为 \(abc,ade\)，所有其他内边为 \(bde,cde\)。仍以 \(d\) 染 \(M_0-r\)，余圈按前述方法补色，指定的 \(s\) 避开 \(a\)。两条接边在远端共点时该圈长二，给 \(ade\) 用 \(e\)，给 \(abc\) 用 \(b\) 即可。故两项维数条件都成立。

**对接 A 稿 §7.1。** 在完成普通补全的二元限制问题中，把 \(s\) 旁的两张二元表都添同一全新 \(x\)。此时 \(w_x=p_s\)。若 \(\dim\ker B^s\le4\)，上面的单端证明保证有一份解在 \(s\) 避开 \(x\)，它就是原二元限制的共同解。无需向原图之外调用归纳。

删除所有计算，§2 至 §4 的推导仍保留。它们给出反向构造必须满足的整图约束，没有给出满足全部条件的图。

## 5　实际构造检验

### 5.1　核查范围

本轮第一条尝试对十二点图的四色静态列表做整图反向搜索，找出一份逃逸就同时排除仍允许该逃逸的候选。求解器触及冲突上限。该次为 UNKNOWN，不提供否定证据。

第二条尝试从普通三边不可染的 Petersen 图构造二重覆盖，选取普通三边可染、非二部且普通分解符号总和为零的覆盖图。只检验下列两张母图，均不再固定色数，不要求层间列表相同。问题是能否在任一根上同时挡住两端避开 \(x\) 的全部解。阳性须再给真实配表并核验，完整阴性只排除两张具体图，超时不改变判断。

- 十二点图 S。先取从 0 到 11 的循环，依次加弦 \(10\!-\!6,11\!-\!5,0\!-\!3,8\!-\!4,7\!-\!2,9\!-\!1\)。按边序的一份普通分解为 `010101010101222222`。
- 二十点图 P。底图依次为外五圈、内五角星、五条辐条。各组按 \(i=0,\ldots,4\) 排序，内层编号加五，星按加二连接。底边 0 和 7 交换两层，其他边同层连接。每条底边依次列出始点在第零层和第一层的两条提升边，第二层编号加十。按边序的一份普通分解为 `010110011001011010102222222222`。

两图边号都从零开始。每图所有边的自同构轨道由附录直接计算，再断言它们给出全部边的划分。两个端点都要强制，允许轨道内交换端点。

### 5.2　如何处理任意调色板

若反例存在，把每个非 \(x\) 色按含它的边集的连通分量拆成互异新名。对 \(x\)，在支持中加一条虚根将两端的分量接在一起，仅保留含根分量的原名，其余分量各用新名。新解与原解按边互译，因为被分开的同名边不共端点。两端对 \(x\) 的占用不变。这样只须处理非零、支撑连通的 \(w_c\)，标记位用根边代表。即使 \(x\) 根本不在表中，也保留只有标记位的列。此处主动放弃对 \(y\) 的要求，反证的是更弱的两端强制条件本身。

按 §3 的两个整数矩阵求全部零一向量，再做以下确定性排除。若成立两端强制，所有 \(F_s\) 逐变量模内边多项式的余式必为零。首一除法在整数多项式环内完成，所以可令一个色取值 1，或两个不同色分别取值 1、7，其余色一律取零，再模 97。每条内边上所得模多项式可写成 \(T(T-a)(T-b)\)，缺少的值填零。标记位决定 \(Z\) 的值。任意线性泛函 \(\ell\) 在 \(1,T,T^2\) 上的取值为 \(w,p,q\)，则
\[
 \ell(T^3)=(a+b)q-abp,\qquad
 \ell(T^4)=(a+b)\ell(T^3)-abq.
\]
对所有内边泛函取张量积，收缩顶点范德蒙德张量。单个非零值足以排除该列或该列对。取值为零只保留，不认定相容。附录的种子仅为重放固定取值，零检验即使漏筛也只会多保留候选。所有排除均来自实际非零值或整数方程。

最后对每个存活的 \(w_x\)，把与它一起未被排除的非 \(x\) 色位置取并集。如果并集少了一条内边，那里不可能凑成三元表。这一步允许非 \(x\) 色任意多次使用同一列，也不需要断言能把不同的幸存列放到同一张图。选择并集只用作必要条件。

### 5.3　复核结果

| 母图 | 轨道代表根 | \(\dim K\) | 单色检验留下的 \(x\) 列数 | 其他列数 | 双色检验留下的有序列对 | 能覆盖全体内边的 \(x\) 列 |
|---|---|---:|---:|---:|---:|---:|
| P | 0 | 24 | 3 | 104 | 0 | 0 |
| P | 2 | 12 | 12 | 38 | 296 | 0 |
| P | 4 | 12 | 9 | 40 | 256 | 0 |
| P | 26 | 13 | 16 | 28 | 297 | 0 |
| S | 0、11 各自 | 3 | 1 | 1 | 0 | 0 |
| S | 1、3、6、7、8 各自 | 2 | 1 | 0 | 0 | 0 |

P 的代表根 0 用双层分解加速。消元后六个方程各自仅涉及一层，程序断言四条跨层边都是自由变量，两层各 304 种零一解。所有 \(16\cdot304^2\) 种组合都计入，四条跨层边保留各自身份。计算跨层矩阵时，除根以外的边矩阵对称，根 0 按第零层到第一层定向。固定抽查点由未拆层的整图收缩对照。所有根的一阶矩阵另用依次展开每个差因子的整数算法逐项自查。两种算法出自同一份工作，不构成独立审查。

数值安全性。整数一阶收缩每个顶点至多六个非零局部排列，边的两个指数固定后系数绝对值至多一，故每个中间项的绝对和至多 \(6^{20}<2^{63}\)。有限域版本每步取模，两张张量每次收缩至多对 30 个三值指标中的共同指标求和。附录对实际共同指标数作界检查。四条跨层边合并所得矩阵维数 81，以有符号 64 位整数计算后取模。消元、独立逐因子自查使用任意精度整数。

**第一次未证的蕴含。** 目前没有构造出一张母图和一份 \(w_x\)，使每条内边都可以由与它同时通过全部必要检验的其他列补齐为同一套三列表，且两端的全部余式都为零。并集覆盖即使成立也不足以推出它。在这两图上已在更早的并集处失败。§4 只能排除低维情形，P 的四种根都远超维数阈值。寻找更多同规模样本不能回答存在性。重新启动这一构造需要能控制整组颜色同时出现时的混合项，或一种对所有配色都保持冲突的全图变换。未获得第一类障碍，不调整项目主线进度。

**自纠。** 过程中一度把去掉指定色后的列空间和包含指定色标记坐标的图上零空间混同。撤回关于前者三维即可排除的说法，§4 不排除一般四色表。探索时还曾将有符号计数除二取整，行和检查失败后已弃用。最终代码直接计算整数系数，完全不依赖该取整或早期的求解器运行。

## 6　直接拼成完整坏图的检验

本节与 A 稿同时更新的 §7.2–7.4 分工不同。那里删去两张二元表所在的点。以下先给一个无需极小性的整图构造，再讨论删去另一点能要求什么。沿用 §1 三项屏障。三份图的列表在拼接前全部固定，证明只对普通三色作循环置换，拼接后的静态列表色必须逐项相同。

### 6.1　只要求叶边同时用遍自己的列表

设 \(T\) 有限、连通、无自环、最大度至多三，有普通三边染色。每边有静态三列表。指定非空的一组相异叶边 \(e_i\)，在每条边指定一个度一端 \(l_i\)，另一端记 \(s_i\)。允许不同 \(s_i\) 相同。写 \(\mathcal R\) 为全部真实列表染色限制到这些叶边得到的元组。

**构造。** 取三份不交的 \(T\)，对每个 \(i\) 将三份 \(l_i\) 识别为一个点 \(v_i\)。不同的 \(i\) 各用各的点。所得 \(D\) 连通、无环边、最大度至多三，仍有普通三边染色。将任意一份普通分解按三个循环置换分别用于三份图即可。列表原样照抄，绝不按普通置换更换列表。

因此 \(D\) 有列表染色，当且仅当存在 \(z^0,z^1,z^2\in\mathcal R\)，满足
\[
  \{z_i^0,z_i^1,z_i^2\}=L(e_i)\qquad\text{对每个 }i.
\]
必要性来自每个 \(v_i\) 的三条边。充分性只需在每份内选一个见证整个元组的解，三份的唯一共同约束就是上式。内部边不要求在三份中用遍各自的表。不能对不同 \(i\) 另选三份解。

若上式无解，则得到真实第一类障碍。若 \(D\) 已三正则，它本身就是完整坏图。否则复制 \(D\) 一次，将每点与其副本依次按该点缺少的每个普通色接一条边。两份普通染色相同，每条补边取对应的缺色，静态表任选私人新三列表。所得 \(K\) 为连通三正则普通三边可染图，任何列表解限制到第一份就会矛盾。由 A 稿 §2 可用八个点转成 \(H-r\) 无解的母图。若使用上述双副本补全，也可直接选一条补边作根，删后第一份 \(D\) 仍完整保留。指定任意 \(x\ne y\) 即可。

**反向也成立，甚至可要求 \(T\) 有解且只指定一条叶边。** 已有完整坏图时，A 稿 §2–3 的边极小子图换一项为新色，得到普通三边可染、有解且在二度点 \(p\) 强制色 \(c\) 的图。在 \(p\) 加一条叶边，普通色用所缺色，给表 \(\{c,d,f\}\)，其中 \(d,f\) 是不同新色。可取 \(d\) 完成一份解，但三份解不可能在这条叶边用遍三色。这一反向用到 A 稿的存在性构造，不给严格降阶。

### 6.2　两个位置的精确门槛与任意多个位置的计数

指定两条叶边时，把 \(\mathcal R\) 看作两张表之间的二部图。三份解存在当且仅当它有完美匹配。Hall 定理在 \(3\times3\) 时给出全部失败方式，即有空行或空列，或者有一个全空的 \(2\times2\) 子矩形。后者等价于存在左色 \(a\) 和右色 \(b\)，每个真实解至少满足 \(z_1=a,z_2=b\) 中的一项。三份解至少命中三次，两个新点合计至多容纳两次。两色允许同名，两叶边也允许共用内端。这是充分产生完整坏图的条件，不要求两侧各自有强制色。

把 A 稿 §7.4 的 \(Y\) 在 \(s,t\) 分别加叶，叶表为 \(A\) 和 \(B\) 各添一个私人新色。普通染色从切开 \(p\) 得到。若 \(A,B\) 不交且所有异名格均失败，就得到了上述全空矩形，故可直接拼成坏图。若两表相交，原先同名的格在切开后可能重新可用，不能照搬。尤其只有两项异色禁对时，不足以否定完美匹配。六点 Bip6 的 \(123\) 端口仅禁掉 \((1,1),(2,2)\)，排列 \((1,2),(2,3),(3,1)\) 全部可用。拿三个同样的 Bip6 按上法拼接必然可染。

对任意多个位置，给每个位置每个允许选项实权 \(w_{ic}\)。若
\[
 3\min_{z\in\mathcal R}\sum_i w_{i,z_i}>
      \sum_i\sum_{c\in L(e_i)}w_{ic},
\]
也能直接拼出坏图，因为三份解的总权本应等于右边。空解族直接失败。权重条件只是否定三份解存在的充分条件，分数平均可行不保证三份整数解存在。

**筛选边界。** \(T\) 二部时，同一二分在三份上一致复制，每个 \(v_i\) 合并的点都在同一岸，\(D\) 仍二部。由 Galvin 的二部多重图列表边染色定理，最大度三的 \(D\) 可染。这对叶边数、叶边所在岸及调色板都没有额外要求。普通全同表时也可直接把一份普通解作三个循环置换。两种场合都不可能经此构造得到反例。

### 6.3　删去短表所在点后为二部图的构造不可能成功

沿用 [A 稿 §7.2](../A53/P0_FIRST_OBSTRUCTION.md) 的 \(T_2\) 图类。\(G\) 是连通无自环、普通三边可染的次三度多重图。指定二度点 \(p\)，两条边 \(ps,pt\) 的静态表 \(A,B\) 各有两项，其余每表三项。下文的结论不需极小性。

在线　先指定两条真实边要用的颜色，再对已知的其余表同时删色。  
核定向　只在 \(Y=G-p\) 二部时对它使用相反偏好，或在二部的三副本合并图上使用 Galvin 定理。  
DP　从所有相邻表删同一个带名颜色以及三个副本用遍同一张表，都依赖全局色名。

**结论。** 若 \(Y\) 二部，则一定有一份 \(G\) 的列表解。若有二分能使 \(s,t\) 异岸，则每个 \(i\in A,j\in B,i\ne j\) 都能同时预定在 \(ps,pt\) 上。

**异岸。** 取 \(G\) 的一份普通三色，按 \(ps,pt\) 两色不同，把它们的普通编号依次调成 3、1。保留该编号和 \(Y\) 的二分，在 \(s\) 岸偏好大号，在 \(t\) 岸偏好小号。对 \(Y\) 中每条边向每个端点更受偏好的相邻边作弧。跨岸边编号为 \(k\) 时，两个端点更优的编号共 \(3-k+k-1=2\) 个。每接触 \(s,t\) 之一，那个端点必少一个更优的编号，因为对应的边已经删掉。记接触次数为 \(h\)，出度至多 \(2-h\)。平行边分开编号，边 \(st\) 也适用，后者有 \(h=2\)。

现在从 \(s\) 处各表删去 \(i\)，从 \(t\) 处各表删去 \(j\)，每表至少 \(3-h\) 项。任意诱导子图的二部稳定匹配给出核。确实，一岸逐边提议，另一岸保留当前最优提议，每条未选边必在某端不如已选边。选边互不相邻。每次在含某一实际色的边中取核同染该色，删掉已染边，未染边若失去此色就至少失去一个出邻点。因此表长大于出度的不等式一直成立，补齐后添回 \(ps=i,pt=j\)。这与 [A 组预染预算](../A53/P0_SPARSE_PRECOLOR.md) 用同一原理，此处预算由两条普通色不同自动给出。

**同岸。** 把 \(p\) 放到对岸，\(G\) 本身二部，包括 \(s=t\) 的平行边情形。给 \(A,B\) 都添同一个新色 \(c\)，在 \(p\) 加一条叶边，给表 \(\{c,d,f\}\)，其中 \(d,f\) 也全新互异。普通染色以 \(p\) 的缺色延伸。对这条叶边用 §6.1 的三副本合并。合并图二部，Galvin 定理保证有解。三份中必有一份叶边用 \(c\)，在这一份同时逼回 \(A,B\)，限制即得原图的一份解。这里不声称每一对预选色都能实现。若 \(s,t\) 分属两分量，可以任选使它们异岸的二分。

**验收对象上的推论。** 对真实母图 \(H\)，若 \(H-u\) 或 \(H-v\) 二部，取该端作 \(p\)，在 \(G=H-r\) 上把此端两表删 \(x\) 后各任取两项，结论给出该端避 \(x\) 的真实逃逸。普通三色中根所在双色圈保证 \(G\) 连通。这个推论也适用于原来没有预设删根可染的情况。

### 6.4　另一二度点必然存在，删去后必须逐解相等

此处才假设存在 \(T_2\) 坏实例，按原边数最少取 \(G,p\)，记边数为 \(m_2\)。小图权限只用 [A 稿 §7.2](../A53/P0_FIRST_OBSTRUCTION.md) 的边极小性。连通、有缺度、全三列表的普通三边可染图若少于 \(m_2\) 边，则可染，并能在任一度至多二的点避开任一指定色。度二时删色缩至两项即可，度一时先在叶边上选所需色，再对其邻点递归。全三列表小图若本来无解，边包含极小坏子图必有二度点，因有叶可补、全三度则在连通缺度图中自成分量，矛盾。

**无叶无桥。** 叶边不接 \(p\) 时删去再补，三项足够。叶边接 \(p\) 时先选两条短表边的异色，再在剩余另一端避开所选色。若桥两岸均有边，保留含 \(p\) 的一岸，把桥的另一端换成叶，保留桥表及普通编号。该图严格更小，先求解。在另一岸的桥端避开桥色即可接回。含 \(p\) 的一岸不会仅有孤点，因为 \(p\) 度二。故最小度至少二且无桥。

**第二个二度点。** 普通色 \(\ell\) 的缺色点数为 \(n-2|M_\ell|\)。偶数阶时缺 \(p\) 所缺色的点至少两个。奇数阶时三色各至少有一个缺色点，因无叶，它们两两不同。因此总有 \(q\ne p\) 度二。不能假定它不邻接 \(p\)。

**不邻接 \(p\) 的 \(q\)。** 写 \(qa,qb\) 的表为 \(C,D\)。\(G-q\) 有解，含 \(p\) 的分量直接用极小性，其他分量均有缺度且用全三列表。对每一份实际解 \(\psi\) 都有
\[
 C\setminus F_a(\psi)=D\setminus F_b(\psi)=\{k_\psi\}.
\]
因为各表至少还剩一项，只要能选不同项就补得回。若 \(a=b\)，其余度至多一，两表各剩至少两项，故 \(a\ne b\)。两邻点在 \(G\) 中都度三，且必有
\[
 F_a(\psi)=C\setminus\{k_\psi\},\qquad F_b(\psi)=D\setminus\{k_\psi\}.
\]
特别地，任何两个非 \(p\) 的二度点不可能彼此相邻。这里的 \(k_\psi\) 可依赖于整份解。\(G-q\) 仍有两张二元表，不能给它套用全三列表的单端避色。

**邻接 \(p\) 的 \(q\)。** 双平行边分量直接可染。否则写路径 \(t,p,q,b\)，三表依次为 \(B,A,D\)。在 \(G-p\) 中 \(q\) 度一。按 A 稿 §7.4 的单行上界，若 \(A\ne B\)，可先给 \(pt\) 选 \(B\setminus A\) 中的一色，在 \(t\) 避开它，\(q\) 的唯一边挡不完 \(A\)。故 \(A=B=\{\alpha,\beta\}\)。分别在 \(t\) 避开其中一色，必迫使 \(qb\) 用另一色，故 \(D=A\cup\{c\}\)。把 \(qb\) 指定为 \(c\) 迫使 \(F_t=A\)，故 \(t\) 在 \(G\) 中度三。对每份 \(G-\{p,q\}\) 的解，若 \(t\) 避开 \(i\in A\)，则 \(b\) 必占满 \(\{i,c\}\)，否则用 \(i\) 染 \(pt\)、另一色染 \(pq\) 后仍可补 \(qb\)。这样的解由单端避色确实存在，故 \(b\) 在 \(G\) 中也度三，且 \(t\ne b\)。

### 6.5　非相邻二度点的严格缩图

沿用 §6.4 中 \(q\) 不邻接 \(p\) 的情形。记 \(Y=G-q\)，令 \(K\) 是全部 \(Y\) 解中实际出现的 \(k_\psi\) 的集合。它是 \(C\cap D\) 的非空子集。在 \(Y\) 的任一解中，
\[
 F_a(\psi)\cup F_b(\psi)=(C\cup D)\setminus\{k_\psi\}.
\]
若 \((C\cup D)\setminus K\) 至少有三色，且 \(Y\) 存在一份普通三边染色使 \(a,b\) 缺同一个普通色，就能严格缩图。加边 \(ab\)，给它 \((C\cup D)\setminus K\) 中任意三色，保留其余表。新边可用刚才共同缺的普通色，故图类不变。\(Y\) 连通，否则 \(q\) 的一条关联边在 \(G\) 中是桥。\(a,b\) 是不同的点，且都不为 \(p\)。缩图仍有指定二度点 \(p\) 和原两张二元表，边数为 \(m_2-1\)。但任何解限制到 \(Y\) 后，新边的三个备选色全部已在两端的并集中出现，矛盾。

普通条件可以这样验证。把 \(G\) 的一份普通染色限制到 \(Y\)，记 \(a,b\) 的缺色依次为 \(i,j\)。两色不同。若 \(a,b\) 不在同一 \(i,j\) 交替分量，只交换含 \(a\) 的一个分量，便会共同缺 \(j\)。所以，任何极小坏例在 \(\lvert(C\cup D)\setminus K\rvert\ge3\) 时，每一份 \(G\) 的普通染色都必须把这两处缺口连在同一条 \(i,j\) 路上。特别是 \(|C\cap D|=1\) 时必须如此。两表不交已由 \(K\ne\varnothing\) 直接排除。

这项缩图不能无条件使用。若全图只有 \(p,q\) 两个二度点，去 \(q\) 再加 \(ab\) 后只剩一个二度点 \(p\)，与 §6.4 的普通色计数矛盾。这里失败的是普通染色证书，无法通过另选新边的静态列表补救。

### 6.6　用真实接口拼成无解的完整图

设有有限无自环次三度图 \(Y\)，两个不同的端点 \(s,t\) 度至多二，每个分量至少含一个端点。固定全图静态三列表。用同一组三色 \(P=\{\alpha,\beta,c\}\) 作为两端口的列表。颜色对 \((i,j)\) 可行指一份实际 \(Y\) 解同时在 \(s\) 避开 \(i\)、在 \(t\) 避开 \(j\)。设其完整关系 \(R\) 满足
\[
 R\subseteq \{(\alpha,\beta),(\beta,\alpha)\}\ \cup\ (\{c\}\times P). \tag{*}
\]
并要求有一份普通三边染色可向两个端点各添一条普通叶边。对度至多二的端点，只要 \(Y\) 普通三边可染就可这样做。§6.4 的相邻 \(p,q\) 情形恰给出这种 \(Y\)，因为对每份 \(G-\{p,q\}\) 的解，若在 \(t\) 避开 \(\alpha\)，则在 \(b\) 只能避开 \(\beta\)；若在 \(t\) 避开 \(\beta\)，则在 \(b\) 只能避开 \(\alpha\)。此处把原路径的 \(t,b\) 依次当作接口 \(s,t\)。条件 \((*)\) 允许 \((c,c)\)、\((c,\alpha)\)、\((c,\beta)\) 同时存在。

在线　所有副本照抄已经固定的表，每个可行对都来自在同一份副本上完成的染色。  
核定向　以下用的是三度点的计数和显式普通着色，既不需要核，也不假设副本二部。  
DP　计数追踪每条直边两端的同一个实际色 \(c\)，并在每个新点要求三个全局色各出现一次。

**骨架和静态配表。** 取两个点 \(U,V\)，对 \(i=0,1,2\) 再各添两个点 \(u_i,v_i\)，加 \(Uu_i,v_iV\)，并在 \(u_i,v_i\) 间放两条平行边。保留其中一条平行边为直边。把另一条用一份 \(Y\) 替换，接 \(v_i\) 到该份的 \(s\)，接 \(u_i\) 到其 \(t\)。所有直边、附着边和两条新接头都给表 \(P\)，三份 \(Y\) 列表逐边照抄。得到图 \(J\)，骨架的八个点仍度三，副本原有的每个分量都有接头，其余度不超过三。三个支路通过直边均可从 \(U\) 通到 \(V\)，故 \(J\) 连通。

**普通分解证书。** 普通色编号 \(0,1,2\)，与实际表色分开。若某份普通染色让两个叶口取同一普通色，就令第 \(i\) 支的 \(Uu_i,v_iV\) 都取 \(i\)，直边取 \(i+1\)，两个接头都取 \(i+2\)，下标按模三。每份副本通过普通色整体置换得到相应接头色。若只有异色的普通叶口见证，令 \(Uu_i\) 取 \(i\)，\(v_iV\) 取 \(i+1\)，直边取 \(i+2\)，把 \(u_i,v_i\) 的接头依次指定为 \(i+1,i\)，通过普通色置换即可。这两种情形都在 \(U,V\) 处取遍三色，各内部点也正常。

**同一套列表下的矛盾。** 假如有列表解，八个骨架点在表 \(P\) 上各用 \(c\) 一次。比较四点组 \(\{U,v_0,v_1,v_2\}\) 和 \(\{V,u_0,u_1,u_2\}\)。每条未替换的骨架边跨两组，其两端贡献相同。每份副本的接头按 \((v_i,u_i)\) 的顺序限制为 \(R\)，由 \((*)\)，若右接头用 \(c\)，左接头必用 \(c\)。总数相等，故每一份中两条接头要么都用 \(c\)，要么都不用 \(c\)。在后者情形，两个接头必须分别取 \(\alpha,\beta\)。

若 \(Uu_i\) 用 \(c\)，则 \(u_i\) 连接的直边与接头均不用 \(c\)。于是 \(v_i\) 端的接头也不用 \(c\)，且和 \(u_i\) 的接头颜色相反。可是同一条直边在两端取的是同一非 \(c\) 色，两个接头在各自端点都只能取另一个非 \(c\) 色，矛盾。故 \(Uu_i\) 全都不能用 \(c\)，与 \(U\) 度三而只有 \(\alpha,\beta\) 两色矛盾。

若 \(J\) 还未三正则，按 §6.1 用双副本补全，并取任一补边为根。若 \(J\) 已三正则，按 [A 稿 §2](../A53/P0_FIRST_OBSTRUCTION.md) 用普通四口构件把完整坏图变为删根后仍无解的母图。两种情形都满足第一类障碍的全部条件。整个拼接只需要 \((*)\)，没有把第三色的三个出口私自减少成一个，也没有实现 DP 扭转。这是从一个未找到的真实接口到完整母图的归约。由于会放大图，不能用它反驳 §6.4 的最小边数假设。

**实际缺口。** [Bip6 的真实关系](../A53/P0.md) 仅缺 \((\alpha,\alpha),(\beta,\beta)\)。它仍允许 \((\alpha,c),(\beta,c)\)，所以右接头用 \(c\) 不再蕴含左接头用 \(c\)。这两格正是本拼接还需禁止的状态。若把它们未经证明删掉，骨架上的总数等式就不能逐副本使用。这里暂停对 Bip6 同类串接的尝试，并保留 §5 整图余式法的原阻塞。恢复构造须在一张真实图、同一套静态表上同时阻止这两格和两个对角格，或另找能处理双向 \(c\) 转移的整图矛盾。没有扩大图阶枚举。

在同一骨架上，三个 Bip6 副本确实可以联合染色。三支左附着边依次用 \(c,\alpha,\beta\)，右附着边用 \(\alpha,c,\beta\)，直边用 \(\beta,\beta,\alpha\)。各支两接头按 \((v_i,u_i)\) 顺序分别为 \((c,\alpha),(\alpha,c),(c,c)\)。这三格都在同一份 Bip6 配表的可行关系内，在副本之间可以独立选见证。八个骨架点均用遍 \(P\)。两个相反方向的 \(c\) 转移在总计数中抵消。

### 6.7　对缺失接口的两项整图筛选

**任何可用构件 \(Y\) 必非二部。** 对 \((*)\) 有一个直接的反向检验。给 \(Y\) 接回新路径 \(s,p,q,t\)，三张表依次为 \(\{\alpha,\beta\},\{\alpha,\beta\},P\)。普通着色中，两条端边各可取相应端点的空色，中间边至少有一个普通色可取，所得图属于 \(T_2\) 图类。列表着色中，若第一边取 \(i\in\{\alpha,\beta\}\)，中间边必取另一色，末边若能染就只能取 \(i\) 或 \(c\)。这正是 \((*)\) 同时禁止的两格。因此所得图无解。若 \(Y\) 二部，删去 \(p\) 只留下 \(Y\) 和在 \(t\) 接的叶，从而图可由 §6.3 染色，矛盾。筛选不需极小性，也不限制两接口在二部划分中的相对位置。

**最少边数的双短表坏例中，相邻二度点 \(p,q\) 不在同一个四圈上。** 仍用上段顺序 \(s,p,q,t\)，取 \(Y=G-\{p,q\}\)。由 §6.4 两端在 \(Y\) 都度二。若存在边 \(st\)，令 \(e\) 是 \(s\) 在 \(Y\) 的另一条边。

先看任一 \(Y\) 列表解。端点 \(s\) 不能同时避开 \(\alpha,\beta\)，否则 \((*)\) 迫使 \(t\) 同时占用 \(\alpha,\beta,c\)，超过度二。若 \(e\) 取 \(h\notin\{\alpha,\beta\}\)，则 \(s\) 避开其中一个颜色 \(i\)。由 \((*)\)，\(t\) 必占用 \(\{i,c\}\)。边 \(st\) 不能取 \(i\)，因为它也接 \(s\)，故只能取 \(c\)。这时 \(s\) 同时避开 \(\alpha,\beta\)，矛盾。因此每份 \(Y\) 解都必须给 \(e\) 用 \(\alpha\) 或 \(\beta\)。

现在删去一条 \(st\)。\(e\) 成为叶边，且所有余分量均有缺度，边数小于 \(m_2\)，列表全长三。用 §6.4 的全三列表小图权限，让 \(e\) 取其列表中不属 \(\{\alpha,\beta\}\) 的一色，并染好其余分量。删去的 \(st\) 至多与两条边冲突，三项表必可补。若这两条边恰好平行，则只挡一个色。所得真实 \(Y\) 解与上段矛盾。整个论证只调用原边数极小性。它不排除一般非二部 \(Y\)，也没有从任意选定的 \(Y\) 解出发声称可以预染 \(e\)。

**本轮状态。** 整图余式筛选和静态副本拼接均未得到完整坏图。当前拼接首次无法完成的步骤，是在一张真实非二部构件和一套三列表下共同实现 \((*)\)。最小坏例中的邻接分支还要求它的两个接口不相邻。非邻接分支的首次缺口仍是 §6.5 的普通接边条件或一份能补回 \(q\) 的共同解。以上筛选只排除候选，不作为第一类障碍主线验收。

## 7　资料及复现

本轮检索覆盖 list edge coloring / colouring、arXiv、Crossref、Palomar 近期条目和相关源码，没有看到直接解决本题的一手证明。范围有限。

- [Dvořák，Theorem 5 及 15](https://arxiv.org/html/2301.06571v1)。静态列表多项式约束。本文对删边端点的标记列和根边重数分别重新推导，不假设删根图不可染。亦参考项目 [B_RESEARCH.md](../B_RESEARCH.md) 的首一除法特化。
- [Schauz，Theorem 1 和 Corollary 3](https://arxiv.org/abs/1705.00484)。采用局部符号和插值。符号和为零并不保证坏表存在。
- [奇数重覆盖的预印本，Theorem 1.3](https://arxiv.org/html/2611.13394v1)。涉及普通边染色和奇数重覆盖，不能给本文的二重覆盖提供列表结论。[完全图预印本，Theorems 1.1–1.2](https://arxiv.org/html/2608.22895v2) 的图族也不包含两张候选图。
- [在线反例登记](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json) 及[源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample)，只作为在线屏障。查阅 [PySAT 源码](https://github.com/pysathq/pysat/blob/master/pysat/solvers.py) 区分冲突上限与无解。最终复核不依赖 SAT。
- [Galvin 原文](https://doi.org/10.1006/jctb.1995.1011) 的二部多重图结论用于 §6.2–6.3。核对 [McDonald §2，Theorem 3](https://arxiv.org/pdf/1508.01820) 的原文，适用二部加一边或受限重边的普通表长结论。两张短表仍需上面另证的出度预算。
- 对照 [Cambie 等，Theorems 1–2](https://arxiv.org/abs/2303.01246v1)、[Cambie 与 Cames van Batenburg 的分数列表打包定义](https://arxiv.org/abs/2410.02695v2)、[树荫度二的打包结果，Theorem 1.1](https://arxiv.org/abs/2611.24832v2)。完整打包要逐位置同时用遍，分数打包只给边际分布，最后一项的四不能替代三。§6.1 只要求指定叶边同时用遍，全文未把这些论文当作三列表的全图打包保证。一次 Crossref 组合检索受限，未据此判断新颖性。
- [Behr《Edge Coloring Signed Graphs》](https://arxiv.org/abs/1807.11465v2) 原文按边端赋色。三正则图中平衡 2-因子加剩余匹配的解释有助于选骨架，但边端符号变换本身不能作静态列表构件。§6.6 在真实列表图中另证了逐副本的颜色传输。后续补查 signed bipartite / balanced 2-factor 的 arXiv 查询限流或超时，没有找到可直接代替接口实现的来源。

先前口头提到沿双色分量换色会保留指定端的空色，缺少分量避开该端的条件，撤回该说法。§6.3 改用二部核与三副本。§6.5 的换色明确要求两个缺口分属不同分量。删掉全部新增计算，§6 的拼接、二部排除和缩图均成立。它们没有完成一般第一类障碍的存在性判定。

复核环境为 Python 3.11.1、NetworkX 3.6.1、NumPy 2.4.6。把下面唯一代码块存成 `verify.py`，执行 `python verify.py`，不要加关闭断言的选项。程序输出普通分解、根轨道、核维数和计数，全部通过后输出 `ok`。原始列表的调色板大小不是程序参数。

```python
import networkx as nx, itertools as it, math
def ordinary(E):
 n=len(E)*2//3
 inc=[[j for j,e in enumerate(E) if i in e] for i in range(n)]
 assert all(len(d)==3 for d in inc)
 lab=[-1]*len(E)
 for i,e in enumerate(inc[0]):lab[e]=i
 def rec():
  best=None
  for e,(u,v) in enumerate(E):
   if lab[e]!=-1:continue
   opts={0,1,2}-{lab[k] for k in inc[u]+inc[v]}
   if not opts:return
   if best is None or len(opts)<len(best[1]):best=(e,opts)
  if best is None:
   sign=math.prod((-1)**sum(lab[i]>lab[j] for i,j in it.combinations(d,2)) for d in inc)
   yield tuple(lab),sign
  else:
   e,opts=best
   for c in sorted(opts):
    lab[e]=c
    yield from rec()
   lab[e]=-1
 yield from rec()

def lift(base,twists):
 n=len(base)*2//3
 return [(a+n*b,c+n*(b^(j in twists))) for j,(a,c) in enumerate(base) for b in range(2)]
base=[(i,(i+1)%5) for i in range(5)]+[(i+5,5+(i+2)%5) for i in range(5)]+[(i,i+5) for i in range(5)]
E=lift(base,(0,7))
L=list(ordinary(E));G=nx.Graph(E)
assert nx.is_connected(G) and not nx.is_bipartite(G) and all(d==3 for _,d in G.degree) and len(E)==30
assert len(L)==8 and not sum(s for l,s in L)


import numpy as np
Z=np.zeros((3,3,3),dtype=np.int64)
for p in it.permutations(range(3)):
 Z[p]=(-1)**sum(i>j for i,j in it.combinations(p,2))
def prep(E):
 inc=[[j for j,e in enumerate(E) if v in e] for v in range(len(E)*2//3)]
 k={(v,i):2*i+E[i].index(v) for v,I in enumerate(inc) for i in I}
 labels=[[k[v,i] for i in I] for v,I in enumerate(inc)]+[[2*i,2*i+1] for i in range(len(E))]
 steps=[]
 while len(labels)>1:
  w,i,j=min((len(set(a)^set(b)),i,j) for i,a in enumerate(labels) for j,b in enumerate(labels[:i]) if set(a)&set(b))
  a=labels.pop(i);b=labels.pop(j);d=sorted(set(a)^set(b))
  order={v:k for k,v in enumerate(sorted(set(a+b)))}
  a,b,d2=[[order[v] for v in s] for s in (a,b,d)]
  steps.append((i,j,a,b,d2));labels.append(d)
 def ft(ops,prime=0):
  stack=[Z]*len(inc)+ops
  for i,j,a,b,d in steps:
   X=stack.pop(i);Y=stack.pop(j)
   assert len(set(a)&set(b))<=12
   prod=np.einsum(X,a,Y,b,d)
   stack.append(prod%prime if prime else prod)
  return int(stack[0])
 return ft
ft=prep(E)
T=[np.array([[int(i+j==k) for i in range(3)] for j in range(3)],dtype=np.int64) for k in range(5)]
def cap(r,s,x=0):
 A=np.outer([1,x,x*x],[0,0,1])
 return A if s==0 else A.T
def lin(r,s):
 ops=[T[2]]*len(E)
 ops[r]=cap(r,s)
 assert not ft(ops)
 R=[]
 for i in range(len(E)):
  if i==r:continue
  ops[i]=T[1]
  row=[]
  for j in range(len(E)):
   if j==r:
    opsi=ops[r];ops[r]=cap(r,s,1); h=ft(ops)
    ops[r]=cap(r,s,-1);h2=ft(ops)
    ops[r]=opsi;assert h2==-h
    row.append(h)
   elif i==j:row.append(0)
   else:
    ops[j]=T[3];row.append(ft(ops));ops[j]=T[2]
  ops[i]=T[2]
  assert 3*sum(row)==2*row[r]
  R.append(row)
 return R
def getker(R,n):
 rows=[]
 piv=[]
 for a in R:
  for j,b in zip(piv,rows):
   if a[j]:a=[x*b[j]-y*a[j] for x,y in zip(a,b)]
  g=math.gcd(*a)
  if not g:continue
  a=[x//g for x in a];j=next(i for i,x in enumerate(a) if x)
  for k,b in enumerate(rows):
   if not b[j]:continue
   c=[x*a[j]-y*b[j] for x,y in zip(b,a)];g=math.gcd(*c)
   rows[k]=[x//g for x in c]
  rows.append(a);piv.append(j)
 free=[i for i in range(n) if i not in piv]
 assert all(row[i]!=0 and all(not row[k] for k in piv if k!=i) for row,i in zip(rows,piv))
 return rows,piv,free
def basis(r):
 R=lin(r,0)+lin(r,1)
 return getker(R,len(E))

def projections(r):
 rows,piv,free=basis(r)
 for vals in it.product(range(2),repeat=len(free)):
  vec=[0]*len(E)
  for i,a in zip(free,vals):vec[i]=a
  for i,row in zip(piv,rows):
   h=-sum(row[j]*vec[j] for j in free)
   if h not in (0,row[i]):break
   vec[i]=int(h!=0)
  else:yield sum(x<<i for i,x in enumerate(vec))
def connected(h):
 return bool(h) and nx.is_connected(nx.Graph([e for i,e in enumerate(E) if h>>i&1]))
prime=97
rng=np.random.default_rng(12)
def opgen(colors):
 choices=[]
 for _ in E:
  w,x,y=map(int,rng.integers(1,prime,3))
  ops=[]
  for k in range(1<<len(colors)):
   a,b=([v for i,v in enumerate(colors) if k>>i&1]+[0,0])[:2]
   z=((a+b)*y-a*b*x)%prime
   h=((a+b)*z-a*b*y)%prime
   ops.append(np.array([[w,x,y],[x,y,z],[y,z,h]],dtype=np.int64))
  choices.append(ops)
 return choices
def nonzero(r,ops,s,colors,aa):
 table=[d[sum(((a>>i)&1)<<k for k,a in enumerate(aa))] for i,d in enumerate(ops)]
 x=sum(c for a,c in zip(aa,colors) if (a>>r)&1)
 table[r]=cap(r,s,x)
 return ft(table,prime)
def alive(r,D,colors=(1,),rep=3):
 for _ in range(rep):
  ops=opgen(colors)
  D=[w for w in D if all(not nonzero(r,ops,s,colors,w) for s in (0,1))]
 return D
def first(r):
 cand=[x for x in projections(r) if connected(x)]
 print('initial',r,len(cand),flush=True)
 D=[x for x, in alive(r,[(v,) for v in cand])]
 X=[a for a in D if a>>r&1];other=[a for a in D if not a>>r&1]
 print('after',r,len(D),'X',len(X),'other',len(other),flush=True)

 return X,other
cross=[0,1,14,15]; U=[i for i in range(0,30,2) if i not in cross]; V=[i+1 for i in U]
def ctensors(ops,s):
 def half(I,b):
  inc={v:[i for i,e in enumerate(E) if v in e] for v in range(10*b,10*b+10)}
  labels={(v,i):j for j,(v,i) in enumerate((v,i) for v,edges in inc.items() for i in edges)}
  expr=[]
  for v,edges in inc.items():expr.extend([Z,[labels[v,i] for i in edges]])
  for j in I:expr.extend([ops[j][0],[labels[v,j] for v in E[j]]])
  expr.append([next(labels[v,i] for v in E[i] if v in inc) for i in cross])
  path=np.einsum_path(*expr,optimize=('greedy',1000000))[0]
  def one(x):
   for t,j in enumerate(I):expr[20+2*t]=ops[j][x>>(j-b)&1]
   # contraction is modulo prime, reduce after each step
   d=list(zip(expr[:-1:2],expr[1:-1:2]))
   for step in path[1:]:
    i,j=sorted(step,reverse=True);a,A=d.pop(i);c,C=d.pop(j)
    D=sorted(set(A)^set(C))
    assert len(set(A)&set(C))<=12
    d.append((np.einsum(a,A,c,C,D)%prime,D))
   return np.einsum(d[0][0],d[0][1],expr[-1]).reshape(-1)
  return np.array([one(x) for x in P])
 X,Y=half(U,0),half(V,1)
 for t in range(16):
  Q=np.array([[1]],dtype=np.int64)
  for j,e in enumerate(cross):Q=np.kron(Q,ops[e][t>>j&1] if e else cap(0,s,t&1))%prime
  yield X@Q@Y.T%prime

def crossfirst():
 r=0
 global P
 rows,piv,free=basis(0)
 assert len(rows)==6
 assert all(all(row[i]==0 for i in cross) for row in rows)
 assert all(all(row[i]==0 for i in U) or all(row[i]==0 for i in V) for row in rows)
 def halfsolutions(I,b):
  return [sum(1<<(i-b) for j,i in enumerate(I) if (a>>j)&1)
   for a in range(1<<len(I)) if all(sum(row[i] for j,i in enumerate(I) if (a>>j)&1)==0 for row in rows)]
 P=halfsolutions(U,0)
 assert P==halfsolutions(V,1)
 print('half',len(P),flush=True)
 val=np.ones((16,len(P),len(P)),dtype=bool)
 for _ in range(4):
  ops=opgen([1])
  for s in (0,1):
   for t,W in enumerate(ctensors(ops,s)):
    val[t]&=W==0
    for i,j in [(0,0),(1,2),(130,101),(98,280),(303,212)]:
     mask=P[i]|P[j]<<1|sum(1<<e for k,e in enumerate(cross) if t>>k&1)
     assert W[i,j]==nonzero(0,ops,s,[1],[mask])
  print('left',val.sum(),flush=True)
 D=[int(P[i]|(P[j]<<1)|sum(1<<e for k,e in enumerate(cross) if int(t)>>k&1)) for t,i,j in zip(*np.nonzero(val))]
 print('before filter',len(D),flush=True)
 D=[a for a in D if connected(a)]
 X=[a for a in D if a&1];other=[a for a in D if not a&1]
 print('after',len(X),len(other),flush=True)
 return X,other


def quick(r,pr):
 X,D=pr
 pairs=alive(r,list(it.product(X,D)),(1,7),2)
 print('pair check',r,len(X),len(D),len(pairs),flush=True)
 sols=[]
 for x in X:
  Y=[d for a,d in pairs if a==x]
  miss=[j for j in range(len(E)) if j!=r and not any(d>>j&1 for d in Y)]
  if not miss:sols.append((x,Y))
 print('remaining',len(sols),[(x,len(Y)) for x,Y in sols[:6]],flush=True)
 return sols
small=[(i,(i+1)%12) for i in range(12)]+[(10,6),(11,5),(0,3),(8,4),(7,2),(9,1)]
def orbit(E):
 H=nx.Graph(E)
 autos=list(nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
 return sorted({tuple(sorted({next(j for j,e in enumerate(E) if set(e)=={t[u],t[v]}) for t in autos})) for u,v in E})

def separate(E,r,s):
 from collections import defaultdict
 n=len(E)*2//3
 I=[j for j in range(len(E)) if j!=r]
 inc=[[j for j in I if v in E[j]] for v in range(n)]
 sign=(-1)**sum(j>r for j in inc[E[r][0]]+inc[E[r][1]])
 # terms are products of differences, with root last on both ends
 def solve(target,t):
  wants=[0 if i==r else 2 for i in range(len(E))]
  for i,d in target:wants[i]+=d
  vec=defaultdict(int);vec[0]=1;remain=[len([w for w in E[j] for i in inc[w] if i!=j])+int(E[r][s] in E[j]) for j in range(len(E))]
  for v in order:
   ops=list(it.combinations(inc[v],2))
   if v==E[r][s]:ops+=[(j,-1) for j in inc[v]]
   for a,b in ops:
    remain[a]-=1
    if b>=0:remain[b]-=1
    nxt=defaultdict(int)
    for key,w in vec.items():
     if not w:continue
     da=wants[a]-((key>>(3*a))&7)
     db=wants[b]-((key>>(3*b))&7) if b>=0 else 1
     if 0<da<=remain[a]+1 and (b<0 or 0<=db<=remain[b]):nxt[key+(1<<(3*a))]-=w
     if 0<=da<=remain[a] and 0<db and (b<0 or db<=remain[b]+1):
      if b<0:nxt[key]+=w*t
      else:nxt[key+(1<<(3*b))]+=w
    vec=nxt
    if not vec:return 0
  return sign*vec[sum(d<<(3*j) for j,d in enumerate(wants))]
 # order by vertex separation
 order=[]
 while len(order)<n:
  v=min(set(range(n))-set(order),key=lambda v:(sum(len(set(E[i])&(set(order)|{v}))==1 for i in I),v))
  order.append(v)
 def check():
  b=lin(r,s)
  for a,i in enumerate(I):
   for j in range(len(E)):
    if i==j:continue
    y=solve([(i,-1),(j,1)] if j!=r else [(i,-1)],int(j==r))
    assert y==b[a][j],(r,s,i,j,y,b[a][j])
 return check

import sys
print(sys.version.split()[0],nx.__version__,np.__version__,flush=True)
for E in (E,small):
 ft=prep(E)
 H=nx.Graph(E)
 assert nx.is_connected(H) and all(d==3 for v,d in H.degree)
 dec=list(ordinary(E))
 assert dec and sum(s for l,s in dec)==0
 print('edges, ordinary, first:',len(E),len(dec),''.join(map(str,dec[0][0])),flush=True)
 OR=orbit(E)
 assert sorted(i for o in OR for i in o)==list(range(len(E)))
 for o in OR:
  r=o[0]
  U0,V0=E[r]
  for s in (0,1):
   separate(E,r,s)()
   B=lin(r,s)
   for v in E[r]:
    h=[int(v in e) if j!=r else int(v==E[r][s]) for j,e in enumerate(E)]
    assert all(sum(x*y for x,y in zip(a,h))==0 for a in B)
  print('orbit:',o,'dim',len(basis(r)[2]),flush=True)
  assert not quick(r,crossfirst() if len(E)==30 and r==0 else first(r))
print('ok')
```
