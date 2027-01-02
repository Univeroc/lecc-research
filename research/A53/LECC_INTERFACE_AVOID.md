# 连通九圈　怎样选出一份能还原的真实外部解

2026-12-27 · 无穷递降原任务 · [连通九圈前稿](LECC_INTERFACE_CONNECTED.md)与[度二中心稿](LECC_INTERFACE_CENTRES.md)续作 · 证明、检验和代码合为本文件

## 这次解决了哪一步

上一稿能判断一份给定外色为什么失败。现在要让外面和里面**一起选**。关键是先把九圈的失败压成一个等式。删开一条直边，保留另一条直边。只要在一份合法解里让这两处的真色打破指定等式，就不怕其他端口跟着变。

前两种保证可直接检查输入，都不预设外部有多份可选真色解，也不需要删侧先有两张模板。

1. **按普通三边染色的符号选解。** 在三正则缩图中，把三条直边的普通行按相等关系分组。四种不全相同的分组中，只要有一组的正负数不相等，就能给任意三列表找到一份可还原解。一个易读的充分条件是缩图有一幅画法，其中除三条直边互相之间外，每对边的交叉次数都是偶数。这覆盖平面缩图，也允许一些非平面缩图。§4 给出非正则时的补图条件。只知道全图总符号和为零时，新判据仍可能成功。
2. **改变接法后沿整圈重选。** 在普通双色圈上，找出可能被外部两种颜色同时挤到只剩一色的边。如果去掉要拆的边后，这些位置互不相邻，便能用平行边同时控制它们。外部可以任意复杂，圈长也不受限。§6 的一族连通例中，第一种检验的全部系数都消失，第二种仍成功。
3. **从已锁住的一份真色解出发。** §7 允许同时拆多段。选一对真色，沿任意长的可交换分量改色。可交换路接到不同段的两个左端或两个右端，就能实际救回九圈。对这种换色的任意组合，还可精确判定什么时候全部失败。

**还没有解决所有连通九圈。** 符号抵消和相邻受限位置可能使判据失去保证。§6.3 显示前两种可以一起失效。尚未证明总能找出可用的真色交换，或极小坏图必有中心。§8 标出最后的缺口。上轮棱柱的四项失败结论仍成立，本轮另选出一份成功外色。

陈冯鹏宇提出借鉴强 BSD 的比较思路。这里沿用无穷递降原任务，实际采用普通分解的带符号比较、有限网格插值和路径换色，组合推导与计算由 AI 完成。未调用 BSD 定理。条件证明候选 B / V1，指定检验和换色协议的限制候选 C / V1。未独立复核、未形式化，不作首创性主张。

## 1　输入、顺序和量词

在全体有普通正常三边染色的有限无自环多重图中，每条边给恰有三种不同颜色的静态真色表 $L(e)$，平行边分身份。假设有不可按表染色的图，按同一字典序取极小者 $G$。

$$
 (J_*,|E|,D),\quad
 J_*=\sum_v\max(0,|\{L(e):e\ni v\}|-1),\qquad
 D=\sum_v\sum_{\{e,f\}\subseteq\delta(v)}(3-|L(e)\cap L(f)|).
$$

普通三色叫行号，表中元素叫真色。二者完全独立。以下所有严格下降在前两项就已确定。

**在线检查**　插值和重选先读取完整列表，在同一份离线染色中选外色，不给出在线策略。

**核定向检查**　只用局部互异、普通行的排列符号和路上贪心，不需要线图有核完美定向。

**DP 检查**　跨区复制、缺色比较和差因子使用同名真色相等。任意对应下这些等式不成立。

### 1.1　具体九圈

有三个不同的度二中心。按圈序，三段各为 $z_h a_h b_h z_{h+1}$，边记 $f_h,m_h,g_h$，下标模三。内部六点互异且异于中心，度三，另两臂为 $u_h a_h,b_h v_h$。所有远端在九点外，$u_h\ne v_h$，不同段可共享远端。每段五边同表 $T_h$，各段表允许不同。给定的普通见证中同段两外臂同行。其他边不碰这九点。

删九点和十五条边，每段在远端间放回一条同表同行直边 $e_h$，得 $H$。保留点的表与行逐项不变。$J_*(H)\le J_*(G)$，$|E(H)|=|E(G)|-12$。三条直边在同一分量，相关普通双色路可以始终在三个中心内配对。无关分量可单独由极小性取解，涉及符号时只看含三直边的分量。

**有用的普通信息。** 在同一段，两臂同行迫使 $f_h,g_h$ 同行。三个接线行在中心处两两不同，而每个接线行都要避开本段臂行，所以三个直边行不可能全同。此后只需缩图有这样一份普通见证。

### 1.2　选解协议

选一条要拆的直边 $e_i$ 和另一条 $e_j$。必要时反向读圈，使三段依次为 $j,i,k$，第 $i$ 段左臂靠第 $j$ 段。若反读须同时交换每段的左右记号。写 $u,v$ 为第 $i$ 段左右远端。保留两条直边 $e_j,e_k$，最终分别复制真色 $a,d$ 到本段两臂。拆 $e_i$ 后左、右臂真色分别为 $x,y$，不要求相同。

记 $K=H-e_i$。也使用 $K^+$，即在 $K$ 的 $u$ 处接一条新叶边 $X$，继承 $e_i$ 的表和行。$v$ 保持缺位。两张小图仍有普通见证，$J_*$ 不增，比 $G$ 分别少十三、十二条边。这里保留所有其余原边，包括可能与 $e_i$ 平行的边。若 $u,v$ 不碰其余标记且无其他内部边，这也正是前稿在 $S=\{u,v\}$ 把跨边按原端点接回的缩法。两外臂可以从完整三元表取色。

下面寻找的是一份真实的 $K$ 解及可行的 $x,y$。使用 $K^+$ 时先取得包括 $x$ 在内的一份共同解，在 $v$ 为 $y$ 选一个表内空色即可。原来给定的 $H$ 染色可以全部重选。固定新解后，所有保留原边真色一律不动。没有把旧稿任意预定的删侧模板当成能覆盖全部方案的前提。

## 2　把失败压成一个等式

若三个 $T_h$ 的交集不足两色，取极小性给出的任一 $H$ 解，逐段复制。每段三条圈边各余同一个二元表。全圈余表不可能相同，从相邻两张不同表的一侧取另一侧没有的首色，向另一方向贪心绕回即可。

否则固定一对公共色 $P$，写

$$
 T_h=P\cup\{\tau_h\},\qquad \tau_h\notin P.
$$

全同表时 $P$ 可任选，三项 $\tau_h$ 相同。设 $U=T_j\setminus\{a\},V=T_k\setminus\{d\}$。开口两臂合法后，前后两段圈边可以分别填成 $(h,h',h)$ 和 $(b,b',b)$，其中 $\{h,h'\}=U,\{b,b'\}=V$。中段令 $f=f_i,g=g_i$，还须

$$
 h\ne f,\qquad b\ne g,\qquad h\ne b.
$$

若 $x=y$，令 $f=g$ 取 $T_i\setminus\{x\}$ 中一项。若 $x\ne y$，必取 $f=y,g=x$。中边补第三色。找不到 $h,b$ 恰在 $U\setminus\{f\},V\setminus\{g\}$ 是同一单点时发生。前一种情形两种选法都失败恰在 $U=V=T_i\setminus\{x\}$。后一种失败恰在存在 $c$ 使 $U=\{y,c\},V=\{x,c\}$。这重给了[前稿 §2](LECC_INTERFACE_CONNECTED.md)的全部回填规则。

**单端必要等式。** 定义 $\phi_{ji}:T_j\to T_i$ 在 $P$ 上不动，且 $\phi_{ji}(\tau_j)=\tau_i$。回填失败必有

$$
 x=\phi_{ji}(a),\qquad y=\phi_{ki}(d). \tag{1}
$$

只证左式。若 $x=y$，由上面的表等式立得。若 $x\ne y$，则 $x\notin U$。当 $T_i=T_j$，只能 $x=a$。当 $T_i\ne T_j$ 且 $a=\tau_j$，有 $U=P$，故 $x=\tau_i$。最后若 $a\in P$，则 $y$ 只能为 $P$ 中另一色，$c=\tau_j$。因 $c\in V$ 且 $c\notin P$，必有 $\tau_k=\tau_j$。又 $x\in V\cap T_i$ 且 $x\ne y$，只能 $x=a$。右式对称。式 (1) 在一般混合表时只是必要条件。

**每一对标记边都能选一个线性方向。** 给真色全局单射编号为有理数，仍用原字母表示编号。只要

$$
 T_i=T_j\quad\text{或}\quad T_j\ne T_k, \tag{2}
$$

失败必有

$$
 x-a-\delta=0,\qquad \delta=\tau_i-\tau_j. \tag{3}
$$

第一种情形直接由 (1)。第二种若 $T_i\ne T_j$，上段已排除 $x\ne y$ 时 $a\in P$，而 $x=y$ 时 $U=V\subseteq T_j\cap T_k=P$，仍有 $a=\tau_j$。故此时失败必为 $a=\tau_j,x=\tau_i$。给定无序对，若选定方向不满足 (2)，交换 $i,j$ 即可。不能在那个不合条件的方向上直接把换名函数当成平移。

**用途。** 式 (1) 给路径重选用。式 (3) 给插值用。后者只需让一个一次因子非零，就能同时避开当前外色的全部回填障碍，不需要先取得 $a,d$ 的可行投影。

## 3　只用普通分解的选解证书

本节先设 $H$ 三正则，$|V(H)|=2r, |E(H)|=m=3r$。每点固定一份关联边顺序。遍历未命名的一因子分解 $\mathcal F$，即把普通三边染色中只差全局换行的六份算一次。各点按固定顺序读三行排列，符号之积为 $\sigma(\mathcal F)$。点数为偶数，整体换行不改此积。改变局部顺序只会给全部项乘同一个符号。

按三条标记直边的行分为五类。记各类的符号和为

- $A$，三条同行。
- $B_h$，唯独 $e_h$ 与另外两条不同行。
- $C$，三行互异。

**定理一。** 设三段有公共色对。若 $B_0,B_1,B_2,C$ 有任一非零，则任意满足 §1 的三元表都有一份 $K^+$ 解使 (3) 左端非零，其中拆边和参考边可依输入选择。于是存在能整体读回的真实 $K$ 解。若四项全零，下面的额外一条边 $l$ 仍可能给证书。

### 3.1　更细的量

选满足 (2) 的方向和 $H$ 中任意边 $l$，包括已标出的边。在 $e_i,e_j$ 不同行的分解中记第三行为 $s$，定义

$$
 W_{ij}(l)=
 \sum_{\mathcal F:\,\rho(e_i)\ne\rho(e_j)}
 \sigma(\mathcal F)
 \left([\rho(l)=\rho(e_i)]-[\rho(l)=s]\right). \tag{4}
$$

方括号表示指示量。这里 $\rho$ 取当前分解的任一命名。只要 $W_{ij}(l)\ne0$ 就能保证成功。

### 3.2　删去一个端点的两个差因子

为每条边放一个变量，$e_i$ 重用变量 $X$ 表示左臂，参考边用 $Y$，其他变量统一记 $Z_e$，允许 $Z_l=X$。把 $e_i$ 在 $v$ 的顺序放到最后，下式的 $\sigma$ 随之重算。$P_H$ 是每一点按顺序给所有前后两条边乘“后变量减前变量”的总乘积。平行边在两个端点的差因子都乘入。令 $U_1,U_2$ 为 $v$ 另两边的变量。则

$$
 Q=\frac{P_H}{(X-U_1)(X-U_2)}
$$

是 $K^+$ 的互异多项式，次数 $2m-2$。没有除以真色值，只从乘积里删因子。令

$$
 R=Q(X-Y-\delta)Z_l.
$$

**系数公式。**

$$
 \left[\prod_{e\in E(H)} Z_e^2\right]R
   =3(-1)^r W_{ij}(l). \tag{5}
$$

**证明。** 任取每变量三个不同的有理数 $D_e$。对总次数不超过 $2m$ 的多项式，左侧系数等于

$$
 \sum_{z\in\prod D_e}
 \frac{R(z)}
 {\displaystyle\prod_e\prod_{b\in D_e\setminus\{z_e\}}(z_e-b)}. \tag{6}
$$

对单变量次数 $0,1,2$ 的幂，三点插值给出的二次项系数依次是 $0,0,1$。多变量中除目标单项式外，每个出现的单项式至少一处指数小于二，故其求和为零。这就证明了 (6)，也说明常数 $\delta$ 不影响目标系数。

先把 $\delta$ 去掉，在统一网格 $\{1,2,3\}$ 上算。$Q$ 非零的赋值恰是 $H$ 的普通三边染色。理由是在 $K^+$ 中 $u$ 用全三行，$v$ 缺一行，新增叶子仅用 $X$。在原 $2r$ 个点计每行的出现次数，只有行 $X$ 的次数为奇数，故 $v$ 缺的必是 $X$。把叶边接回即得 $H$ 的染色。

对这种赋值，$P_H$ 在各点的值为相应符号乘 2。每一行出现 $r$ 次，(6) 的分母为 $(2\cdot(-1)\cdot 2)^r$。故 $P_H$ 除以该分母为 $(-1)^r\sigma$。现在再乘上 $(X-Y)Z_l/((X-U_1)(X-U_2))$。

若两条标记边同行，贡献为零。否则把 $X,Y$ 和第三行的数值写为 $\alpha,\beta,\gamma$。消去 $\alpha-\beta$ 后，在六种命名上只需求和 $Z_l/(\alpha-\gamma)$。若 $l$ 与 $e_i$ 同行，固定 $\beta$ 后互换 $\alpha,\gamma$ 的两项之和为 1。若 $l$ 与 $e_j$ 同行，两项之和为零。若为第三行，两项之和为 $-1$。三个 $\beta$ 选择给出 (5)。

**回到真色。** 现在用真正的列表编号作 $D_e$，把常数 $\delta$ 放回。若 (5) 非零，(6) 中至少一项非零。这**同一个**赋值使 $K^+$ 正常、每条边在表且 $x-a-\delta\ne0$。删侧右端贪心补 $y$，再按 §2 整体接回。无需真色命名保留普通行，$Z_l$ 也没有被预染。若需显式取解，按变量逐一把剩余加权和拆成三份，每次选非零的一份，直至得到完整赋值。此过程可能耗时指数级。

### 3.3　为什么四类有一类不抵消就够

取 $l=e_i$，得 $W_{ij}(e_i)=B_i+B_j+C$。若三对的这个量都零，则 $B_0=B_1=B_2=b$ 且 $C=-2b$。取任一合条件的方向，改用 $l=e_k$。此时 $W_{ij}(e_k)=B_j-C=3b$。若它仍为零，四类就全零。这证明定理一。换局部顺序造成的整体变号不影响任一零值判断。

还有一个混合表补充。若 $T_h$ 不全相同，选一对不同的表并按 (2) 定向。失败必有 $x=\tau_i$。用 $Q(X-\tau_i)X$ 代替 $R$，同一插值给出系数 $2(-1)^r(A+B_0+B_1+B_2+C)$，因为每种 $X$ 数值出现两次且单变量 $X^2$ 的二次项系数为一。因此混合表时，总和非零也足够。

这里没有把全图符号和非零当成必要条件。即使标记位置的四个和同时为零，§5 还会给出真正用到第四条边的例子。

## 4　从画法直接保证有一类不抵消

**推论。** 给三正则 $H$ 一幅平面上的一般位置画法。边用简单弧，交叉均为内部横截，无三重交叉，不计共同端点。若除三条标记边彼此之间外，任意两边的交叉次数为偶数，则有公共色对时定理一适用，无公共色对时直接用 §2。特别地，$H$ 平面时适用。删三条标记边后有平面画法，三条边能各自在面内画回且只相互交叉时也适用。

**证明。** 每点按逆时针循环排列取局部顺序，起点任意。对一份普通分解，令 $N$ 为相交两边不同行的交叉总数，按次数计。这里使用三次图的交叉奇偶公式，给出所需版本的证明。

$$
 \sigma=(-1)^{r+N}. \tag{7}
$$

把行 $1,2$ 的所有闭圈画成第一族曲线，行 $1,3$ 的画成第二族。行 1 上两族沿同一条窄带各走一条平行线，不互相交换位置。在每点的小圆盘内，各自把两条线头用弦连起。两族间的交数模二为零。可将第一族的自交处在避开第二族的小邻域内光滑拆开，再用每条简单闭曲线被闭路穿过偶数次来验证。

原画法每一处交叉对两族间交数贡献的奇偶恰为两行是否不同。两条行 1 的边相交时贡献两次。点 $w$ 的小圆盘内，设从行 1 开始，行序为 $1,2,3$ 时 $s_w=0$，反之为 1。行 1 的两线头逆时针先第一族后第二族时 $o_w=0$，反之为 1。两弦端点交错恰在 $s_w=o_w$，故贡献为 $1+s_w+o_w$ 模二。每条行 1 边两端的顺序相反，所以 $\sum o_w=r$。加上 $2r$ 个常数项，得到 $\sum s_w\equiv N+r\pmod 2$，即 (7)。

由画法条件，$N$ 的奇偶只看三条直边中哪些同行。因此五类各自内部都同号。§1 的普通见证属于某个不全同行的类，该类非空，符号和不为零。证毕。

**次三度情形。** 允许找一张包含 $H$ 的无自环三正则多重图 $\widehat H$，标记仍是原来的三条直边，具有所需非零符号证书。直接在 $\widehat H$ 上对新增边给任意三元表，用 §3 的多项式取一份解，再丢掉新增边和点，限制到原 $K^+$。不等式 (3) 的非零性保留。此处没有向极小性索取较大图的解。若用画法判据，需保证补后仍有一份三标记不全同行的普通见证。

一个可直接检查的补法如下。在不添交叉的若干互不相交圆盘里配齐原普通见证的缺行。各缺位须能从所属点引出一条对应行的线头到某一盘的边界，途中各自不交，也不交原图。每盘三种行的头数须同奇偶。若能将所有缺位引入同一盘，三数自动同奇偶，因为每行覆盖偶数个原点。

在一盘内反复取沿边界相邻的两头。同行时直接连为一边，其已有端点不同，因为同点不会缺两次同一行。异行时接到一个新三度点并留下第三行的线头。前者不改三数的奇偶，后者同时翻转三数的奇偶。每次都可在剩余盘边上操作，线头数严格减少，不可能只剩一个。所得普通见证保留原行，不添交叉。此充分条件未断言每幅次三度画法都能这样补齐。

## 5　总和为零、分组也为零、所有单边检验均为零

以下例子只用少数指定块的普通分解，不搜索母图。每个块是 $K_{3,3}$，左点 $L_0,L_1,L_2$，右点 $R_0,R_1,R_2$，边名如 $A_{ij}=L_iR_j$。行号按模三运算后加一。每个块只有两份未命名分解，可用 $i+j$ 和 $i-j$ 表示。固定第一行三格后，第二行只能用两种错排之一，第三行被定。交换两列把两份分解互换，并在三个左点各交换一次，故两份符号相反。

### 5.1　全图总和为零，仍可在真实混合表上取解

标出 $A_{00},A_{11},A_{22}$，这两份分解分别给出三行互异和三行全同，故 $|C|=|A|=1$ 而总和为零。三条对角边的表依次为 $123,124,125$。其他边的表为

$$
 \{1,2,3+((i+j)\bmod 3)\}.
$$

数字串在此表示颜色集合。一份真色解在对角线上用 $3,4,5$，其他边用 $(j-i)\bmod 3$。各对角端点已经用去 $1,2$，逐段复制必失败。

取 $i=1,j=0$，保留 $A_{11}$ 左端，$\delta=1,l=e_i$。按 §9 代码的字典顺序计算，右端把 $A_{11}$ 从中间移到最后使全体符号反转一次。式 (5) 的系数为 $+3$。独立于普通网格求和的另一次计算直接在九条边的真实列表网格上以有理数算出同一个 3。可选到的三段臂色为 $(1,1),(1,4),(2,2)$，圈边依次取 $(2,3,2),(4,2,1),(5,1,5)$。这里 $x=a=1$，打破的是带平移的等式 (3)。

### 5.2　五类各自全消，第四条边仍有信息

用一个新块 $B$ 替代原块的一边 $uv$。删 $uv$ 和 $B_{00}$，加 $uR_0(B)$ 与 $L_0(B)v$。两条接边在任何普通分解中必同行，因为在 $B$ 的六点上每行出现六次，内部边贡献偶数次。反过来，两块删去的边行号相同时可以拼起。按新接边占原边的局部位置，符号相乘，改顺序只差固定整体符号。

现在替代 $A_{00}$，标记依次为 $A_{01},A_{10},B_{01}$。共有 $2\cdot2\cdot2=8$ 份未命名分解，末因子是接边行对齐后另两行的两种相对命名。交换 $B$ 的左点 1 和 2，固定接边和三个标记，翻转符号，故五类各自为零。

取 $e_i=A_{01},e_j=A_{10}$，额外边 $l=B_{11}$。两标记不同行时，$A$ 只有一种未命名类型，二者正好占接边行外的两行。$B$ 的一种类型让 $B_{11}$ 与接边同行，两份相对命名在 (4) 的括号内都给 $-1$。另一类型让 $B_{11}$ 取另两行，两份分别给 $1,0$，符号与前种相反。因此 $|W_{ij}(l)|=3$。交换 $i,j$ 也有相同绝对值，混合表时可依 (2) 选方向。这个例子确实需要在三条标记之外再读信息才能用 (4)。

### 5.3　单边检验不能普遍非零

在 $A$ 中保留三条对角标记，分别用 $B,C$ 替代 $A_{12},A_{21}$。此时有 $2\cdot4^2=32$ 份未命名分解。任一额外边至多在一个新块内部。取另一个块，交换其左点 1 和 2。所有接边、标记和所查边的行号都不变，符号翻转。故五类符号和及所有方向、所有边的 (4) **同时为零**。即便额外边是接边也一样。由此也排除了只把 $Z_l$ 换成任意一次线性组合来挽救这个系数，常数项的次数又不够。

这仅是否定 §3 指定的一次因子检验的普遍性。项目[带符号 H2 稿 §§1、4](../literature/LECC_SIGNED_H2.md)已讨论固定阶比较的抵消，本处明确校准九圈的不等式和标记。§6 在同一结构上给出不靠符号的降步。没有推出图不可染，也没有排除改接、消去小割或改用其他多项式。

**这些图确在内部配对的范围。** 在以上三正则例子中，选一份标记不全同行的普通见证。两块例可取上面 $A_{01},A_{10}$ 不同的类型。给各段 $f_h,g_h$ 选不等于本段直边行的共同接线行，三段接线行互异即可。每段有两个选项，三段选项并集为三行，故有不同代表。中边取第三行。展开后的图有奇数个点，只有三个度二点，每一行覆盖偶数个点，所以在任何普通见证中每行恰缺一次。每对普通行的路端只能在这三点内配对。缩图始终连通。

## 6　不用符号，删一整圈并改接

以下仍用 §2 的公共色对。三条标记都在的分量只要求次三度。令 $C_*$ 为 $H$ 中经过 $e_i$ 而不经过 $e_j$ 的简单圈，允许平行边二圈，允许经过 $e_k$。按 §1.2 定左右，把 $C_*-e_i$ 顺着 $u$ 到 $v$ 读成一路。圈上点 $w$ 至多有一条非圈边 $h_w$，以下称外边。它可能是弦，也可能是参考边。

### 6.1　沿路安全的充分条件

对路边 $f=wt$，若两条外边存在、身份不同，且能选出

$$
 b\in L(f)\cap L(h_w),\qquad c\in L(f)\cap L(h_t),\qquad b\ne c,
 \tag{8}
$$

则将 $f$ 记入 $R$。这个判定允许多报风险，没有要求这两个色已经能在某份共同解中出现。

**定理二。** 若 $R$ 是匹配，且每条 $f\in R$ 两端的外边在同一份普通见证里同行，则必能严格下降并联合读回。特别地，若 $C_*$ 是普通双色圈，第二项自动成立。没有要求沿路各边同表或保证圈外有第二份解。

**证明。** 删掉 $C_*$ 的全部边，保留所有其他边和各原点。对 $R$ 中每条 $f=wt$，在 $w,t$ 间添两条表均为 $L(f)$ 的平行边，分别用两外边共同普通行之外的两个行号。称新图为 $M$。外边的行以及一切保留边的列表不动。$R$ 是匹配，所以新增行不冲突。端点不同，允许与既存弦平行。每个点所见的不同表集合包含于旧集合，且两倍匹配大小至多为圈长。因此

$$
 J_*(M)\le J_*(H)\le J_*(G),\qquad
 |E(M)|=|E(H)|-|C_*|+2|R|\le |E(H)|=|E(G)|-12.
 \tag{9}
$$

极小性只用来取得一份 $M$ 的真色解。从这一份解固定所有非圈边的真色，特别是 $a$。一条弦在两个位置读到的自然是同一色。每条路边 $f=wt$ 从表里删去两端已有外边色，缺外边时不删。所得集合至少有两项。

- 若 $f\notin R$，两端实际删掉两种不同的表内色会直接见证 (8)。同一条弦不能给出两个不同色。
- 若 $f\in R$，新增的两条平行边实际取得两个不同颜色，都在 $L(f)$ 内，都避开两个端点的外边色。取解后可丢掉这两条辅助边。

先从 $T_i$ 取 $x$，避开 $u$ 已有的外边色和 $\phi_{ji}(a)$，至多禁两色。循路依次用上述余表，每次再避开前一色，首步避开 $x$。到 $v$ 后从 $T_i$ 选 $y$，避开末边色和已有外边色。每步都有选择。这就得到一份共同的 $K$ 解及两臂色，也给出一份 $K^+$ 解。若 $e_k$ 在路上，用其新色为 $d$，否则读原色。由于 (1) 的左式已被打破，$d,y$ 无须预先指定。按 §2 补三段圈边，原图所有边一次还原。证毕。

整个过程中外部解只选一次。真色层可以改整条路和开口两臂，其他保留边不动。普通行层只给辅助图的两条平行边安排新行，原图的普通见证始终可原样保存。两层不用选择相同的换色路线。

### 6.2　所有单边符号检验为零时仍可严格下降

用 §5.3 的三块图，块 $A$ 取行 $1+((i+j)\bmod 3)$，另两块同样，接边用被替代边的行 1。标记依次 $A_{00},A_{11},A_{22}$，取 $i=1,j=0$。从 $L_1(A)$ 到 $R_1(A)$ 的路依次为

$$
 A_{10},A_{20},A_{22},A_{02},A_{01}.
$$

用 $A_{11}$ 闭成普通行 2 和 3 的圈。路上除 $A_{22}$ 外四边用 $456$。其余边用 $123$，另把 $B_{01},C_{12}$ 的表改为 $245,167$。圈上各外边均为表 $123$，故 $R=\{A_{22}\}$。其他块的内部列表还可任意改变而不影响 (8) 和普通见证。

代码给出的 $M$ 有 18 点 23 边，$J_*=4$，用行号作真色就是一份合法解。此处只因具体列表允许才这样取。沿路贪心后各段臂色为 $(1,1),(2,2),(2,2)$，圈边为 $(2,3,2),(1,3,1),(3,1,3)$。读回 $G$ 有 27 点 39 边，$J_*=10$。§5.3 的符号抵消仍在。

**圈可以任意长。** 将上面 $A_{10}$ 换为任意奇长度的路，沿路交替原来的两行，首末行均取原边行，列表均为 $456$。把偶数个新内点按路序两两相邻配成匹配，各添一条表 $123$、普通行 1 的平行边。这些匹配边是长圈的外边。图仍三正则，(8) 仍只标出 $A_{22}$，两个新块的翻号对称仍在。该论证不设路长和圈秩上界。

### 6.3　两种充分条件会一起失效

保留 §5.3 的简单三正则缩图，重新给表。除下列四处外都为 $123$。

$$
 L(A_{11})=124,\quad L(A_{22})=125,\quad
 L(B_{12})=167,\quad L(C_{11})=389.
$$

三条标记仍有公共对 $12$，全图无公共色。五类符号和、全部 (4) 以及 §3.3 的总和仍全为零。三正则图若作为子图放入更大三正则图，新增部分只能另成分量，两个块中仍有一个可翻号。

在**任何**经过标记的简单圈中，除 $B_{12},C_{11}$ 两条例外边外，每一边都满足 (8)。理由是普通位置的边和两外边均含 $12$，即可选不同色。若碰到一条例外外边，则所在边是 $123$，另一外边也为 $123$，用例外表中唯一的 $123$ 色，再配不同的另一色即可。两条例外在不同块内部且不碰接边端点。图简单，故同一条圈边两端的外边不可能是同一条。例外边自身的两外边都为 $123$，确实不满足 (8)。

该图二部，圈长 $n\ge4$。不含例外的圈去掉一条标记后有 $n-1$ 条风险边，超过匹配上限 $\lfloor n/2\rfloor$。若圈碰到 $q=1,2$ 个例外，又经过 $A$ 的标记，则每个被访问的新块都要用两条接边，内部还要从删边的一端走到另一端，至少三条边。故 $n\ge 5q+1$。去掉标记后有 $n-1-q>\lfloor n/2\rfloor$ 条风险边。没有一种选圈和选向会通过定理二。

**同一张图确有坏记录和好记录。** 坏记录让 $A$ 三个对角取 $3,4,5$，非对角按 $(j-i)\bmod 3$。两对接边分别用 1、2，$B,C$ 按 $1+((i+j+t)\bmod 3)$，偏移 $t$ 分别为 0、1。再把两条例外边分别改为 6、8。所有直边两端都只余对应的第三色，逐段复制失败。好记录从 §6.2 的普通行出发，只把 $A_{11},B_{12},C_{11}$ 分别改用 4、6、8。三段两臂分别同取 $1,4,2$，圈边可用 $(2,3,2),(1,2,1),(5,1,5)$。程序逐边检查两份记录和后一份还原。

这给出两个具体充分条件联合起来仍不完备的例子。它仅说明这两个检验可能都不给证书。并未证明所有选择真色的算法都失败，更未构造极小坏图。

### 6.4　旧棱柱的四项障碍怎样保留

沿用[前稿 §7](LECC_INTERFACE_CONNECTED.md)的八棱柱。两圈横边 $t$ 从位置 $t$ 到 $t+1$，下标模八。上下第 2 横边作 $e_0,e_2$，位置 0 的竖边作 $e_1$。竖边行 1，各圈横边从 0 起交替行 2、3。三标记和上下两圈第 0、7 横边表为 $123$，其余表为 $456$。

固定上下第 7 横边色为 3，第 0 横边色为 $s,t\in\{1,2\}$。若还固定直边色 $a,d$，位置 0 的两端就只余 $x=3-s,y=3-t$。旧坏记录 $(a,d,s,t)=(1,1,2,2)$ 必失败。现在保持 $d,s,t$ 和所有其余保留边，只改 $a$ 为 2。所有 $456$ 边取行号加三，开口两臂同取 1。这些选择彼此相容，给出一份实际解，圈边可取 $(1,3,1),(2,3,2),(3,2,3)$。§9 只检查这份成功还原，没有重跑原十六份证书。

更一般地，该缩图平面、三正则且标记行不全相同，§4 直接给任意三列表下的存在性。四个位置对精确描述给定外色的失败可以都必需，同时仍能另选一份成功解。这里不承诺只动一处就能处理任意列表。

## 7　从同一份锁住的真色解出发，整条路一起换

这里改变接法，允许两段甚至三段同时开口。极小性先给 $H$ 一份真色解。若逐段复制就能回填，已结束。否则三个余表相同，用这个实际的二元余表作 $P$。于是 $e_h$ 真色恰为 $\tau_h$。若三表全同，此处重新依这份解选 $P$。

拆三条直边为六条带叶端的悬边，在各自远端保持原行、原表和当前真色。记此图为 $N$，悬边以圈序记为每段左、右臂。$J_*(N)=J_*(H)$，$|E(N)|=|E(G)|-9$。这是同一份真实外色在另一张小图上的投影，不需再调用一次极小性。

### 7.1　一个固定真色对的完整判据

取一个出现的 $t=\tau_h$ 和 $p\in P$，令 $I=\{h:\tau_h=t\}$，另一公共色记 $q$。在 $N$ 当前真色为 $t,p$ 的所有边上取连通分量。这些分量是路或偶圈。分量上**每条**边的表都含 $t,p$ 才可整体互换。若要求只把这两色互换、其余边保持，则相邻的两色边必须同时换或同时不换。因此允许任取这些可换分量的子集，就已穷尽这项协议的全部合法改色。不同分量即使靠近也不冲突。下述端口均指 $I$ 中的悬边叶端，其他标记臂不在这两色里。

**定理三。** 对这份真色解和此色对，以下四种情形任一成立，便可取得一份能回填的 $N$ 解。若全都不成立，任意组合这些可换分量都不能回填。

1. 一条可换路只有一个端口，另一端是外部缺色点。
2. 一条可换路连接同一段的两端口。
3. 一条可换路接到不同段的两个左端，或两个右端。
4. 对余下的跨段异侧可换路，把从段 $h$ 右端到段 $g$ 左端的路记为有向边 $h\to g$。有两段间互为反向的两条有向边。

**充分性。** 前两种只换该路。其余两段两臂保持原色，余表都为 $P$。改变的一段至少一臂变成 $p$，已避开 §2 唯一坏对 $(t,t)$。

第三种只换该路。两段各自两臂异色。按圈序叫它们 $b,c$，其中 $b$ 紧接着通往 $c$，臂色记为 $(x_b,y_b),(x_c,y_c)$。两段的首末圈边被迫分别为 $(y_b,x_b),(y_c,x_c)$。因为两边改动的都是左臂或都是右臂，恰有 $x_b\ne y_c$，公共中心正常。各中边用 $q$，第三段首末边同取 $q$，中边取 $p$，也避开另两个中心的冲突。

第四种把两条路同时换掉。两段都改为两臂同取 $p$，剩下一段两臂未改，余表仍为 $P$。前两段余表都是 $\{t,q\}$。三张二元余表不全同，按 §2 贪心收尾。这一情形不能预设只换其中一条也成功。

**必要性。** 排除前面三条后，只需考虑第四条中的有向图。每段入度和出度都至多一，没有自环。其他可换分量不碰端口，对圈内回填无影响。再排除有向二圈，任取要交换的一批有向边，若非空，则在至多三个点上只能是一条有向路或一个有向三圈。

- 若是一条路，首段只换右臂，末段只换左臂。它们是两个两臂异色的段，必共享一个中心。沿圈从首段直接到末段时，该中心两边都被迫为 $t$。从末段直接到首段时，两边都被迫为 $p$。均失败。
- 若为有向三圈，三段原两臂都为 $t$，现在全为 $p$，三个余表仍完全一样，奇圈失败。空选也仍失败。

这证明了对该协议的充要条件。检查只需遍历真实双色分量，路长不限。判断某条路不可换必须在其上找到一条实际边缺少另一色。没有假定把普通行的交换原封搬到真色上可用。

**在极小坏图中的具体后果。** 每份 $H$ 解都须锁住，且对每个 $t$、每个 $p$ 都须避开以上四类。若 $|I|<3$，可换的端口路至多构成一条有向路，至少两只端口所在的分量必须遇到缺另一色的边。两只端口可在同一受阻分量，不能据此数出两条不同的阻挡边。若 $|I|=3$ 且所有端口分量都可换，配对只能是异侧有向三圈。这些约束落在真实解上，独立于普通双色路是否在三中心内配对。

### 7.2　全体交换失败和一次跨块交换成功

仍取 §5.3 的三块图，此处所有表均为 $123$。原缩图按 $A$ 的对角用 3、非对角用 $(j-i)\bmod 3$，接边和 $B,C$ 用 §6.3 坏记录所列行式，但**不改**两条例外边。三段左臂都接 $A$ 的左点。该真色解锁住。对 $t=3$，两种 $p$ 从左端出发读到的右端依次如下，括号是路上除悬边外的边数。

| $p$ | 第 0 段左端 | 第 1 段左端 | 第 2 段左端 |
|---|---|---|---|
| 1 | 1 右（1） | 2 右（7） | 0 右（1） |
| 2 | 2 右（1） | 0 右（1） | 1 右（7） |

两次都是有向三圈。交换 $1,2$ 不碰端口。由定理三，无论选哪一对真色，在这一份解上同时换任意多个该色对的分量都不够。这里五类和及所有 (4) 仍消失。图简单二部且同表，沿任何过标记的圈去掉标记后其余边均满足 (8)，故定理二也用不上。尽管如此，另一份真色解直接用 §6.2 的普通见证，标记色 $1,3,2$ 已可回填。

作为对照，另造一张原图，仅把第 1 段左右外臂接到的远端互换，$H$ 及上述起始真色解不变。现在 $p=1$ 时穿过 $B$ 块的七边路两端接的都是右臂。整条路和两臂一起交换，所得臂色 $(3,3),(3,1),(3,1)$，三段圈边可取 $(2,1,2),(1,2,3),(1,2,3)$。代码从实际双色分量取得这条路，并核对全部 39 边。第二个例子改变了原图接线，不是对第一张原图私自调换端点。两个同表例只用于核对机制，不靠它们主张同表图可成为坏图。

## 8　最后已证的一步、缺口与资料

### 8.1　精确停点

在保留两条直边的协议中，给 $K=H-e_i$ 任一真色解 $z$。记 $D_u(z),D_v(z)$ 是 $T_i$ 分别删掉 $u,v$ 当前占色后的集合。两个集合均非空。$u\ne v$ 且两臂最终通往不同内点，所以这份 $z$ 的实际开口记录恰为笛卡尔积 $D_u(z)\times D_v(z)$。只有在先固定**整份** $z$ 后才有这个独立性。

按 §2，若对这个固定的 $i$ 所有这样的解都不成功，必须对每份 $z$ 都有

$$
 D_u(z)=\{\phi_{ji}(z(e_j))\},\qquad
 D_v(z)=\{\phi_{ki}(z(e_k))\}, \tag{10}
$$

并且此唯一有序对真的通过 §2 给出的失败条件。反过来这也足以判定该接法的全体失败。特别地，两个端点在 $H$ 都得是度三，且另外两边都占用 $T_i$ 内的颜色。若三个拆法都全体失败，则在每份 $H$ 的锁住解里，六个端点的其余两边都得恰好占用同一对 $P$，否则拆掉相应标记就能改变至少一臂。因而两条标记若共点，此类全体失败不可能发生，另一标记色在 $P$ 外。

若三表两两不同，(2) 在两个方向都成立。指定任意一段 $i$，假如这个接法全体失败，则所有 $K$ 解都强迫 $a=\tau_j,d=\tau_k$ 和 $x=y=\tau_i$。每份 $K$ 解都可唯一接回 $H$，每份 $H$ 解限制后也回到同一类 $K$ 解。若三表相同，则 (10) 变成 $D_u=\{a\},D_v=\{d\}$，这两个等式本身并未要求 $a=d$。

§3 的证书直接否定 (10) 的全称形式，§6 的改接也产生打破它的同一份解。§7 允许突破只拆一段的协议。所有方案读回的都是完整的实际记录。若把它们投影到前稿相应的端口条件，须开放本次使用的全部实际选项。没有断言任意旧的两套模板或预先指定的接法都可行。

**过不去的具体一步。** 在三标记分离于不同端点、局部符号和抵消、每条可选圈都不通过 §6 的情况下，未能证明某个开口图必有一份解打破 (10) 或其余表失败条件。若从真色解直接出发，也未能排除每份锁住解里所有可换路都受 §7 的端口限制。§7.2 中一份解对所有单色对交换都失败，另一份解却成功，所以不能把这里的“一份”换成“每份”。继续逐个试有限步改色不能补这个量词。到此停止，不扩大圈秩、不扩母图枚举、不重跑旧证书。

本稿没有证明一般连通九圈必可消去，没有从一般极小性推得必有这种九圈或任意合格中心，没有解决一般静态列表边染色猜想。

### 8.2　查新范围与实际采用的方法

本轮推导前查了 [arXiv 美式拼写](https://arxiv.org/search/?query=%22list+edge+coloring%22&searchtype=all)、[英式拼写](https://arxiv.org/search/?query=%22list+edge+colouring%22&searchtype=all)、[Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring)、[英式](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)，另查预染延伸、列表 Kempe 交换、列表打包与灵活性、Alon–Tarsi、Penrose 和带符号一因子分解。读到 Palomar 修订 4680。部分 PDF 初次连接中断，重取后读到下列原文。检索范围内没有找到一般静态解答或直接覆盖本题所有连通九圈的结果。搜索和项目索引本身不作证明。

- **已发表背景。** [Alon 的 Combinatorial Nullstellensatz](https://doi.org/10.1017/S0963548398003411)作为书目背景。实际使用的是 [Schauz 原稿定理 1](https://arxiv.org/pdf/1705.00484)的定量网格等式，也对照 [Hefetz 的多项式方法原稿](https://arxiv.org/pdf/0911.2099)。§3.2 已逐单项式重证本处的有理数版本。
- **预印本与适用条件。** [Jafari 原稿命题 2.2](https://arxiv.org/pdf/2608.22895)对偶数阶简单正则一类图联结总符号和与多项式系数，文稿的完全图族结论按预印本主张看待。§3 改为删一个端点的两因子，按标记行分组重算，覆盖这里的平行边。[Carpentier 原稿定理 7 前后的交叉符号](https://arxiv.org/pdf/1009.2446)启发 §4，本文另用平面交数证明与局部排列号的关系。没有将平面公式直接套在任意非平面图上。
- **为什么没有直接引用换色或打包保证。** [Cranston 原文](https://arxiv.org/pdf/2110.06191)研究列表合法的 Kempe 交换，所读平面大度定理有 $\Delta\ge9$ 等条件。[次三度普通换色](https://arxiv.org/abs/1005.2248)涉及四个普通色，[预染延伸](https://arxiv.org/abs/1709.04027)有平面和表长条件。[列表打包](https://arxiv.org/pdf/2110.05230)研究多份互不相交的列表着色，[灵活性](https://arxiv.org/pdf/2211.09048)研究满足一定比例的请求。这些结果均未给本题三元表下一份解同时避开所有禁串。§7 实际使用整条分量在表内才交换的条件，自证端口判据。另核对[核定向](https://arxiv.org/abs/1508.01820)和 [DP 差异](https://arxiv.org/abs/1705.04883)。
- **源码与复核层次。** 所读[静态 Lean 题面](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean)末尾有占位，[R3 归约](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/wpc-list-edge-colouring-conjecture.R3.lean)仍有 H1、H2 前提。[在线反例源码](https://raw.githubusercontent.com/truth-mines/online-list-edge-colouring-counterexample/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)的 G8 结论区分静态三色和在线四色。仅核读文本，未重编外部 Lean。下节是本稿作者自查，没有第三方独立复现或形式化验收。

## 9　可复算的有限检查

把本文唯一的 Python 代码块保存为一个文件，使用 Python 3.11 标准库直接运行，保持断言开启。程序不读任何项目文件。下列结果来自抽出本文代码块在临时目录执行。每行 lift 的三元组顺次是点数、边数、$J_*$，随后是臂色与圈边色。cap 的三元组是辅助图 $M$ 的同一统计。

- 固定公共对为 $12$，另三个符号覆盖三项 $\tau$ 的相等关系。直接试填九条圈边，共 2187 个表和端色输入，87 个失败均满足 §2 的必要等式。这是局部检查。
- 对指定的一个、两个、三个块，按拉丁方和两边割组合普通见证，逐份算符号。另在一个混合表例的真色网格上重新求有理数系数。未以有限算例代替 (5) 的证明。
- §6.2 验证给定接法、真色解及全图还原。§6.3 检验每条边两端任选外边时的 (8)，两种直边解和后一份读回。所有圈的排除靠手证。§7.2 检查两对真色的端口路、每对三条路的全部子集，以及另一接线下沿七边路的完整读回。棱柱只查本轮成功解。
- 未枚举母图、未检查任意大的补图或路径、未证明总能找到证书。这些脚本自查不计为独立复核。

~~~text
mixed coordinate test 2187 87
K33 {'A': -1, 'B0': 0, 'B1': 0, 'B2': 0, 'C': 1}
two blocks 8 {'A': 0, 'B0': 0, 'B1': 0, 'B2': 0, 'C': 0} probe -3
three blocks 32 {'A': 0, 'B0': 0, 'B1': 0, 'B2': 0, 'C': 0} nonzero probes 0
real-grid coefficient 3
lift (15, 21, 11) arms [(1, 1), (1, 4), (2, 2)] inside ((2, 3, 2), (4, 2, 1), (5, 1, 5))
lift (27, 39, 10) arms [(1, 1), (2, 2), (2, 2)] inside ((2, 3, 2), (1, 3, 1), (3, 1, 3))
cap (18, 23, 4) risk ['A22']
arms at 1 [('A00', 'A11', 1), ('A11', 'A22', 7), ('A22', 'A00', 1)]
lift (27, 39, 0) arms [(3, 3), (3, 1), (3, 1)] inside ((2, 1, 2), (1, 2, 3), (1, 2, 3))
arms at 2 [('A00', 'A22', 1), ('A11', 'A00', 1), ('A22', 'A11', 7)]
limit: lock and success, exceptions ['B12', 'C11']
lift (27, 39, 11) arms [(1, 1), (4, 4), (2, 2)] inside ((2, 3, 2), (1, 2, 1), (5, 1, 5))
lift (25, 36, 8) arms [(2, 2), (1, 1), (1, 1)] inside ((1, 3, 1), (2, 3, 2), (3, 2, 3))
PASS
~~~

~~~python
# Python 3.11, standard library, assertions on. No archive or previous script.
from itertools import product,permutations
from collections import defaultdict, Counter
from fractions import Fraction

if not __debug__: raise RuntimeError("keep assertions enabled")
T=frozenset((1,2,3))
other=frozenset((4,5,6))
P=frozenset((1,2))

def fill(L,arms):
    ways=[]
    for S,(x,y) in zip(L,arms):
        ways.append([(f,m,g) for f,m,g in product(S,repeat=3)
                     if len({x,f,m})==len({y,m,g})==3])
    return next((w for w in product(*ways)
                 if all(w[i-1][2]!=w[i][0] for i in range(3))),None)

def test_filter():
    count=bad=0
    for i,j,k in product((3,4,5),repeat=3):
        L=[P|{j},P|{i},P|{k}]
        for a,d,x,y in product(L[0],L[2],L[1],L[1]):
            count+=1
            if fill(L,[(a,a),(x,y),(d,d)]) is not None: continue
            bad+=1
            assert x==(i if a==j else a)
            assert y==(i if d==k else d)
            if i==j or j!=k:
                assert x-a==(i-j)
            if i!=j and j!=k:
                assert (x,a)==(i,j)
    print("mixed coordinate test",count,bad)

def block(h):
    return {h+str(i)+str(j):((h,0,i),(h,1,j))
            for i,j in product(range(3),repeat=2)}

def latin(h):
    return [{h+str(i)+str(j):1+(s[i]+d*j)%3
             for i,j in product(range(3),repeat=2)}
            for s,d in product(permutations(range(3)),(1,2))]

def insert(A,solutions,e,h):
    B=block(h)
    f=h+"00"
    u,v=A[e]
    x,y=B[f]
    left,right=h+"L",h+"R"
    G=A|B|{left:(u,y),right:(x,v)}
    del G[e],G[f]
    out=[]
    for z,b in product(solutions,latin(h)):
        if z[e]!=b[f]: continue
        c=z|b|{left:z[e],right:z[e]}
        del c[e],c[f]
        out.append(c)
    return G,out

def inc(G):
    adj=defaultdict(list)
    for e,(u,v) in G.items():
        assert u!=v
        adj[u].append(e)
        adj[v].append(e)
    return adj

def verify(G,L,r,z):
    assert G.keys()==L.keys()==r.keys()==z.keys()
    assert all(len(L[e])==3 and z[e] in L[e] and r[e] in T for e in G)
    A=inc(G)
    for es in A.values():
        for g in (r,z):assert len({g[e] for e in es})==len(es)
    return len(A),len(G),sum(len({L[e] for e in es})-1 for es in A.values())

def sign(rows):
    return (-1)**sum(a>b for j,a in enumerate(rows) for b in rows[j+1:])

def statistics(G,sol,marks):
    adj=inc(G)
    assert len({tuple(c[e] for e in G) for c in sol})==len(sol)
    S=Counter()
    W=Counter()
    for c in sol:
        s=1
        for es in adj.values():
            w=[c[e] for e in sorted(es)]
            assert set(w)==T and len(w)==3
            s*=sign(w)
        a=[c[e] for e in marks]
        typ="C" if len(set(a))==3 else ("A" if len(set(a))==1 else
            "B"+str(next(j for j in range(3) if a.count(a[j])==1)))
        S[typ]+=s
        for i,j in permutations(marks,2):
            if c[i]==c[j]: continue
            third=6-c[i]-c[j]
            for f,t in c.items():
                W[i,j,f]+=s*((t==c[i])-(t==third))
    assert all(v%6==0 for v in list(S.values())+list(W.values()))
    return {key:S[key]//6 for key in ("A","B0","B1","B2","C")}, {
        key:v//6 for key,v in W.items() if v}

def signs():
    base=block("A")
    names=["A00","A11","A22"]
    S,W=statistics(base,latin("A"),names)
    assert sum(S.values())==0 and abs(S["C"])==1 and abs(S["A"])==1
    print("K33",S)
    # Independent interpolation for one opened end at the 3 x 3 grid:
    # for each full colouring the removed two factors are exactly N(X).
    a,b=names[:2]
    f=names[2]
    for probe in (a,f):
        total=Fraction(0)
        A=inc(base)
        for c in latin("A"):
            sg=1
            for es in A.values():sg*=sign([c[e] for e in sorted(es)])
            X=c[a]
            den={1:2,2:-1,3:2}[X]
            total+=Fraction(sg*(X-c[b])*c[probe],den)
        assert total==3*W.get((a,b,probe),0)
    H,z=insert(base,latin("A"),"A00","B")
    S,W=statistics(H,z,["A01","A10","B01"])
    assert not any(S.values())
    assert abs(W["A01","A10","B11"])==3
    print("two blocks",len(z)//6,S,"probe",W["A01","A10","B11"])
    J,c=insert(base,latin("A"),"A12","B")
    J,c=insert(J,c,"A21","C")
    S,W=statistics(J,c,names)
    assert not any(S.values()) and not W
    print("three blocks",len(c)//6,S,"nonzero probes",len(W))
    return J,c[0],names

def restore(H,L,r,names,outer,x,y):
    j,i,k=names
    assert set(outer)==set(H)-{i}
    K={e:uv for e,uv in H.items() if e!=i}
    verify(K,{e:L[e] for e in K},{e:r[e] for e in K},outer)
    arms=[(outer[j],)*2,(x,y),(outer[k],)*2]
    return restore_all(H,L,r,names,{e:t for e,t in outer.items() if e not in names},arms)

def restore_all(H,L,r,names,outer,arms):
    assert set(outer)==set(H)-set(names)
    Q=fill([L[e] for e in names],arms)
    assert Q is not None
    G={e:t for e,t in H.items() if e not in names}
    lists={e:L[e] for e in G}
    R={e:r[e] for e in G}
    z={e:outer[e] for e in G}
    s=next(s for s in permutations((1,2,3)) if all(s[l]!=r[e] for l,e in enumerate(names)))
    for l,e in enumerate(names):
        u,v=H[e]
        a,b=("a",l),("b",l)
        ends=[(u,a),(b,v),(("z",l),a),(a,b),(b,("z",(l+1)%3))]
        rows=[r[e],r[e],s[l],6-r[e]-s[l],s[l]]
        for h,uv in enumerate(ends):
            g=("internal",l,h)
            G[g]=uv
            R[g]=rows[h]
            lists[g]=L[e]
            z[g]=(arms[l]+Q[l])[h]
    res=verify(G,lists,R,z)
    assert len(G)==len(H)+12 and Counter(map(len,inc(G).values()))[2]==3
    print("lift",res,"arms",arms,"inside",Q)
    return res

def mixed():
    H=block("A")
    n=["A00","A11","A22"]
    L={e:P|{3+(int(e[1])+int(e[2]))%3} for e in H}
    for e,t in zip(n,(3,4,5)):L[e]=P|{t}
    lock={e:(3+int(e[1]) if e in n else (int(e[2])-int(e[1]))%3) for e in H}
    r=latin("A")[0]
    verify(H,L,r,lock)
    assert fill([L[e] for e in n],[(lock[e],)*2 for e in n]) is None
    # X on A11 retained at its left end. Compute the real-grid sum, not SAT.
    i,j="A11","A00"
    v=H[i][1]
    adj=inc(H)
    adj[v].remove(i)
    total=Fraction(0)
    witness=None
    for word in product(*(sorted(L[e]) for e in H)):
        z=dict(zip(H,word))
        weight=(z[i]-z[j]-1)*z[i]
        for es in adj.values():
            for l,g in enumerate(sorted(es)):
                for e in sorted(es)[:l]:weight*=z[g]-z[e]
            if not weight:break
        if not weight:continue
        den=1
        for e,t in z.items():
            for c in L[e]-{t}:den*=t-c
        total+=Fraction(weight,den)
        if witness is None:
            x=z[i]
            y=min(L[i]-{z[h] for h in adj[v]})
            witness=({e:c for e,c in z.items() if e!=i},x,y)
    assert abs(total)==3
    print("real-grid coefficient",total)
    restore(H,L,r,n,*witness)

def cap(H,r,n):
    path=["A10","A20","A22","A02","A01"]
    cycle=path+["A11"]
    assert all(r[e] in (2,3) for e in cycle)
    L={e:(other if e in path and e!="A22" else T) for e in H}
    # Some genuine internal list changes in both attached blocks.
    L["B01"]=frozenset((2,4,5))
    L["C12"]=frozenset((1,6,7))
    ext=set(H)-set(cycle)
    adj=inc(H)
    def spoke(v):
        e,=ext.intersection(adj[v])
        return e
    risk=[]
    for e in path:
        u,v=H[e]
        if any(a!=b for a in L[e]&L[spoke(u)] for b in L[e]&L[spoke(v)]):
            risk.append(e)
    assert risk==["A22"]
    K={e:H[e] for e in ext}
    R={e:r[e] for e in ext}
    lists={e:L[e] for e in ext}
    for h in (2,3):
        K[h]=H["A22"]
        R[h]=h
        lists[h]=T
    z=R.copy()
    statsK=verify(K,lists,R,z)
    out={e:z[e] for e in ext}
    start,end=H["A11"]
    forbid=out["A00"]
    x=min(T-{forbid,out[spoke(start)]})
    cur,prev=start,x
    for e in path:
        nxt,=set(H[e])-{cur}
        A=L[e]-{out[spoke(cur)],out[spoke(nxt)]}
        assert len(A)>=2
        out[e]=prev=min(A-{prev})
        cur=nxt
    assert cur==end
    y=min(T-{prev,out[spoke(end)]})
    statsG=restore(H,L,r,n,out,x,y)
    assert statsK[2]<=statsG[2] and statsK[1]<statsG[1]
    print("cap",statsK,"risk",risk)

def limit(H,r,n):
    L={e:T for e in H}
    L.update(A11=P|{4},A22=P|{5},B12=frozenset((1,6,7)),C11=frozenset((3,8,9)))
    special={"B12","C11"}
    assert not set.intersection(*(set(t) for t in L.values()))
    incs=inc(H)
    assert len({frozenset(pair) for pair in H.values()})==len(H)
    assert all(u[1]==0 and v[1]==1 for u,v in H.values())
    for e,(u,v) in H.items():
        # Treat every choice of one off-cycle edge at each end.
        for a,b in product(set(incs[u])-{e},set(incs[v])-{e}):
            risk=a!=b and any(s!=t for s in L[e]&L[a] for t in L[e]&L[b])
            assert risk==(e not in special)
    # A straight, locked H solution. At the old A12, A21 the rows are 1,2.
    z={}
    for e in H:
        if e in n:z[e]=3+n.index(e)
        elif e.endswith(("L","R")):z[e]=1 if e[0]=="B" else 2
        elif e.startswith("A"):z[e]=(int(e[2])-int(e[1]))%3
        else:z[e]=1+(int(e[1])+int(e[2])+(e[0]=="C"))%3
    z.update(B12=6,C11=8)
    verify(H,L,r,z)
    assert fill([L[e] for e in n],[(z[e],)*2 for e in n]) is None
    arcs(H,r,n,z)
    z=r.copy()
    z.update(A11=4,B12=6,C11=8)
    verify(H,L,r,z)
    x=z.pop("A11")
    print("limit: lock and success, exceptions",sorted(special))
    restore(H,L,r,n,z,x,x)

def arcs(H,r,n,lock):
    L={e:T for e in H}
    z=lock.copy()
    for e in n:z[e]=3
    z.update(B12=1,C11=1)
    verify(H,L,r,z)
    assert fill([T]*3,[(3,3)]*3) is None
    # On the original exterior, follow each p,3 path from the left.
    adj=inc(H)
    for p in (1,2):
        paths=[]
        for e in n:
            start,end=H[e]
            w=start
            last=e
            path=[]
            while True:
                f,=[f for f in adj[w] if f!=last and z[f] in (3,p)]
                if f in n:break
                assert f not in path
                path.append(f)
                w,=set(H[f])-{w}
                last=f
            assert w==H[f][1] and f!=e
            paths.append((e,f,path))
        assert {b for a,b,g in paths}==set(n)
        assert len(set.union(*(set(g) for a,b,g in paths)))==sum(len(g) for a,b,g in paths)
        print("arms at",p,[(a,b,len(g)) for a,b,g in paths])
        for bits in product((0,1),repeat=3):
            arms={e:[3,3] for e in n}
            for (a,b,g),bit in zip(paths,bits):
                if bit:arms[a][0]=arms[b][1]=p
            assert fill([T]*3,[arms[e] for e in n]) is None
        if p!=1:continue
        # Reverse only the second segment's attachment in a new G.
        e,f,path=next(k for k in paths if k[0]=="A11")
        assert f=="A22" and "BL" in path and "BR" in path
        J=H.copy()
        J[e]=H[e][::-1]
        # In this example the two changed arms are both right arms.
        exterior={g:(4-z[g] if g in path else z[g]) for g in H if g not in n}
        restore_all(J,L,r,n,exterior,[(3,3),(3,1),(3,1)])

def prism():
    H,L,r,z={},{},{},{}
    names=[(0,2),("v",0),(1,2)]
    for k in range(8):
        e=("v",k)
        H[e]=((0,k),(1,k))
        L[e]=T if k==0 else other
        r[e]=1
        if k!=0:z[e]=4
        for h in (0,1):
            e=(h,k)
            H[e]=((h,k),(h,(k+1)%8))
            L[e]=T if k in (0,2,7) else other
            r[e]=2+k%2
            z[e]={0:2,2:2-h,7:3}.get(k,r[e]+3)
    restore(H,L,r,names,z,1,1)

if __name__=="__main__":
    test_filter()
    H,r,n=signs()
    mixed()
    cap(H,r,n)
    limit(H,r,n)
    prism()
    print("PASS")

~~~
