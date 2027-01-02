# 陶哲轩如何越过奇偶障碍，列表边染色能借哪一步

2026-12-30　沿用概率方法的讨论。陈冯鹏宇提出比较陶哲轩的熵方法与绕开奇偶障碍的先例。文献整理、两端口条件估计与例子由 AI 完成。后两项仅为内部自查 V1，未独立复核或经 Lean 验收。不主张首创。一般静态列表边染色猜想仍未由此证明。

**判断。** 最值得借的是陶哲轩怎样把一个强迫关系变成许多可以分别检验的相关性，以及他怎样说明这些相关性不能在每个尺度都很强。离我们最近的成功先例则是 Dinitz 猜想。奇数阶时原来的带符号和恒为零，Galvin 仍然证明了所有阶。一次统计量失效，对猜想真假本身提供的信息很少。

- [陶哲轩原证明](#tao)　熵到底做了什么
- [九个文献先例](#cases)　哪些突破了筛法障碍，哪些改用了更强的结构
- [与三模块和两端口对照](#test)　一条能计算的条件估计及其代价
- [反向检验](#limits)　为什么反复复制和低平均互信息还不够
- [来源范围](#sources)　新稿、代码和核验状态

<a id="tao"></a>
## 1　陶哲轩处理的是哪道墙

数论中的 Liouville 函数是 $\lambda(n)=(-1)^{\Omega(n)}$，$\Omega$ 按重数计算素因子。经典筛法掌握大量整除计数，仍可能不能有效区分素因子个数的奇偶。所谓奇偶障碍有明确的方法范围。它没有断言所有数学方法都看不见奇偶性。[陶哲轩的筛法说明](https://terrytao.wordpress.com/2007/06/05/open-question-the-parity-problem-in-sieve-theory/)和[一般障碍构造](https://terrytao.wordpress.com/2014/11/21/a-general-parity-problem-obstruction/)讨论了这一区别。

陶哲轩 2015 年发稿、2016 年发表的[对数平均二点 Chowla 与 Elliott 论文](https://doi.org/10.1017/fmp.2016.6)在摘要中明确提到突破这个问题的奇偶障碍。以最简单的移位为例，结论是

$$
\sum_{n\le x}\frac{\lambda(n)\lambda(n+1)}n=o(\log x).
$$

[作者稿定理 1.2](https://arxiv.org/pdf/1509.05422#page=3)还允许两个不成比例的线性式和增长的对数窗口。该文没有去掉权重 $1/n$，没有证明整数孪生素数猜想。这里说的是这篇论文的范围。后续线索另列在 §5。

### 从反设到矛盾的四步

1. **把一个相关性转到许多尺度。** 若相邻两项相关很强，利用 $\lambda(pn)=-\lambda(n)$，两个负号抵消，可把它传到间距为素数 $p$、起点被 $p$ 整除的两项。对数权重使变量伸缩后的比较代价可控。这是数论输入。
2. **明确要分离的两种信息。** 取按对数权重抽到的起点 $n$。简化版的 $X_H$ 是长度 $H$ 的正负号窗口，$Y_H$ 是 $n$ 对一批素数的余数，由它决定哪些位置带有整除条件。二者共享 $n$，不能先当独立。一般 Elliott 版本的 $X_H$ 还包括离散化后的乘法函数值。
3. **选到一个好尺度。** 固定素数集合后，知道 $Y_H$ 就能算出所有平移窗口对应的余数。连续看 $r$ 个窗口，这份余数信息只需记一次。窗口分布又近似平移不变。作者稿[式 (3.12) 和引理 3.2](https://arxiv.org/pdf/1509.05422#page=21)给出的关键比较是
   $$
   \frac{\mathrm H(X_{rH})}{rH}
   \le \frac{\mathrm H(X_H)}H-\frac{I(X_H;Y_H)}H+O(1/r).
   $$
   若每个尺度都损失足够多的单位长度熵，迭代后会与熵非负矛盾。选到的某个 $H$ 满足 $I(X_H;Y_H)\le H/(\log H\,\log\log\log H)$。这个量仍可很大，关键是比所用素数数目小一阶。没有得到两个变量完全独立。
4. **在该尺度上完成消去。** 引理 3.3 与 3.5 用弱均匀性和 Hoeffding 集中估计，在所研究的加权和里把整除指示近似换成 $1/p$。随后还要用圆法、素数限制性估计和 Matomäki–Radziwiłł–Tao 的短区间估计。独立模型中的坏偏差概率要足够小，才能负担前一步仍然存在的相关性。

[陶哲轩本人对式 (4) 至 (5) 的讲解](https://terrytao.wordpress.com/2015/09/18/the-logarithmically-averaged-chowla-and-elliott-conjectures-for-two-point-correlations-the-erdos-discrepancy-problem/)尤其清楚。他保留了两个符号的乘积，只对整除掩码求平均。对我们来说，这比“让分布更均匀”具体得多。

<a id="cases"></a>
## 2　九个先例与一条后续路线

前三列是文献范围，最后一列是对项目的判断。编号只用来查阅本表。

### 直接面对素因子奇偶障碍

| 工作 | 完成了什么 | 新加入的关键信息 | 对列表边染色的提示 |
|---|---|---|---|
| 1　Friedlander–Iwaniec，1998 | [渐近筛](https://arxiv.org/abs/math/9811186)与[应用](https://arxiv.org/abs/math/9811185)，证明 $a^2+b^4$ 型素数无穷多并给出渐近式 | 在经典余项条件之外加入双线性估计，应用篇利用高斯整数分解验证所需消去 | 先说清单项计数丢了哪种相互作用，再证明包含该相互作用的估计 |
| 2　Heath-Brown，2001 | [无穷多个 $x^3+2y^3$ 型素数](https://doi.org/10.1007/BF02392715) | 三次域中的算术结构和新的 Type II 双线性估计。原文 §2 特别说明之前筛法的条件不能照搬 | 类比成功要逐条补齐新对象的结构条件 |
| 3　Tao，2016 | [对数平均二点 Chowla 及 Elliott 型结论](https://doi.org/10.1017/fmp.2016.6) | 乘法性把坏相关传到多个尺度，熵递减选尺度，集中与解析估计排除坏相关 | 先找能反复传递的强迫关系 |
| 4　Tao–Teräväinen，2019 | [奇数个因子的对数平均 Chowla](https://doi.org/10.1215/00127094-2019-0002)，见[原稿定理 1.1 与 §3](https://arxiv.org/abs/1708.02610) | 改进熵递减，取得足够多的好尺度，再分析相关序列的周期结构和乘积函数的非拟态性 | 多尺度之后仍需分类可能保留下来的结构。这里的“奇数阶”指相乘的项数 |
| 5　Sawin–Shusterman，2022 | [有限域多项式环的 Chowla 与孪生不可约多项式](https://annals.math.princeton.edu/2022/196-2/p01)，有限域须满足相应大小与特征条件 | 在特定子空间上把 Möbius 符号转写为特征标，再用几何估计。见[原稿定理 1.1、1.3](https://arxiv.org/abs/1808.04001) | 若符号能在一个合法的变化族上被精确表达，可保留符号计算。函数域的结论不移植到整数 |

**同一目标的另一路径。** [Helfgott–Radziwiłł](https://arxiv.org/abs/2103.06853)直接控制整除图算子减去平均算子的谱，在大部分点上建立局部扩张。[Pilatte，JAMS](https://doi.org/10.1090/jams/1084)继而将对数平均二点和的界改进至 $O((\log x)^{1-c})$，$c>0$。值得注意的是被控制的算子正是与相关和相连的那个。项目中母图或单色支撑图的扩张，尚未给出合法改色之间的混合估计。

### 相关的证明先例，障碍的定义各不相同

| 工作 | 完成了什么 | 怎样处理障碍 | 适用边界 |
|---|---|---|---|
| 6　Tao，2016 | [Erdős discrepancy 问题](https://doi.org/10.19086/da.609)，每个正负号序列在齐次等差数列上的偏差无界 | 先由 Fourier 归约得到随机完全乘法函数，再用对数平均 Elliott 结论逼出特殊结构，最后排除 | 熵递减在上游。此例说明一个平均定理怎样借助额外的刚性论证解决全称问题 |
| 7　Alon–Tarsi，1992，Galvin，1995 | [前者第 132 页](https://doi.org/10.1007/BF01204715)的带符号判据遇到精确抵消，[后者](https://doi.org/10.1006/jctb.1995.1011)证明二部多重图的列表边染色定理，覆盖所有阶 Dinitz 猜想 | 从拉丁方带符号总和换到二部两岸的相反偏好、稳定匹配和核 | 与我们最近。此处是证书抵消。非二部图缺少这套全局两岸规则 |
| 8　Edmonds，1965 | [一般图匹配多面体](https://doi.org/10.6028/jres.069B.013)和[花算法](https://doi.org/10.4153/CJM-1965-045-4) | 给分数匹配补上所有奇集不等式。算法遇到特定交替奇圈时收缩并可展开 | 单色匹配能精确描述。多种颜色仍须共用一份逐边分配 |
| 9　Jie Han，2017 | [稠密一致超图完美匹配判定](https://doi.org/10.1090/tran/6999)，[原稿定理 2.6](https://arxiv.org/abs/1409.5931) | 识别顶点分区上的整数格障碍，先修正剩余计数所属的陪集，再通过吸收法完成匹配 | 固定 $k\ge3$、充分大、最小余度至少 $n/k$，结构判据另须排除例外族。不能把一般稀疏边染色直接套进去 |

**为什么首推第 7 个。** 在 $n\times n$ 方阵每格给 $n$ 元表，需每行每列互异。这正是 $K_{n,n}$ 的列表边染色。给每个拉丁方赋予所有行、列排列符号的乘积。交换两行保持行符号总积，却让每列符号翻转。奇数 $n>1$ 时每个拉丁方和换行后的伙伴抵消。总和为零与可行解数量为零是两件事。Galvin 利用普通边染色在左右两岸反向排序，使每个诱导子问题有稳定匹配可用。这一先例直接回答了“出现完美抵消是否意味着猜想为假”。

<a id="test"></a>
## 3　放回我们自己的问题

**在线检查。** 下文先读完静态列表，再选分割、抽样与右侧的可行集合。不能对自适应来色使用。  
**核定向检查。** Galvin 只作二部先例，下面的判据不假设一般图存在指定出度的核完美定向。  
**DP 检查。** 每条内部边在两端贡献同一个真实色的单位向量。任意对应着色中两端可能不同，模二消去这一步会失效。

### 3.1　三模块例子里，熵究竟能看见什么

[原稿 §7](../A53/LECC_MISSES_JOINT.md)的三模块特例已做过[内部复核](../AUDIT_LOG.md)。令 $B_i$ 为第 $i$ 个模块是否出现缺陷。两种抽样分别在以下集合均匀分布。

| 抽样 | 四种等可能结果 | 全成功概率 | 三位总熵 | $\mathbb E(-1)^{B_1+B_2+B_3}$ |
|---|---|---:|---:|---:|
| 甲 | 000、011、101、110 | $1/4$ | 2 比特 | $+1$ |
| 乙 | 111、100、010、001 | 0 | 2 比特 | $-1$ |

任意单个模块熵为 1 比特，任意一对的联合熵为 2 比特，全部三个的联合熵也是 2 比特。两边甚至都有 $I(B_3;B_1,B_2)=1$ 比特。知道头两个就能确定第三个，可是一边要求第三个取异或，另一边要求它取异或的反值。对这三个原变量的所有子集取熵，无法读出方向。带符号乘积却能区分两者。

同样地，入口 $X$ 均匀、出口 $Y$ 由一个置换决定时，无论恒等还是循环，都有 $I(X;Y)=\log_2 k$。所以单纯追求“两端尽量独立”会误伤允许恒等传递的正常结构。例如常表满度块内部点数为偶数时，两端必须同色。

### 3.2　保留真实奇偶，再检验关联强度

对照[两端口待证目标](LECC_PROOF_BLUEPRINT_2026-12-30.md#d4)。给定静态 $k$ 元表，$k\ge3$，两条端边有相同表 $P=[k]$，连到两个不同的内部点，内部满度且有普通边染色使端边同行。指定循环 $\sigma=(1\,2\,\dots\,k)$。已知每个 $(i,\sigma(i))$ 都有完整解，希望得到至少一个 $Y\ne\sigma(X)$ 的真实解。下文是这个目标的充分判据，未从上述输入普遍推出它。

把内部顶点切成含入口的左侧与含出口的右侧。每条跨边在两侧各留一份同表的半边，拼合时必须逐条同色。下面用 $\oplus$ 表示模二相加，对全体实际颜色用单位向量 $e_c$。

- 只在左侧抽一份合法染色，入口 $X$ 均匀。令 $D$ 是所有左侧内部顶点已用色集合的指标向量之异或。还可记录边界信息 $T$，例如一部分有编号跨边的颜色。令 $Z=(D,T)$。
- 对每个 $t$，给一个集合 $F(t)$，包含所有边界记录为 $t$ 的合法右侧染色的已用色异或向量。可用上界集合，也可让 $T$ 为空。$T$ 必须由两侧相同的跨边向量算出。这里不要求右侧与这份左解已经拼合。
- 记 $p$ 为左解确有至少一份右解能在跨边上逐条相合的概率，允许任意出口。定义
  $$
  A(d,t)=\{i\in P:\ d\oplus e_i\oplus e_{\sigma(i)}\in F(t)\},
  \qquad q=\mathbb E\frac{|A(Z)|}{k}.
  $$
  $q$ 对应一个比较试验，保留 $Z$ 的分布，把入口换成独立均匀的标签。这个比较试验只用于估计，不要求它本身能染色。

**判据。** 用比特为单位，记二元相对熵为
$$
d_2(u\Vert v)=u\log_2(u/v)+(1-u)\log_2((1-u)/(1-v))
$$
并按极限处理零项。若
$$
p>q,\qquad I(X;Z)<d_2(p\Vert q), \tag{1}
$$
则存在一个循环以外的真实端色对。只要有 $p\ge p_0>q_0\ge q$，也可改验 $I(X;Z)<d_2(p_0\Vert q_0)$。

**理由。** 假设一切完整解都服从循环。设右侧已用色异或为 $D_R$。按[原一般稿 §7.3 式 (8)](LECC_RETHINK_GENERAL.md)的计数，每条内部边贡献两次，拼合时跨边也抵消。因此
$$
D\oplus D_R=e_X\oplus e_Y=e_X\oplus e_{\sigma(X)}.
$$
凡能拼合的样本都满足 $E=\{X\in A(Z)\}$。真实联合律 $P_{XZ}$ 给 $E$ 的概率为 $s\ge p$，乘积律 $P_X P_Z$ 给出的恰为 $q$。把有限样本按 $E$ 和补事件合并，由对数和不等式，
$$
I(X;Z)=D_{\rm KL}(P_{XZ}\Vert P_XP_Z)
\ge d_2(s\Vert q)\ge d_2(p\Vert q).
$$
最后一步用 $s\ge p>q$ 的单调性。若 $q=0$，有限分布的真实联合律在乘积律上绝对连续，直接得 $s=0$。于是条件 (1) 和强迫循环矛盾。也可更直接地用 $p>s$ 做判据。若本来就能精确算 $s$，引入互信息不会使它更强。

**相较陶哲轩还差什么。** 这里实际用到的是相对熵的数据处理不等式，还没有证明熵递减。选择较粗的 $T$ 会让 $F(t)$ 变宽，$q$ 可能达到 1。选择较细的 $T$ 可能泄露入口信息。只用已知的 $k$ 份循环解作左侧抽样时，$p=s=1$，一定不能严格过线。真正需要由图和表给出一套能同时控制 $p,q,I$ 的办法。

### 3.3　同图对照，检查严格号

取两份 $K_4$，各删边 $01$，把左侧顶点 1 与右侧顶点 0 相连作为跨边。左 0 和右 1 各接一条外叶端边。所有内部顶点度数为三。把被删的普通色行用于端边和跨边即可得到普通同行染色。两岸都有三角形。

令 $P=\{1,2,3\}$，端边、跨边及右侧内部边的表均为 $P$，左侧五条内部边均取 $\{4,5,6\}$。左侧内部可由 $K_4$ 的三边染色限制得到，入口 $X$ 和跨边色 $J$ 可自由取值。右侧内部四个点均用满 $P$，故 $D_R=0$，且 $Y=J$，任一 $J$ 都能延拓。取 $T$ 为空，$F=\{0\}$，则 $D=e_X\oplus e_J$。

令 $\sigma=(1\,2\,3)$，两种抽样都令 $X$ 均匀。只要 $X\ne J$，$D$ 是一对无序颜色，三个循环箭头中恰有一个使用这对颜色，因此 $q=1/3$。

| 左侧抽样 | $p$ | $q$ | $I(X;D)$ | 判据门槛 $d_2(p\Vert q)$ |
|---|---:|---:|---:|---:|
| 每次都取 $J=\sigma(X)$ | 1 | $1/3$ | $\log_2 3$ | $\log_2 3$ |
| 在另外两个颜色中等概率取 $J$ | 1 | $1/3$ | $\log_2 3-1$ | $\log_2 3$ |

第二行知道无序颜色对后，两个入口仍等可能，恰少泄露一比特。第一行只能取等，同一张图却仍然有循环外解。这是验证判据方向的简单例子，直接由 $Y=J$ 已可读出全解。此图有桥，不是极小无桥双射块。此例不计作一般猜想的推进。

<a id="limits"></a>
## 4　熵递减还有没有用武之地

**单个奇偶约束会在平均中消失。** 在 $m$ 位上均匀取所有奇重量向量，整体熵恰为 $m-1$ 比特，离完全均匀只差一比特。每位平均熵损失 $1/m$ 趋于零，零向量仍不可能出现。这是抽象检验。上面的三模块是同一可染图上真实发生的三位版本。

**若有许多独立入口，能精确说出希望得到的量级。** 假定在一个联合试验中有 $m$ 个上述切口试验，入口 $X_1,\ldots,X_m$ 联合独立均匀，记录 $Z_1,\ldots,Z_m$ 可以相关。若每个试验都被迫循环，且 $p_i-q_i\ge\delta>0$，由条件熵次可加性与 Pinsker 不等式，
$$
I(X_1,\ldots,X_m;Z_1,\ldots,Z_m)
\ \ge\ \sum_i I(X_i;Z_i)
\ \ge\ \frac{2m\delta^2}{\ln 2}.
$$
首个不等式用 $\mathrm H(X_1,\dots,X_m)=\sum_i\mathrm H(X_i)$ 以及 $\mathrm H(X_1,\dots,X_m\mid Z_1,\dots,Z_m)\le\sum_i\mathrm H(X_i\mid Z_i)$。因此若能在某个尺度由别的结构独立给出 $o(m)$ 的互信息上界，就会矛盾。独立复制某一试验同时复制互信息，得不到这个上界。若让所有副本只用同一个入口，又失去了左边所需的独立性。

**下一次值得检验的具体问题。** 能否在不预先知道额外端色对时，让许多入口真正独立，但控制拼接的辅助信息可被同一批窗口反复使用，且保留 $p_i-q_i$ 的正间隔？陶哲轩用余数在平移下可复用解决了同类问题，普通边染色的行号目前只保证割上行数的奇偶性，没有给出这种复用。若做不到，优先查看 Galvin 的局部稳定选择或 Han 的“先确定允许的余数类，再构造真实修补”能否提供替代结构。仅调平均权重、仅压低每个点的熵、仅增加相同副本，都没有跨过这里的缺口。

<a id="sources"></a>
## 5　查新、版本与证据边界

截至本次检索，未找到可核实的一般静态列表边染色证明或直接解决上述两端口问题的熵递减定理。检索没有穷尽所有来源。

- **一般问题及具体方法。** 查了 arXiv 的 [colouring / coloring](https://arxiv.org/search/?query=%22list+edge+colouring%22+OR+%22list+edge+coloring%22&searchtype=all&order=-announced_date_first&size=50)、[entropy decrement](https://arxiv.org/search/?query=%22entropy+decrement%22&searchtype=all&order=-announced_date_first&size=50)、[parity barrier](https://arxiv.org/search/?query=%22parity+barrier%22&searchtype=all&order=-announced_date_first&size=50)、Chowla、Dinitz 和 Latin squares。检视 [Palomar 英式](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)、[美式](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring)、[熵递减](https://data.palomar-registry.org/api/v1/results?q=entropy%20decrement)、[Chowla](https://data.palomar-registry.org/api/v1/results?q=Chowla)及奇偶障碍条目，返回修订 4680。登记与搜索结果只作线索。
- **代码和正式文献。** [OMA 静态题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean)所见版本仍有占位。[在线反例](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)模型不同。[Kahn 项目](https://github.com/jtraverso/kahn-list-edge-colouring)针对渐近界。[Galvin 相关源码](https://github.com/jtraverso/galvin-dinitz/blob/main/GalvinMultigraph/Local/Main.lean)阅读了排序、稳定匹配、核和最大度版的接口。Galvin 论文核了出版信息，方法另核源码，未取到期刊全文。Alon–Tarsi 的拉丁方段核到原论文第 132 页。其他原文以正文所链作者稿、刊本或摘要为准，定理编号如标注原稿则采用 arXiv 版。未重编外部项目。
- **比陶哲轩原文晚的进展。** [Lichtman 2026 年 11 月稿](https://arxiv.org/abs/2611.28392)对普通二点 Möbius 相关给出更强上界，其引言和参考文献 18 也引用了更早的 OpenAI 普通二点预印本。此次未核该被引原稿，按转引处理。[Vojdanovski 的 12 月登记所指版本](https://github.com/Vlado-V/ordinary-chowla/tree/f84ef6cf387ae0a6f45338b3ccc21b2e5c5a065d)声称所有固定阶的线性移位普通相关，读了稿件、说明和 Lean 入口。项目还依赖其自带的 Dirichlet 广义黎曼猜想证明。没有在本地复现或审定这些强主张。它们不作为本文推理的前提。
- **访问限制。** 个别 arXiv 请求断连，重试后取得了主要原文。部分 GitHub API 查询限流，改读可访问的固定版本源码。对原论文的核对集中于相关定义、定理和证明环节，不代表独立复证全篇。

## 6　自查程序

用 Python 3 标准库单独枚举 §3.3 两个半图，左、右合法染色总数分别为 54、6。两种策略的互信息约为 1.584963、0.584963 比特，门槛均为 1.584963 比特。最后核 §3.1 的三位分布，未重跑旧图枚举。程序只用来检查示例，判据本身由 §3.2 的不等式给出。

```python
from itertools import combinations, product
from collections import Counter
from math import log2, isclose

P = (1, 2, 3)
E = tuple(e for e in combinations(range(4), 2) if e != (0, 1))
def phase(a, b):
    return (1 << a) ^ (1 << b)
def half(palette):
    out = Counter()
    for a, b in product(P, repeat=2):
        for cols in product(palette, repeat=5):
            stars = [[a], [b], [], []]
            for (u, v), c in zip(E, cols):
                stars[u].append(c)
                stars[v].append(c)
            if not all(len(set(star)) == 3 for star in stars):
                continue
            d = 0
            for star in stars:
                for c in star:
                    d ^= 1 << c
            assert d == phase(a, b)
            out[a, b] += 1
    return out

L, R = half((4, 5, 6)), half(P)
assert set(L) == set(product(P, repeat=2))
assert set(R) == {(j, j) for j in P}
print("halves", sum(L.values()), sum(R.values()))
def sigma(i):
    return i % 3 + 1
def entropy(data):
    return -sum((c/len(data))*log2(c/len(data)) for c in Counter(data).values())
for only_cycle in (True, False):
    pairs = [(x,j) for x,j in L if (j == sigma(x) if only_cycle else j != x)]
    XD = [(x,phase(x,j)) for x,j in pairs]
    assert all(any((j,y) in R for y in P) for x,j in pairs)
    I = entropy([x for x,d in XD])+entropy([d for x,d in XD])-entropy(XD)
    q = sum(phase(i,sigma(i)) == d for i in P for x,d in XD)/(3*len(XD))
    assert isclose(q, 1/3) and isclose(I, log2(3)-(not only_cycle))
    print("cycle only" if only_cycle else "either direction", round(I,6), round(-log2(q),6))
for parity in (0,1):
    a = [r for r in product((0,1), repeat=3) if sum(r)%2 == parity]
    assert entropy(a) == 2 and (((0,0,0) in a) == (parity == 0))
    assert all(entropy([(x[i],x[j]) for x in a]) == 2 for i,j in combinations(range(3),2))
    print("parity",parity,"mean sign",sum((-1)**sum(x) for x in a)/len(a))
```
