# 空边可达区域的四处接触与少数例外表

2026-12-26 · 同一空边传播任务 · 基线 `4eea86e` · AI 辅助内部研究稿，候选 B / V1

**结论。** 在原局部四色极小类中，固定缺度点旁的边，从所有删边解中选空边可达边数最多的一份。只剩以下两种可能。

1. 内部所有边表相同，至少有 **5 个**外侧接触点。
2. 内部边表不同。无论选哪张三元表作参照，至少有 **3 条**内部边的表与之不同。

第二条是手证，只用单空边的移动规则和整图无解。第一条新增的是对**恰四处接触**的排除，使用极小性、四口替换和有限计算。三处以内依赖[三口稿 §1 结论甲](LECC_THREE_CONTACTS.md)与[换起点稿 §3](LECC_OUTSIDE_REPAIR.md#maximal)。若不选最大起点，原极小类仍保留三口稿的十一点例外。若按三口稿另在扩大类取极小图，结论乙和本稿合起来对任意起点成立。

这两条都是反例若存在必须满足的条件。没有构造出反例，没有证明三列表情形或一般列表边染色猜想。附录提供本轮程序全文，未作 Lean 验收或外部独立复核。

**在线检查**　使用全部给定的静态表，允许对所有删边解作选择。在线到色不能执行这种选择。

**核定向检查**　移动、交替路和替换只查询实际颜色、普通分解及极小性，不需要核完美定向。

**DP 检查**　真色在两端的同一性用于判断唯一供色、统计颜色和统一换名。任意扭转对应不具备这一性质。

## 1　假设和量词

记 $G$ 为简单无三角形的有限连通图，有普通三边染色，有度数小于三的点。每边带一张含三个不同真色的静态表，假设没有正常列表边染色。原类 $\mathcal C_4$ 另要求每点关联表并集至多四。按顶点数最少、其次边数最少取这样的图。若使用 $\mathcal C_+$，按[原定义](LECC_THREE_CONTACTS.md)仅额外准许三张两两不同、并集五色、有共同色且一张与其余各交至少两色的星，并在该类重新取极小。以下涉及反例的陈述都以相应类非空为条件。

删任一边后都可染。否则取坏分量，其继承普通三染及局部条件，又有缺度点，因为删边后的分量不可能在原连通图中已经全满度且没丢边。删边减少了点数或同点数下的边数。原图没有叶点，因删叶边后的解可直接补它。

任选缺度点 $p$ 旁的边 $e_0$ 和一份 $G-e_0$ 的列表解。一次移动把当前空边表里只在一条已染邻边上出现的颜色移入，擦去那条邻边。令 $H$ 为这一份起点经过任意次移动可能空过的边及端点，$X$ 为 $d_H(v)<d_G(v)$ 的内部顶点集合。外边是所有不在 $H$ 中的边，也可能是连接两个内部点的弦。它们的颜色在整个可达分量内固定。某条外边一旦成了唯一供色边，下一步它就能变空，与定义矛盾。内部可直接补回也矛盾。

以下事实用于两部分。任一空边在每一端都有内部供色边。取在对端没出现的一个表色，若本端也没有可直接补，否则必有唯一供色边。因此 $H$ 连通、最小度二，接触点恰为内部二度、原图三度的点。空边两端内部均二度时，两条内部邻边各供一种不同的唯一色，剩余表色必须由两端的外边共同占据。特别地，非接触的二度点只能邻接三度点。

四口计算还用到[空边传播稿 §§2–5](LECC_HOLE_PROPAGATION.md)的圈定理，$H$ 中至少有四个三度点。确切地说，$p$ 的两个邻点都三度，若仅此两个，由无三角形它们不相邻。于是没有相邻三度点，不能有受阻点，而最小度二保证有圈。三度点数为偶数。此依赖只用于下文的阶数范围。

## 2　异表手证，排除一条和两条例外边

本节可以放宽为简单图、最大度三、每边三元表、有单空边起点且整图无解。无需极小性、普通三边染色或指定起点在缺度点旁。

固定三色集 $P$。称 $L(h)\ne P$ 的内部边为例外边，其他内部边为常规边。一次移动只转交颜色，故**内部已染边的真色多重集恒定**，连重数也不会变。

### 2.1　沿交替路移动的准则

空边 $e=uv$ 从 $u$ 侧的内部边 $h_1$ 取得唯一供色 $a$。另取在移动前 $u$ 处没有的色 $t\ne a$。在原状态的已染内部边上考虑从 $u$ 沿 $h_1$ 出发的 $a,t$ 交替路。因为初始点在这两色中只有一条边，它是简单路。

把 $a$ 交给 $e$，空出 $h_1$。若当前空出的路边原色为 $a$，下一步要 $t$，反之亦然。只要空出边的表允许所要的色，靠后的那一端就能把下一条路边的色交来，前一端不会冲突。第一步靠 $t$ 原本缺失，之后靠前一条路边刚把所要的颜色换成了当前路边的原色。后一端的供色唯一性来自正常染色。暂不考虑新着色的 $e$ 在另一端产生的影响。若走到路末端，所要的色在内部没有出现，能直接补回或由一条外边唯一提供。

上段的末端判断有一项须查清。新染的 $e$ 在另一端 $v$ 也添了 $a$。若路在 $v$ 结束且要 $a$，就可能受它阻挡。由于初始 $a$ 唯一，$v$ 在原先的两色路上只可能是末端。下文分别排除或主动利用这一个例外。若某步所要的色不在当前空出边的表中，称该边阻断了这条路。阻断边本身已经空过，不能擅自给它换入不许可的色。

### 2.2　所有内部已用色都在 $P$ 中

任选例外边 $e=xy$，取它为空的可达状态。表中任一 $P$ 外色都只能在外边上出现，且必须出现两次，否则直接补回或移到外边。两端各至多一条外边，故两端恰好各有一条，所用同色为 $d\notin P$，而 $L(e)$ 恰有一个表外色。写成

$$
P=\{a,b,t\},\qquad L(e)=\{a,b,d\}.
$$

这对每条例外边分别成立，每条都只少一个 $P$ 色。$x,y$ 处的另外两条内边分别用 $a,b$。从 $x$ 走 $a,t$ 交替路，从 $y$ 走 $b,t$ 交替路，均在相同的原状态中分别试走。对端的唯一已染内边用的是第三色，故 §2.1 的对端例外不会发生。每条路都必须有一个阻断边。

两条路上的第一个阻断边必是 $e$ 之外的例外边，而且互不相同。若同一条边能阻断两路，它的当前颜色只能是交集中的 $t$，但它须同时不许换入 $a,b$。这与它含两个 $P$ 色矛盾。因此至少有三条例外边。

**等号的额外限制。** 在本节前提下，若恰三条例外边，则它们从 $P$ 中少掉的颜色必须相同。若两条少同一色，第三条少另一色，就空第三条。两条阻断路需要各自的阻断边，而另外两条只能阻断含它们所少颜色的那一路。

若各少一色，仍令空边 $e$ 少 $t$，另外两条 $f,g$ 分别少 $a,b$。此时 $f,g$ 都要用 $t$，分别阻断 $a,t$ 路与 $b,t$ 路。$g$ 在第二条路上的前一条边必用 $b$，因为起步是 $b$。$g$ 两端在 $H$ 都二度，故 $g$ 不能在第一条路上作为中间边，两侧不可能各接一条 $a$ 边。沿第一条路走到空出 $f$ 为止，$g$ 仍用 $t$。现在改以 $f$ 为起点重复上述判断，其余两条都必须用 $a$，矛盾。这一加强只用于内部没有使用表外色的情形。

### 2.3　内部确实用了 $P$ 外色

假设至多两条例外边。把其中一条空出，所有内部已用的 $P$ 外色只能在另一条例外边上。因此恰有两条例外边，恰有一份 $P$ 外色 $d$ 在内部流动。它必须从一条例外边转给另一条，因为两条都能空过。这一步是相邻边间的移动，记两边为 $e=xv,f=vy$。取转交前后的两个状态

$$
(e,f)=(\varnothing,d)\quad\longleftrightarrow\quad(d,\varnothing).
$$

其余内边全用表 $P$，两状态下的颜色完全相同。记这些内边构成的图为 $K$。在 $K$ 中 $v$ 至多有一条边。

在左状态，从 $x$ 取一个向 $e$ 唯一供色的内边，其色 $a\in P$。取 $P$ 中在 $x$ 处未出现的一色 $s$，这里把外边的占色也算入，存在性来自 $e$ 空且度数至多三。按 §2.1 从 $x$ 沿 $K$ 的 $a,s$ 路走。没有一条路边能阻断。若不在 $v$ 结束，便直接补回或移到外侧。$f$ 上的 $d$ 不会阻挡。故这条路只能在 $v$ 结束，最后一条边是 $K$ 中唯一关联 $v$ 的边 $g$，其色为 $s$。这适用于 $x$ 处任一可供色和任一缺失的 $P$ 色。因此 $s$ 是 $x$ 处唯一缺失的 $P$ 色。

在右状态从 $y$ 同理出发，取一个可供色记为 $b$。所选的缺色也只能是同一条 $g$ 的颜色 $s$。得到一条从 $y$ 至 $v$、首边为 $b$、末边为 $s$ 的交替路，且 $y$ 处没有 $s$。同理 $y$ 也只缺这一个 $P$ 色。

**还须证明 $s\in L(e)$。** 仅仅在 $x$ 处缺失并不够。记 $A,B$ 分别为左状态从 $x$ 可供给 $e$ 的颜色集合和右状态从 $y$ 可供给 $f$ 的颜色集合。二者非空，都包含在 $P\setminus\{s\}$ 里。若共有颜色 $c$，在同一份 $K$ 着色里，从 $x,y$ 出发的 $c,s$ 路都得以 $v$ 为终点。但 $v$ 在这对色上度一，所处路径只有一个另一端，不能同时是 $x,y$。故两集合不交，各为单元集。

现在左状态中 $v$ 正好占用 $d,s$。$L(e)$ 中除去这两色的每一色必须在 $x$ 唯一出现且来自内部，否则直接补回或移到外侧。因此 $L(e)\setminus\{d,s\}=A$。由表长三知 $L(e)=\{d,s,a\}$，同理 $L(f)=\{d,s,b\}$。这才保证 $g$ 的颜色可以交给 $e$。

**决定性的一步。** 回到左状态，先令 $g$ 把 $s$ 给 $e$。沿刚才的第二条路从 $v$ 往 $y$ 反走。开始时 $v$ 处只有 $s,d$，可以取 $b$。中途也不会在 $x$ 撞上新放的 $s$，因为 $x$ 原来缺 $s$，不能是 $K$ 中 $b,s$ 路的内部点，又与两个端点不同。一直走到 $y$，最后空出的原 $b$ 边可以填 $s$，因为此时 $f$ 上用的是 $d$，$y$ 处仍缺 $s$。矛盾。

由 §§2.2–2.3，对任意 $P$，例外边数只能为零或至少三。这个判断对每个起点单独成立。

## 3　同表区域恰有四处接触时的缩图

现在假设 $H$ 全用 $P$，$|X|=4$。令 $n=|V(H)|$，$f$ 为内部二度点数，$b=n-f$。由 §1 得 $f\ge5$，$b\ge4$ 且为偶数，$n\ge9$。每个非接触二度点只连三度点，所以 $2(f-4)\le3b$。

### 3.1　口色如何同时读回

给四个接触点固定顺序。一份普通三边染色在每个口点正好缺一个普通色，四个缺色按首次出现次序编号，得到一个四位模式。例如 $2321$ 归为 $1213$。记所有内部普通三染的模式集合为 $R$。原整图的一份普通三染在这里指定了某个 $\tau\in R$。口边指接触点上的外边。若一份外侧列表解在某口使用 $P$ 内色，内部必须在该口缺这个色。若用 $P$ 外色，该口无约束。因此只要一个可实现模式在所有受约束位置上恰好给出实际颜色的相等关系，就能把行号一次双射到 $P$，填完整个内部。

先处理弦。有两条弦时，四口按两对在 $\tau$ 中各缺同一色。内部普通解任意换名后，弦有 $P$ 外色便用它，否则弦表正是 $P$，用共同缺色。外侧其余边保留起始解即可。

若只有一条弦，另两口通向外点。只须强制后两口在都取 $P$ 内色时满足 $\tau$ 的同异关系，然后照上法补弦。两口普通色相同就用八点同色件，不同用七点异色件，均严格少于 $n$。八点件是附录 `edges` 的图，口在 0、3，其余二度点保留。七点件取 $K_{3,3}$ 删一边 $ab$，从 $b$ 接一条内部边到新点 $z$，口接 $a,z$。六点部分按每色缺口奇偶性，若 $a$ 口用 $P$ 内色，它须等于 $bz$ 的颜色，$z$ 口因而不同。任意不同的普通口色可用 $K_{3,3}$ 分解延拓。七点件在 $z$ 缺度。两件的口点不同且不相邻，局部用色上界不变。八点件的同色性也由下文两份不相交副本的精确模式检查验证。详见[三口稿 §3](LECC_THREE_CONTACTS.md)。

以下四口均通向真正的外点。用一件新图替代 $H$，四口改接该件四个指定二度点，其余外部及四条口边的表保留。内部全给 $P$。若新件的模式集合 $B$ 满足

$$
\tau\in B\subseteq R,
$$

则新图有普通三染，因为可按原图四个口色换名。任一新图的列表解在新件给出完整缺色串，其模式属于 $R$，所以能保留外侧，把一份原内部解换名读回。口色属于 $P$ 的位置全部同时满足，表外色没有额外要求。

所用标准件简单无三角形，四个口点不同且互不相邻，故即使外端重合也不会造重边或三角形。原每口两条内边表相同，连同口表的并集至多四，在扩大类也一样。每个新件分量都留下非口二度点，每个外部分量至少连着一个口，所以替换后的每个分量都还有缺度点。若新件少于 $n$ 点，极小性保证各分量可染，读回得矛盾。

### 3.2　十四个模式和七种替换件

顺次给以下模式赋第 0 到 13 位。模式集合的编号是各位 $2^i$ 之和。

~~~text
1111 1112 1121 1122 1123 1211 1212 1213 1221 1222 1223 1231 1232 1233
~~~

给每个内部二度点按缺色临时接一条叶边，取任意一对普通色。这两色组成的路在叶边之间配对。只看四个指定口，所见分组可能是二元组，也可能是单点，单点的另一端是未指定的缺度点。对同一分组任选若干组同时翻转，擦去叶边后仍是普通解。因此对 $R$ 中每个模式、每对色，必须存在一种这样的分组，令所有翻转结果都在 $R$ 中。称此必要条件为闭包条件，不假设它足够保证图能实现该集合。

遍历 $2^{14}-1$ 个非空子集，3,767 个满足闭包。分别指定一个必须保留的模式，在包含它的闭子集里取包含极小者，共有 43 个不同集合，模端口置换仅七种。附录 `kern.py` 的 `basic` 按位集整数递增枚举，任一真子集都先于母集被检查。逐件枚举所有内部三染，得到下表的**精确模式集**。口序及全部边在同一脚本中。

| 编号 | 模式 | 内点数 | 指定口序，从 0 编号 |
|---:|---|---:|---|
| 9 | 1111 1122 | 16 | 0,3,8,11 |
| 72 | 1122 1212 | 14 | 4,8,9,5 |
| 22 | 1112 1121 1123 | 11 | 1,6,4,7 |
| 180 | 1121 1123 1211 1213 | 11 | 5,3,4,6 |
| 7296 | 1213 1223 1231 1232 | 11 | 3,4,6,7 |
| 2192 | 1123 1213 1231 | 13 | 0,3,4,5 |
| 3632 | 1123 1211 1222 1223 1231 | 13 | 6,7,5,8 |

这里用到了[Fiol–Vilaltella 的多极子状态方法](https://arxiv.org/abs/1308.0480)。该文引理 4.1 对完整的四、五、六口给出最少 2、3、5 个状态。我们的四个口只是一部分缺口，另外的缺度点可能吸收路径端点，故要加单点分组并重算。

### 3.3　为何只需查至十六点

令 $\mathcal B$ 为上表七件的所有口序置换，$s(B)$ 为相应标准件的点数。计算

$$
L(R)=\max_{\tau\in R}\min_{\substack{B\in\mathcal B\\ \tau\in B\subseteq R}}s(B).
$$

对每个 $\tau$ 内层都非空，因为在 $R$ 内可取保留 $\tau$ 的极小闭子集。实际原图允许哪种 $\tau$ 由外侧决定，所以这里取最大值。若 $n>L(R)$ 即可严格缩图。各闭集的上界为 11、13、14、16 的个数分别是 249、64、1,256、2,198。故只需查 $9\le n\le16$，无需猜测图阶截断值。

## 4　有限检查和最后三种情形

### 4.1　覆盖范围

1. 对 §3 允许的每组 $(n,f)$，用 nauty geng 生成全部连通简单无三角形、度在二至三、边数 $m=(3n-f)/2$ 的图，每个同构类一份。四个口点遍历所有二度点四元子集，须包含每条二度点间边的两端。内部无普通解就略去。计算 $R$，仅留 $n\le L(R)$。
2. 每个非口二度点都试作 $p$。只需空它在 graph6 顺序中的第一条边。若 $pu$ 空，另一边 $pv$ 的色在 $P$ 中，且不能在 $u$ 重复，否则剩下两条邻边合起来不能覆盖 $P$。故两边可互移，可达分量相同。两邻点都三度，起始空边不碰口。
3. 枚举所有只空该边的正常内部三染。下一条待染边依可用颜色数和固定边序选取，均不依赖色名，所以可按首次出现次序破除三色置换。四口各有两种外色情况，取两条内边所缺的色，或取一个表外符号 0。后者仅表示与内部三色均不等，不会错误要求不同口的表外色相等。这里不限制外部本身能否实现该组色，保留了所有真起点。
4. 若外色能与某份完整内部解吻合，就已经补完。否则遍历全部单空边移动。任何状态能直接补回或有外边唯一供色都排除。其余必须能空过每一条内部边，否则该图不是起点的完整 $H$。既不预删桥，也不要求某几条双色圈覆盖区域。图至多 21 条边，每边两比特，空边记 0。
5. 主程序逐个起点计数。为缩短输出，只对相同的图、口序、$p$、$R$ 和外色串输出一份见证。最后一步只使用 $n,R$ 和外色，故合并输出不影响排除。`endgame` 自动核对每一种留下的键。

| $n$ | 生成图 | 通过二度相邻点数检查 | 需查的图和口集 | 不能直接补的内部起点 | 进入移动检查的起点与外色组合 | 留下 |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | 21 | 19 | 44 | 214 | 307 | 0 |
| 10 | 49 | 31 | 100 | 1,855 | 638 | 0 |
| 11 | 273 | 199 | 549 | 7,407 | 4,676 | 15 |
| 12 | 688 | 426 | 1,723 | 47,638 | 7,353 | 0 |
| 13 | 3,521 | 2,594 | 3,489 | 253,063 | 11,291 | 3 |
| 14 | 10,027 | 6,617 | 33,319 | 1,807,268 | 127,462 | 0 |
| 15 | 51,375 | 39,384 | 72,348 | 8,484,105 | 93,086 | 0 |
| 16 | 166,200 | 116,874 | 604,275 | 64,654,173 | 1,591,699 | 0 |
| 合计 | 232,154 | 166,144 | 715,847 | 75,255,723 | 1,836,512 | 18 |

### 4.2　终局不依赖再换起点

- **十一点，$R=5136$ 或 $9344$。** 两者都是 2192 的口序置换。一个口完全自由，另三口必须两两不同，所有这样的缺色串都能实现。删掉自由口的口边，按边极小性取解。保留其余外侧，另三口中取 $P$ 内色者已彼此不同。自由口的外端至多另占两色，任取原口表中未占的一色。其余三口先补足互异缺色，自由口按所取色或任意缺色补齐，重染整个内部即可。这个论证允许自由口原来取表外色，也不要求外图断开。只有在整个 $R$ 都有这一性质时才这样删边。
- **十一点，$R=7844$。** 四口外色全为同一 $P$ 内色，四个外端因而互异。此时允许新件的口点彼此相邻，五圈 `cycle` 口序 $(1,2,0,3)$ 的模式集恰为 3632，另一点留缺度。$7844=3716\mathbin{\lor}5284$，这里 $\lor$ 表示模式集合并。两项都是 3632 的置换，按 $\tau$ 选一项，五点严格更小。
- **十三点，$R=10900$。** 四口同样同色且在 $P$ 内。$10900=8852\mathbin{\lor}10756$。前者为 3632 的置换，可用五圈。后者为 180 的置换，用十一点件。无论 $\tau$ 在哪一项都可严格缩小。

因此恰四处接触对上述两种极小类分别都不可能。该排除本身不依赖选最大起点。把它与三口稿、换起点稿相接，才有开头关于原极小类至少五处接触的结论。

### 4.3　复核限度与下一处缺口

主程序在去掉按口色数和相邻口色的两项提前剪枝后全部重算，仍得 18 组。附录 `cross.py` 用 NetworkX 解 graph6、按固定边序枚举、不破除色名对称、两个起始方向都查，逐个生成具体缺色串，另写了移动遍历。它复核 $f=5$ 时全部九点、十一点图及主程序留下的十三点图，不用标准件上界。在这批输入中得到 6 类各 36 组，共 216 组，正好为 $18\times2\times6$。两套计算共用 geng，不是独立图生成。第二套没有重查全部十二至十六点图，整份证明仍依赖第一套程序和既有结构引理。

五口时需要对五个可见口同时保留原普通模式、允许未指定缺度点，并提供满足口表上界且保留缺度的替换件。四口的七件不能直接充当五口件。异表时尚缺三条及以上例外边的统一处理。§2.2 的两个阻断位置可以由不同边承担，§2.3 反向路径上的边也可能已不全是常规边。此时前述手证不再给出矛盾。

## 5　查新和可复核材料

本轮于 2026-12-26 以 coloring 和 colouring 两种拼写检索了 [arXiv](https://arxiv.org/search/?query=list+edge+coloring&searchtype=all)、[Palomar](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)、[Zenodo](https://zenodo.org/search?q=%22list%20edge%20coloring%22) 和 Crossref，并分别查 multipoles、Tait colouring、precolouring extension、Kempe 交换与列表重染。没有检得覆盖本题的通解或可直接套用的四口分类。此为检索范围内的判断，不保证没有遗漏或本稿首创。

- [Fiol–Vilaltella 期刊论文](https://doi.org/10.37236/3629)和[作者稿引理 4.1](https://arxiv.org/abs/1308.0480)用于 §3.2，与项目[六口稿 §6](P0_PORTS_NINE_RESULT.md)的全口配对比较。
- [新无限族预印本](https://arxiv.org/abs/2608.22895)处理特定完全图及删匹配等族。[预染扩张论文](https://arxiv.org/abs/1709.04027)要求平面及额外表长。[列表重染复杂性论文](https://arxiv.org/abs/1609.00109)讨论给定两份完整染色间的重染。这些结论均未代替本稿所需的空边移动论证。
- [一般静态猜想的公开 Lean 题面](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean)本轮读取时主定理仍有 `sorry`。[在线反例源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)明确同时给出该例静态三表可染，不能据以证伪静态猜想。这里核对了题面与源码，没有重编外部项目。

## 附录　单文件回放

以下四段依次保存为 `kern.py`、`check.cpp`、`driver.py`、`cross.py`。主程序使用 Python 3.11 标准库、C++17 和 [nauty geng](https://pallini.di.uniroma1.it/)，本轮 geng 为 2.9.3。将 geng 放在 PATH 或通过环境变量 GENG 指定可执行文件。保持断言启用。第二套程序另需 NetworkX。在包含四个文件的目录运行下列命令，Windows 编译输出名用 `check.exe`。

~~~sh
clang++ -std=c++17 -O3 check.cpp -o check
python driver.py
python cross.py
~~~

主程序最后一行为 `sum 232154 166144 715847 75255723 1836512 18`。P 行为模式编码核对，K 行依次为阶数、二度点数、graph6、模式集编号、起点、四口点号、四位四进制外色串转成的整数、按 graph6 边序记的起始内部色串。外色 0 表示表外，内部 0 表示空边。

### kern.py

~~~python
from itertools import product,permutations,combinations
from collections import Counter,defaultdict
def canon(w):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in w)
pat=sorted(set(canon(w) for w in product(range(3),repeat=4)))
idx={w:i for i,w in enumerate(pat)}
def label(i):
    return ''.join(str(x+1) for x in pat[i])
def names(r):
    return ' '.join(label(i) for i in bits(r))
def bits(t):
    while t:
        yield (t&-t).bit_length()-1
        t&=t-1
def bit(w):return 1<<idx[canon(w)]
ALL=(1<<14)-1
ps=list(permutations(range(4)))
perms=[[idx[canon([w[i] for i in perm])] for w in pat] for perm in ps]
def apply(r,p):return sum(1<<p[i] for i in bits(r))
def mini(r):return min(apply(r,p) for p in perms)
def match(t):
    if not t:
        yield []
        return
    for m in match(t[1:]):yield [(t[0],)]+m
    for i in range(1,len(t)):
        for m in match(t[1:i]+t[i+1:]):yield [(t[0],t[i])]+m
def opt(w,a,b):
    for m in match([i for i,x in enumerate(w) if x in (a,b)]):
        R=0
        for mask in range(1<<len(m)):
            s=list(w)
            for j in bits(mask):
                for k in m[j]:s[k]=a+b-s[k]
            R|=bit(s)
        yield R
sw=[[set(opt(w,a,b)) for a,b in combinations(range(3),2)] for w in pat]
def closed(r):return all(any(t&r==t for t in z) for i in bits(r) for z in sw[i])
def basic():
    lb=[[] for _ in pat]
    for r in range(1,ALL+1):
        if closed(r):
            for i in bits(r):
                if not any(t&r==t for t in lb[i]):lb[i].append(r)
    return {r for ts in lb for r in ts}
edges=[(0,4),(0,5),(1,4),(1,7),(2,5),(2,6),(3,6),(3,7),(4,6),(5,7)]
common=[(0,5),(0,8),(0,9),(1,6),(1,7),(1,10),(2,6),(2,7),(2,10),(3,8),(3,9),(4,8),(4,9),(5,10)]
pieces={
 9:((0,3,8,11),edges+[(x+8,y+8) for x,y in edges]),
 72:((4,8,9,5),[(0,6),(0,10),(0,12),(1,7),(1,10),(1,11),(2,8),(2,9),(2,13),(3,8),(3,9),(3,13),(4,10),(4,13),(5,11),(5,12),(6,11),(7,12)]),
 22:((1,6,4,7),[(0,4),(0,7),(1,5),(1,8),(2,6),(2,8),(2,10),(3,7),(3,8),(3,9),(4,10),(5,9),(5,10),(6,9)]),
 180:((5,3,4,6),common),
 7296:((3,4,6,7),common),
 2192:((0,3,4,5),[(0,6),(0,10),(1,7),(1,10),(1,12),(2,8),(2,9),(2,12),(3,8),(3,9),(4,8),(4,9),(5,10),(5,11),(6,11),(6,12),(7,11)]),
 3632:((6,7,5,8),[(0,6),(0,7),(1,7),(1,9),(1,10),(2,8),(2,11),(2,12),(3,8),(3,11),(3,12),(4,9),(4,10),(4,12),(5,9),(5,10),(6,11)])
}
cycle=((1,2,0,3),[(0,2),(0,3),(1,3),(1,4),(2,4)])
def check_piece(T,E,expected,independent=True):
    n=max(max(e) for e in E)+1
    adj=[set() for _ in range(n)]
    for a,b in E:
        assert a!=b and b not in adj[a] and not adj[a]&adj[b]
        adj[a].add(b); adj[b].add(a)
    assert len(set(T))==4 and all(len(adj[t])==2 for t in T)
    assert not independent or all(not adj[t]&set(T) for t in T)
    assert all(2<=len(a)<=3 for a in adj)
    unseen=set(range(n))
    while unseen:
        comp={min(unseen)}
        for _ in range(n):comp|=set.union(*(adj[v] for v in comp))
        assert any(len(adj[v])==2 and v not in T for v in comp)
        unseen-=comp
    free=[set(range(3)) for _ in adj]
    def extend(i):
        if i==len(E):return bit([next(iter(free[t])) for t in T])
        a,b=E[i]
        r=0
        for x in free[a]&free[b]:
            free[a].remove(x); free[b].remove(x)
            r|=extend(i+1)
            free[a].add(x); free[b].add(x)
        return r
    r=extend(0)
    assert r==expected,(T,expected,r,names(r))
    return n
def prepare():
    base=basic()
    sizes={r:check_piece(t,e,r) for r,(t,e) in pieces.items()}
    assert check_piece(*cycle,3632,False)==5
    assert len(base)==43 and set(map(mini,base))==set(pieces)
    assert {apply(t,h) for t in pieces for h in perms}==base
    sz={t:sizes[mini(t)] for t in base}
    def bound(r):
        if not r or not closed(r):return 999
        return max(min(sz[t] for t in base if t&r==t and t>>i&1) for i in bits(r))
    lim=[bound(r) for r in range(ALL+1)]
    assert sum(v!=999 for v in lim)==3767 and max(v for v in lim if v!=999)==16
    print('patterns',names(ALL),'limits',Counter(lim))
    for r in sizes:print(r,sizes[r],names(r))
    return lim
def endgame(n,r,C):
    if mini(r)==2192:
        assert any(all(len({w[i] for i in J})==3 for w in pat if bit(w)&r)
                   and sum(len({w[i] for i in J})==3 for w in pat)==r.bit_count()
                   for J in combinations(range(4),3))
        return
    assert all(C>>(2*i)&3 for i in range(4)) and len({C>>(2*i)&3 for i in range(4)})==1
    cover=0
    for t,size in [(3632,5),(180,11)]:
        if size<n:
            for h in perms:
                z=apply(t,h)
                if z&r==z:cover|=z
    assert cover==r
if __name__=="__main__":prepare()
~~~

### check.cpp

~~~cpp
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <set>
using namespace std;
using LL=uint64_t;
using Vec=vector<int>;
int n,m,f,d[24],x[32],y[32],e[24][24],nei[32][5],nc[32],ps[4],p,root,used[24],c[32],ex[24];
int pat[256],tab[14][4],lim[16384],R;
bool bad[256];
long long totals[6];
vector<array<int,24>> words;
string src;
int code(int a,int b,int c,int d){return (a<<6)+(b<<4)+(c<<2)+d;}
void init(){
 int k=0;
 for(int a=1;a<=3;a++)for(int b=1;b<=3;b++)for(int u=1;u<=3;u++)for(int v=1;v<=3;v++){
    int W[]={a,b,u,v},perm[4]={},s=0,q=0;
    for(int j:W){if(!perm[j])perm[j]=++s;q=q*4+perm[j];}
    if(!pat[q]){pat[q]=1<<k;copy(W,W+4,tab[k]);k++;}
    pat[code(a,b,u,v)]=pat[q];
 }
 assert(k==14);
 for(int i=0;i<14;i++) {cout<<"P ";for(int a:tab[i])cout<<a;cout<<"\n";}
 for(int i=0;i<16384;i++)cin>>lim[i]; assert(cin && k==14);
}
inline int other(int i,int a){return x[i]+y[i]-a;}
inline int low(int t){return __builtin_ctz(t);}
inline int pop(int t){return __builtin_popcount(t);}
bool fill(int left,int hole,int start);
bool orbit( ){
 // Necessary closure through all single-hole moves; all exterior colours fixed.
 vector<LL> q;set<LL> seen; LL t=0;int sup=0;
 for(int j=0;j<m;j++)t+=LL(c[j])<<(2*j);
 q.push_back(t);seen.insert(t);
 for(int z=0;z<(int)q.size();z++){
  LL a=q[z];int h=0;while((a>>(h*2))&3)h++;
  sup|=1<<h;int u=x[h],v=y[h],b[4]={};
  b[ex[u]]++; b[ex[v]]++;
  for(int j=0;j<nc[h];j++)b[(a>>(2*nei[h][j]))&3]++;
  if(!b[1]||!b[2]||!b[3]||(ex[u]&&b[ex[u]]==1)||(ex[v]&&b[ex[v]]==1))return false;
  for(int j=0;j<nc[h];j++){
    int a0=nei[h][j];LL co=(a>>(2*a0))&3;
    if(b[co]!=1)continue;
    LL r=a^(co<<(2*h))^(co<<(2*a0));
    if(seen.insert(r).second)q.push_back(r);
  }
 }
 return pop(sup)==m;
}
set<string> kept;
void test(){
 if((used[p]|used[other(root,p)])!=14)return;
 totals[3]++;
 int v[4];for(int j=0;j<4;j++)v[j]=low(14^used[ps[j]]);
 for(int s=15;s>=0;s--){
   int C=0;
   for(int j=0;j<4;j++){ex[ps[j]]=(s>>j&1)?v[j]:0;C=C*4+ex[ps[j]];}
   if(!bad[C])continue;
   totals[4]++;
   if(orbit()){
      totals[5]++;
      string id=src+"#"+to_string(R)+"#"+to_string(p)+"#"+to_string(C);for(int j:ps)id+="#"+to_string(j);
      if(kept.insert(id).second){
         cout<<"K "<<n<<" "<<f<<" "<<src<<" "<<R<<" "<<p;
         for(int j:ps)cout<<" "<<j;cout<<" "<<C<<" ";
         for(int j=0;j<m;j++)cout<<c[j];cout<<"\n";
      }
   }
 }
}
bool fill(int left,int hole,int start){
 if(!left){
    if(hole<0){
      array<int,24> row{};
      for(int i=0;i<n;i++)if(d[i]==2)row[i]=low(14^used[i]);
      words.push_back(row);
    }else test();
    return true;
 }
 int best=4,i=-1,mask=0;
 for(int j=0;j<m;j++)if(j!=hole&&!c[j]){
    int b=14&~(used[x[j]]|used[y[j]]);
    if(!b)return false;
    int h=pop(b);if(h<best){best=h;i=j;mask=b;if(best==1)break;}
 }
 bool ok=false;
 for(int b=mask;b;b&=b-1){
    int l=low(b);if(l>start+1)break; // colours in order of first occurrence
    used[x[i]]^=1<<l;used[y[i]]^=1<<l;c[i]=l;
    ok|=fill(left-1,hole,max(start,l));
    used[x[i]]^=1<<l;used[y[i]]^=1<<l;c[i]=0;
 }
 return ok;
}
void run(){
 n=src[0]-63;m=f=0;fill_n(d,n,0);int b=0;
 for(int j=0;j<n;j++){
    e[j][j]=-1;
    for(int i=0;i<j;i++,b++){
      e[i][j]=e[j][i]=-1;
      if((src[1+b/6]-63)>>(5-b%6)&1){
        x[m]=i;y[m]=j;d[i]++;d[j]++;e[i][j]=e[j][i]=m++;
      }
    }
 }
 assert(n>=9 && n<=16 && m<=21 && src.size()==1+(n*(n-1)/2+5)/6);
 for(int i=0;i<n;i++)assert(d[i]==2||d[i]==3);
 totals[0]++;
 Vec a;int req=0;
 for(int i=0;i<n;i++)if(d[i]==2){
  for(int j=0;j<n;j++)if(d[j]==2&&e[i][j]>=0)req|=1<<a.size();
  a.push_back(i);
 }
 f=a.size(); if(pop(req)>4)return;
 totals[1]++;
 words.clear();if(!fill(m,-1,0))return;
 for(int j=0;j<m;j++){
    nc[j]=0;
    for(int l=0;l<m;l++)if(l!=j&&(x[l]==x[j]||x[l]==y[j]||y[l]==x[j]||y[l]==y[j]))nei[j][nc[j]++]=l;
 }
 for(int z=0;z<(1<<f);z++)if(pop(z)==4&&(z&req)==req){
   for(int t=z,k=0;t;t&=t-1)ps[k++]=a[low(t)];
   R=0;
   for(auto &w:words)R|=pat[code(w[ps[0]],w[ps[1]],w[ps[2]],w[ps[3]])];
   assert(lim[R]<999); if(lim[R]<n)continue;
   totals[2]++;fill_n(ex,n,0);
   fill_n(bad,256,true);
   for(int r=R;r;r&=r-1){
     int i=low(r),perm[]={0,1,2,3};
     do{
       for(int j=0;j<16;j++){
        int t=0;for(int k=0;k<4;k++)t=t*4+(j>>k&1?perm[tab[i][k]]:0);
        bad[t]=false;
       }
     }while(next_permutation(perm+1,perm+4));
   }
   for(int j=0;j<f;j++)if(!(z>>j&1)){
       p=a[j];root=0;while(x[root]!=p&&y[root]!=p)root++;
       fill(m-1,root,0);
   }
 }
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);init();
 while(cin>>src)run();
 cout<<"total";for(auto t:totals)cout<<" "<<t;
 cout<<"\n";
}
~~~

### driver.py

~~~python
from kern import *
import subprocess as sp,os,pathlib as pl
def scan(n,f,lim):
    m=(3*n-f)//2
    gen=sp.run([os.getenv('GENG','geng'),'-qct','-d2','-D3',str(n),str(m)],capture_output=True,check=True)
    run=str(pl.Path('check.exe' if os.name=='nt' else 'check').resolve())
    out=sp.run([run],input=(' '.join(map(str,lim))+'\n').encode()+gen.stdout,capture_output=True,check=True)
    lines=out.stdout.decode().splitlines()
    assert lines[:14]==['P '+label(i) for i in range(14)]
    assert lines[-1].startswith('total ')
    counts=list(map(int,lines[-1].split()[1:]))
    assert len(counts)==6 and counts[0]==len(gen.stdout.splitlines())
    for line in lines[14:-1]:
        k,N,F,g,r,a,u,v,w,x,c,word=line.split()
        assert (k,int(N),int(F))==('K',n,f)
        endgame(n,int(r),int(c))
        print(line)
    print(n,f,*counts,flush=True)
    return counts
if __name__=='__main__':
    assert __debug__
    lim=prepare()
    rows=[scan(n,f,lim) for n in range(9,17) for f in range(5,n-3)
          if (n-f)%2==0 and 2*(f-4)<=3*(n-f)]
    print('sum',*map(sum,zip(*rows)))
~~~

### cross.py

~~~python
# Cross-check the small orders without C++ encoding, pruning, or colour symmetry.
import networkx as nx, itertools as it, subprocess as sp,os
from collections import Counter
P={1,2,3}
def verify(g):
    G=nx.from_graph6_bytes(g)
    E=sorted((min(x,y),max(x,y)) for x,y in G.edges)
    D={x for x in G if G.degree(x)==2}
    adj=[[j for j,t in enumerate(E) if i!=j and set(e)&set(t)] for i,e in enumerate(E)]
    inc={x:[i for i,e in enumerate(E) if x in e] for x in G}
    def assignments(h=-1):
        w=[0]*len(E)
        order=[i for i in range(len(E)) if i!=h]
        def assign(k):
            if k==len(order):
                yield tuple(w);return
            i=order[k]
            for c in P-{w[j] for j in adj[i]}:
                w[i]=c
                yield from assign(k+1)
                w[i]=0
        return assign(0)
    def missing(w,t):
        return tuple(6-sum(w[i] for i in inc[x]) for x in t)
    def orbit(w0,F):
        seen={w0}; pending=[w0]; holes=set()
        while pending:
            w=pending.pop()
            h=w.index(0); holes.add(h)
            for c in P:
                donors=[j for j in adj[h] if w[j]==c]
                out=[x for x in E[h] if F.get(x)==c]
                if not donors and len(out)<2:return False
                if not out and len(donors)==1:
                    t=list(w);t[donors[0]]=0;t[h]=c
                    r=tuple(t)
                    if r not in seen:seen.add(r);pending.append(r)
        return len(holes)==len(E)
    counted=Counter()
    for p in D:
        if any(u in D for u in G[p]):continue
        T=sorted(D-{p})
        if len(T)!=4:continue
        good=set()
        for w in assignments():
            for cols in it.product(*[(0,v) for v in missing(w,T)]):good.add(cols)
        if not good:continue
        for h in inc[p]:
            for w in assignments(h):
                if {w[j] for j in adj[h]}!=P:continue
                for cols in it.product(*[(0,v) for v in missing(w,T)]):
                    if cols not in good and orbit(w,dict(zip(T,cols))):
                        counted[g.decode(),p,tuple(T),cols.count(0)]+=1
    return counted
total=Counter()
for n in (9,11,13):
    lines=sp.check_output([os.getenv('GENG','geng'),'-qct','-d2','-D3',str(n),str((3*n-5)//2)]).splitlines()
    for g in lines:
        if n==13 and g!=b'L??ED@OB@SAg[?':continue
        total.update(verify(g))
print(total)
assert sorted(total.values())==[36]*6
~~~
