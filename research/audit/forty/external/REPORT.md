# 外部查新及固定普通行上的分组判据

北京时间 2027-01-02，接 [12 月 31 日核查](../../LECC_GITHUB_2026-12-31.md) 和 [1 月 1 日直接稿](../../LECC_DIRECT_CONFLICT.md)。完整目标为有限无自环多重图的静态 LECC，平行边逐条算。本轮公开源未找到可核实的一般解决。**Goel 颜色支撑稿已出 v2**，原缓存取 v1 的 main 路径 404。另两篇 1 月 1 日稿版本未变。下文 §3 为可独立检查的应用，§4 为方法限制。均为本组手证自查，无外部复核或 Lean 验收。

## 1　原稿范围

对 Goel 六仓逐一取分支、完整递归树、README 和原稿。均只返回 main，树均未截断，逐份算 TeX 的 Git blob ID 与树一致。六份 lean 目录均只有 README，均无 .lean。作者在六稿致谢中说明大部分工作由 Claude、ChatGPT、Gemini 等模型在其指导下完成，由作者负责。无法从致谢划分模型对具体证明的贡献。以下按作者预印本主张登记，未见这些版本的期刊验收记录。DOI 用具体版本，右栏链接固定提交。

| Zenodo | 核对范围及适用条件 |
|---|---|
| [支撑 v2](https://doi.org/10.5281/zenodo.25862467) | [原文 1429–1459](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/f4807c8dbe90a0e3296a6a9f659bbf83551acdbf/paper/list_edge_colouring_colour_supports_v2.tex#L1429-L1459) 见 §2。原来逐色各分量二部或单圈的条件仍在。 |
| [两公共色 v1](https://doi.org/10.5281/zenodo.25862403) | [主定理 60–71](https://github.com/david44hello/paper_list_edge_colouring_two_common_colours/blob/ffd655c63aded01d44c83eb68b9b821c1a6149ed/paper/list_edge_colouring_two_common_colours_v1.tex#L60-L71) 总要求相邻不同边表交至多二。覆盖普通 k 边可染，或 k≥4 且最大度≤k，或 k=3、最大度≤3 且有匹配覆盖所有三度点。与项目 1 月 1 日记录一致。 |
| [重复三元表 v1](https://doi.org/10.5281/zenodo.25862477) | [63–104](https://github.com/david44hello/paper_list_edge_colouring_repeated_triples/blob/9a9be5ae4dc5179470ca2bf37b1c48e6d788e30b/paper/list_edge_colouring_repeated_triples_v1.tex#L63-L104) 普通三边可染三正则，每点恰见两种三元表，每个同表分量上至多见两种公共二色标签。无森林前提时，≤88 点、或收缩全部同表奇圈后有完美匹配、或每个同表奇圈至少一项标号回路数≤1 等各自足够。有辅助森林 R 才给 ≤156 点或奇圈长≤29 等放宽。88 和 156 均涉及计算机核验，这里没有重放。不能套在有全同表点的远距归约。 |
| [交叉与圈 v1](https://doi.org/10.5281/zenodo.25821582) | [100–118](https://github.com/david44hello/paper_three_list_edge_colouring_crossings_cycles/blob/3d2766f27ba7b596a475d7b2ac7c0eb7f5072313/paper/three_list_edge_colouring_crossings_cycles_v1.tex#L100-L118) 匹配 M 的余图由定向路径、孤点和偶圈组成。匹配边在某三度端与出边同表即标记。各分量内部标记的交叉图为团并，外部标记混合图无可通行的圈时可全染，并保证未标记端良好。额外有圈版本有附加限制。 |
| [局部限制 v1](https://doi.org/10.5281/zenodo.25821409) | [123–131](https://github.com/david44hello/paper_list_edge_colouring_local_restrictions/blob/9b92e191a4fe2de25604d84ff75965a989ef5b2b/paper/list_edge_colouring_local_restrictions_v1.tex#L123-L131) 三元邻表互异，普通三边可染或无桥三正则。没有排除任意重复。 |
| [彩虹排列 v1](https://doi.org/10.5281/zenodo.25821372) | [111–127](https://github.com/david44hello/paper_rainbow_matchings_cyclic_packings/blob/d85b988d0a7bddc8821b21f5479934bd2af3f9e0/paper/rainbow_matchings_cyclic_packings_v1.tex#L111-L127) 两个不相邻叶端口有普通同色见证，k≥3 时真实关系至多 k+1 项则含全部对角的结论以该 k 的 LECC 为前提。只可用违反条件的真实块造反例。 |

## 2　颜色支撑 v2 的增量

对过 [v1 固定提交](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/70d09eb74d3ef8707bd62435a8acb0dbb3fea9ac/paper/list_edge_colouring_colour_supports_v1.tex) 与上表 v2 的章节和定理标签。以下行号均指 v2。

* AQ 主定理用每种颜色支撑的非二部连通分量作索引，固定边向，用有理环流空间 $V_i$，补零到全边集。若普通 k 边可染且表长至少 k，且任意至少两个索引的集合 $J$ 都有 $\sum_{i\in J}\dim V_i-\dim(\sum_{i\in J}V_i)\le |J|-2$，则可染。两分量共有任意圈即不满足，包含偶圈。便于核对的充分检验是两两交为森林，且有次序使每一分量与此前所有边之并的交至多一个独立圈。取任意子族，前两个空间和直和，此后每加一项亏损至多一。
* [仿射输运 1480–1594](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/f4807c8dbe90a0e3296a6a9f659bbf83551acdbf/paper/list_edge_colouring_colour_supports_v2.tex#L1480-L1594) 有更强的入口。给每个顶点关联边互异正整数秩，每边秩和不超过表长加一。各边两端的颜色坐标由一条仿射函数联系，按保持边和的排列分组。低于原和的项由插值消失，各边秩和总量守恒，剩余权重符号和非零才足够。第 1696–1719 行一般商空间版本还要求关系的支撑限制和某个陪集符号不消去。**第 1871–1915 行中，取商所用的子空间为零时，作者明确允许从上述任意秩起步**，故 §3 做完插入后也可调用 AQ。此推广依赖外稿关于泛型线性泛函、提升方程、插值等证明，未独立验收全链。
* [3257–3298](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/f4807c8dbe90a0e3296a6a9f659bbf83551acdbf/paper/list_edge_colouring_colour_supports_v2.tex#L3257-L3298) 三列表可留一种任意颜色 R，其余分量二部或单圈。取每边均列 R 且表不恒定的单圈奇核，按一核自有色出现在另一核的边上连有向边，若删至多一点后无环即可。不可删掉其余分量条件。
* [9501–9528](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/f4807c8dbe90a0e3296a6a9f659bbf83551acdbf/paper/list_edge_colouring_colour_supports_v2.tex#L9501-L9528) 兼容 h 因子阈值扩至各奇偶情形，兼容是各点的每组边至多取一条。普通 k 边可染的 k 正则图适用奇割条件，$2\le h<k$ 下每组大小至多 $\lfloor(2\lfloor k/h\rfloor+1)/3\rfloor$。但 [9812–9893 不规则图列表应用](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/f4807c8dbe90a0e3296a6a9f659bbf83551acdbf/paper/list_edge_colouring_colour_supports_v2.tex#L9812-L9893) 另要求 h 偶数且小于不超过 k 的最大偶数、X 外至多一种非二部色、X 内奇圈有同组相邻边、位置等式处处成立。直接引用该应用到 k=3 无效。
* [10676–10755](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/f4807c8dbe90a0e3296a6a9f659bbf83551acdbf/paper/list_edge_colouring_colour_supports_v2.tex#L10676-L10755) 大围长归约仍用两条接线，依旧不保证循环五边连通或保留最小边数。

## 3　固定普通行后允许两种方向的不等式

在线检查　先取全部色表，再分真色和普通行，无法预读在线到色。  
核定向检查　仅在单个二部支撑上作稳定匹配，不定向整个线图。  
DP 检查　同一项在两个端点是同一个真名，各色组互斥。任意对应不保证。

以下是 [v2 第 9375–9460 行](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/f4807c8dbe90a0e3296a6a9f659bbf83551acdbf/paper/list_edge_colouring_colour_supports_v2.tex#L9375-L9460) 的插入论证与普通行合用。原稿在偶度因子上已有方向不等式，本段不把这一点算新。固定普通行可以不构造兼容因子，两个块的宽度可为任意奇偶，包括 2+1。先给无需依赖外稿的版本。

**充分条件。** 普通 k 边染色取 h 行作 I，其余 b=k−h 行作 B，$1\le h<k$。每表至少 k 项。取真色集 X，写 $t(e)=|L(e)\cap X|$。X 中每色只要求限制在 I 上的支撑二部，X 外每色在全图的支撑二部，允许有一种例外。若有非负实数 $p_v$ 满足

$$
p_u+p_v\ge h-t(e)\quad(e=uv\in I),\qquad
p_u+p_v\le h-t(e)\quad(e=uv\in B),
$$

则有完整列表解。

**证明。** 先将小数部分低于半的向下、高于半的向上取整，半数保留。两个小数之和小于一时取整后至多一，等于一时不变，大于一时取整后至少一，且每个部分仍在零和一之间。故保留整数上下界。

任意 d 个普通行可给两端互补标签，和为 d+1，点内互异。将行配对，每对诱导路和偶圈，一致定向，第 i 对在出端用 i，入端用 d+1−i，剩一行时用中间号。先在 I 给 h 行标签作秩。依次处理 X 中的颜色，在 I 尚空的该色支撑中各点偏爱小秩，二部一岸依偏好从前到后求配，另一岸暂留最佳，其余退回，未配者继续。每条落选边至少一端获配更优边，否则这端早已求配且对方不可能拒绝。给获配边该色并删除，点内压紧秩。每条尚空且列此色的 I 边至少一端降一，故处理完后 I 空边的秩和至多 $h+1-t(e)\le1+p_u+p_v$。从全部剩余表删 X。

给 B 独立配置 b 行互补标签。整数位置 p 在其后插入 b 个新号，旧秩大于 p 则增加 b。半整数位置 $p=l+1/2$，留住旧秩 l+1，先插入前 a 个新号，再放这个旧秩，再放其余新号，原先更大旧秩增加 b。缺位也照留。b 偶取 a=b/2，b 奇取 a=(b±1)/2。奇数时，在半整数点间取 B 中两端都是中间标签的边和 I 中两端都是保留旧秩的空边，这两类分别为匹配。沿其并的路径及偶圈交替选正负，孤点任选。

I 空边两端旧秩若都超过各自位置，则每端只多半，两端增加之和恰 b。否则至多增加 b。B 边的新号相对标签至多增加该端位置的上取整。两端只有一个半整数时，总增量至多 $\lceil p_u+p_v\rceil$。两端都是半整数时，互补标签至多一端排在保留旧秩后面，中间标签情形由交替选择保证，故同样成立。B 秩和因而至多 $b+1+\lceil p_u+p_v\rceil\le k+1-t(e)$。两类空边统一满足秩和至多余表长加一。

照前法逐色处理所有剩余二部支撑，秩和不变量保持。最后空边两端秩至少一，所以余表非空。若只剩一种色，其余空边两端的秩必都是一，构成匹配，可同时染完。证毕。

**依赖外稿的加强。** 将 X 外限制改为 §2 的 AQ 维数条件。插入后子图上条件仍成立。子分量的环流空间按原分量分组，同组子空间边不交，故其和直和。若选取的索引涉及多个原分量，求和映射的核嵌入原族的核，索引数只会增加。若只涉及一个原分量，亏损为零。用第 1871 行起一般秩入口收尾。也可以在实际剩余图上才验条件，允许先按前述方法删掉部分支撑。

## 4　能通过与不能通过的例子

**四点。** K4 以 01、02、03、12、13、23 为序，真色 1234 每边各缺 1、2、3、4、3、4。列表解为 2、1、4、3、1、2。四种色的支撑分别含三角形 123、123、012、013，颜色 1、2 共享 123，AQ 不能直接用。四种可能的三元表全部出现，故也无非平凡等量分色。取 B 为 01、23，余四圈作 I，X={1,2}，p=(1,0,0,0)，两组不等式均成立，B 的 23 余表只剩 3。X 外颜色 3、4 **均为非二部**，所以此选法只能用加强版。两者各有一个独立圈，三角形不同，维数条件成立。独立版本可将边 03 的缺色从 3 改为 4，此时 4 的支撑是森林，p 和两组不等式不变，3 可最后处理。以上仅区分给定的检查，K4 本身已有全称特例。

**24 点方法限制。** 三正则四色域，指定 h=2 且 X 为任意两色。对六个二元集 A 按字典序编号 i=0,…,5。各作一个三角形，其点为 (i,r)，r=0,1,2。另设六点 w_j。把 (i,r) 接到 $w_{i+s_r}$，下标模六，s=(0,1,3)。按 r 给外边和对应三角形对边同一普通行，得普通三边染色。每个三角形内边缺 A 的最小色，外边缺 A 补集的最小色。此图简单连通，外邻位移含 0、1 保证各块相通。

给任何 X 看 A=X 的三角形，内边 t=1，外边 t=2。即使任取完美匹配 B 而非普通行，若三角形三点都外配，则三点 p 全零，违反 I 内边下界。若只有一点外配，该点 p=0，另外两点因各自连至它的 I 边必须 p≥1，却由 B 内边要求和≤1，仍矛盾。故对任意普通分解、任何二元 X 及 h=2，位置不等式不可能成立。此项甚至没用余支撑假设。**没有否定任意分组、h=1、换名或一般 LECC**。按 i 递增、块内按 r 递增每次先外后对边，列表解依次为

    121314 331214 334412 212324 332124 313244

[复算代码](test.py) 检查这两图、局部半整数模式及六篇原稿 Git 对象。三角形的搜索把 p 加倍截到 2，因上界不增、下界至多 2 故不损失可行性。任意实位置失败也有上述手证。只枚举六个块的局部条件和构造一份列表解，无一般枚举主张。

## 5　其他来源和检索边界

* [PR 3945 源码](https://github.com/1337isnot1337/solved-conjectures/blob/e4cb2a3cfe15f720d04ed5b6e3fdde6bf3723eed/lean/Conjectures/KernelBarrier.lean) 给简单图线图半度预算的核完美定向障碍。每边 uv 的出度满足两倍出度加二至多两端度数之和时，原图须二部。没有将它扩大到任意带色策略。另见 [在线反例入口](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)，G8 静态可染。
* [Goldbach 最新相关目录提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/fdb79669a423ab300b49b647704829b2013b3eac/lean/Conjectures/ListEdgeColouring) 仍为 12 月 30 日的两层图族。重看 OfflineParentConnector，仍需分别排除 Rigid、Loose。[Sonntag 的源码](https://github.com/sebthedoc/list-edge-coloring-gp/blob/30ae31e7d2b97636fa4d7a55631923c65dc21a71/ListEdge.lean#L3009-L3022) 限奇素数的图族。[OMA 旧入口](https://github.com/lefttosolve2/open-math-agents/blob/66958505011a7da3afaf50728300930d438897cf/reductions/wpc-list-edge-colouring-conjecture.R3.H2.R1.lean#L1292-L1318) 仍用 H1 和 H2。[DeepMind PR 10275](https://github.com/google-deepmind/formal-conjectures/pull/10275/files) 仍开放，题面证明位置有 sorry。以上均核声明或补丁，未重编。
* 本轮共享 来源清单 与本组 原始请求记录 含英美拼法、arXiv 当期及更新排序和稳定匹配专题、Palomar 修订 4910、Zenodo 标题与作者、DataCite、Crossref、GitHub 提交、PR、仓库及分支。Palomar 的相关命中为在线反例、Kahn 渐近结果等。arXiv [2608.22895v2](https://arxiv.org/abs/2608.22895v2) 限图族。共享 DataCite 超时后重取成功，Zenodo 超页长改 25 条成功。GitHub 两次 user 限定查询报 422，改取作者仓库列表及逐仓分支。宽泛 README 查询有大量无关命中且只查首页。未穷尽未收录、未公开、私人分支及全部论文正文。
