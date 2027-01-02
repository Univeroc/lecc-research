# 同一张 24 点可染图同时排除 K 和三条 D 规则

**结论　联合覆盖命题为假。** 在题设小类内，下面同一份输入有 24 点、36 边、四种三元表。普通三边染色和真色列表解都已逐边给出。四个真色各自的支撑图中，**任何匹配**都违反退出点界。原图上三条指定降步也都不能启动。已经按首例停止。候选 C / V1，仅否定指定判据的联合覆盖，LECC 仍未解决。

|要检验的条件|这份输入上的证据|
|---|---|
|K，含全部极大匹配|每个色有四个孤点在原图上排成一条路，路内两点必有 $b_z\ge2$|
|D①，符号合并|块相交图为 $K_4$，每对差异符号恰共现于两个块|
|D②，双色分量改表|六个 $H_{ab}$ 各有 18 个顶点，均连通。每对只需补一条简单路证书|
|D③，最细分组|每块的六处接点都强制使用全三行，十二次外行出现挤在同一组，任意 $r,\pi$ 均失败|

**最短复算**　在项目根目录运行 `python ENUMERATION/check.py`。只下载此文时，把附录 B 的完整 Python 代码另存为 `check.py` 后运行 `python check.py`。默认只用标准库，保留断言。正文有不依赖程序的证明。

## 1　本轮锁定的命题与检验顺序

2026-12-27 · 穷举组 · 项目负责人指定检验范围与三条规则。构造、推导和脚本由 AI 完成，作者自查 V1。这里给出原图上的证据，不假设存在极小坏例。

**静态离线检查**　先读完所有边表，再检查同一输入上的匹配、符号、双色路和分组。

**核定向检查**　只用支撑图、普通行与连通性，不假定线图存在核完美定向。

**偶圈 DP 检查**　同名真色在不同边上可直接比较，双色交替按真色进行，不能换成带扭转的对应。

输入限有限、简单、连通、非二部、三正则且有普通正常三边染色的图。每个两岸都至少两点的割大小至少四。静态三元表的总色集为 $Q=\{1,2,3,4\}$，写 $S_i=Q\setminus\{i\}$。问题为是否对每个输入都有 $K\lor D$。为区别规则集合 $D$ 与计分项，以下把计分项写作 $D_{\rm cost}$。三条规则都从原输入开始，统一按

$$
\left(J_*,D_{\rm cost},|E|\right),\qquad
J_*=\sum_v\max(0,|\{L(e):e\ni v\}|-1),\quad
D_{\rm cost}=\sum_v\sum_{\{e,f\}\subseteq\delta(v)}(3-|L(e)\cap L(f)|)
$$

字典序严格下降。不要求后继仍在本小类，不串接多种极小性。

- **K**（KELSHI_RELEASE §§2–6）存在 $a\in Q$ 及支撑图 $G_a=(V,\{e:a\in L(e)\})$ 的包含极大匹配 $F$，使 $Z=V\setminus V(F)$ 上每个 $z$ 都有 $d_{G[Z]}(z)+d_{G_a}(z)\le1$，并能把 $F$ 全部染成 $a$ 后延伸。极大性等价于 $G_a[Z]$ 无边，故延伸中的 $a$ 色类恰为 $F$。不能只试最大基数匹配或指定构造。
- **D①**（INTERFACE_REDUCTIONS §2.1）同表块是同表边的极大连通分量。在块相交图中，对每个色按含它的块的诱导连通分量拆成符号。存在相邻块，其两侧符号表差集中各有一个符号，支撑没有公共块。此时合并可降。这里相邻异表两侧各仅差一个符号。
- **D②**（TWO_COLOUR_DESCENT §2）存在相邻异表边 $e,f$ 及差异色 $a,b$，使 $e,f$ 不在 $H_{ab}$ 同一分量。该图以恰含一色的边为顶点。首尾不同边沿简单路或偶圈相接，中间 $t$ 边都含两色，且 $t$ 偶时首尾单选色相同、$t$ 奇时不同，才连辅助边。允许 $t=0$。规则是翻转一个分量，要求相邻的异名单选边分离。原等表邻边不会拆开，差异对的表交增大时可在所定顺序下降。仅用来证明连通时，给出生成子图就够。
- **D③**（INTERFACE_COMPONENTS §§1、4、4.1）存在同表块 $B$、全图普通正常三边染色 $r$、双射 $\pi:[3]\to S=L(B)$。每个接点 $v$ 取外边集 $F_v$、真实外行集 $R_v=r(F_v)$、块内行集 $I_v$ 和 $U_v=S\cap\bigcup_{e\in F_v}L(e)$。按 $A_v^+=([3]\setminus I_v)\cup\pi^{-1}(U_v)$ 在补叶图取含该点的行分量，遇共边就并行集重取分量，至边不交。所得最细分组必须每组都可用外行两两不交的合点或恰二接点的三角形替换，且总操作严格下降。本图满度，$[3]\setminus I_v=R_v$。核对过 §§4.2–4.3，三处以上的附加替换不计入本题，§4.3 的每处仅一条外边也不能预设。

**有限检验约定。** 只检验下述一张 24 点图和一份固定列表，使用结构证书覆盖这份输入的所有量词。枚举至多三条删边，另校验普通三边见证及真色见证。若证实共同漏例即停，无最小阶或同阶穷尽主张。

## 2　图、列表与两份见证

### 2.1　构造

块号、接点下标与真色用 $1,2,3,4$ 循环编号，$4+1=1$。普通行号用 $1,2,3$，不参与模四运算。每个 $i$ 引入四个内部点，按下面的顺序连成路

$$
x_i^0\;-\;y_i^0\;-\;y_i^1\;-\;x_i^1 .
$$

另有八个共用接点 $t_j^h$，$j\in Q,\ h\in\{0,1\}$。在每层 $h$ 为块 $i$ 添加三条边

$$
x_i^h t_{i+1}^h,\qquad x_i^h t_{i+2}^h,\qquad y_i^h t_{i+3}^h .
$$

路和这六条边合称 $B_i$，九条边均给表 $S_i$。四块的内部点互异。每个 $t_j^h$ 恰接来自 $B_{j-1},B_{j-2},B_{j-3}$ 的边各一条，因此四块恰是全部极大同表块。每块六个接点在块内均为叶。构造把两种障碍放在不同位置。路的四个内部顶点使某一色全部缺席，三个不同块共用的接点同时限制符号合并和按行分组。

数字编号为

$$
(x_i^0,y_i^0,y_i^1,x_i^1)=(4i-3,4i-2,4i-1,4i),\qquad
t_j^h=16+4h+j .
$$

此处数字编号的运算均为普通整数运算。附录 A 按边号列出全部数据。

### 2.2　普通染色与列表解

令 $p_i=1$（$i$ 奇）或 $2$（$i$ 偶）。下表内 $h=0,1$ 均使用同一规则，仅中间边每块一次。

|边|普通行 $r$|真色 $c$|
|---|---:|---:|
|$x_i^h y_i^h$|$3-p_i$|$i+2$|
|$y_i^0y_i^1$|$3$|$i+3$|
|$x_i^h t_{i+1}^h$|$3$|$i+1$|
|$x_i^h t_{i+2}^h$|$p_i$|$i+3$|
|$y_i^h t_{i+3}^h$|$p_i$|$i+1$|

每个内部点的三条边普通行恰为 $\{1,2,3\}$，真色恰为 $S_i$。在 $t_j^h$ 按来源块 $j-1,j-2,j-3$ 依次读到普通行 $(3,p_{j-2},p_{j-3})$，真色 $(j,j+1,j+2)$。两组三项各自互异。每条边的真色都在原表内。故这是一份普通三边见证和一份完整列表解。

### 2.3　图条件及小割手证

构造无自环重边，每点三度。四块两两相接，故图连通。$1,19,5,20,2,1$ 是五圈，故图非二部。四张表的并恰为 $Q$。十六个内部点各见一张表，八个接点各见三张互异表，异表对的交均有两色。故原分数为 $(16,24,36)$。

每层的 $x_i^h t_{i+1}^h,x_i^h t_{i+2}^h$ 构成八圈 $C_h$，因为 $x_i^h$ 经 $t_{i+2}^h$ 通到 $x_{i+1}^h$。删去这两个圈的边后，剩下四棵互不相交的树。第 $i$ 棵由中心边 $y_i^0y_i^1$ 和两端各两片叶 $x_i^h,t_{i+3}^h$ 组成。两片同层的叶在该层八圈上不相邻。

设一个非空真割至多有三条边。被分开的每个八圈至少贡献两条割边，故至多一个八圈分开。

1. **两圈均完整。** 若分居两岸，四棵树都要跨割，至少四条。若在同岸，另一岸仅含若干 $y$ 点。每棵树若有一个中心点在另一岸就贡献三条，两个中心点都在另一岸就贡献四条。因此另一岸只能是单点。
2. **恰一圈分开。** 该圈恰有两条割边。相对完整圈所在岸，另一岸的圈点形成一段非空连续区间。只有一棵树能有叶在另一岸，否则树边还需贡献至少两条。区间只能落在该树的两片同层叶中，它们在圈上不相邻，故区间只有一片叶。其余三棵树不能再有割边。这棵树有三片叶同岸、一片叶异岸，单条树边把它们这样分开只能切下那片叶，中心边分开的是两片对两片。故另一岸仍为单点。

这证明两侧至少两点的每个割都有至少四条边。程序另按删边集逐份检验，不依赖上面的分解。

## 3　所有支撑匹配都违反 K 的退出点界

固定任意 $a$。$B_a$ 的四个内部点所有关联边都缺 $a$。因此它们在 $G_a$ 中是孤点，任何匹配都迫使它们同时进入 $Z$。两点 $y_a^0,y_a^1$ 各有两个沿路的邻点也在 $Z$ 中。于是

$$
b_{y_a^h}=d_{G[Z]}(y_a^h)+d_{G_a}(y_a^h)\ \ge\ 2+0=2 .
$$

|$a$|一定在 $Z$ 中的路径|必然超界的点|
|---|---|---|
|1|1–2–3–4|2、3|
|2|5–6–7–8|6、7|
|3|9–10–11–12|10、11|
|4|13–14–15–16|14、15|

这个排除不依赖极大性、基数或延伸性。没有遗漏较小的极大匹配。

还可以直接看到界的代价。§2.2 的同一完整解中，颜色 $a$ 恰好漏掉上述四点和 $t_{a+1}^0,t_{a+1}^1$，因为 $t_j^h$ 唯一没见到的色是 $j+3$。后两点互不相邻，前四点在支撑图中孤立，所以这些漏点之间没有一条支撑边。**这份解的四个色类各有九条边，全部已经极大且可延伸。** 阻断 K 的正是 $b_z\le1$。

## 4　在原表上逐条排除 D

### 4.1　D① 的差异符号均有公共块

$B_i,B_j$（$i\ne j$）在每个 $\ell\notin\{i,j\}$ 的两个 $t_\ell^h$ 处相交。块相交图是 $K_4$。含色 $a$ 的三个块诱导三角形，故拆符号后每个真色仍只有一个符号。$B_i,B_j$ 的两侧差异符号分别是 $j,i$。它们的支撑恰在另外两个块相交。没有一对满足不共块的前提。

### 4.2　D② 的六个辅助图都连通

固定无序色对 $a,b$。恰含一色的边正好是 $B_a\cup B_b$，其中前块只含 $b$，后块只含 $a$。每块内相邻两边首尾单选相同，中间零边，构成原图上的二边简单路，所以在 $H_{ab}$ 相邻。由同表块连通，每块的九个顶点在辅助图内已连通。

取剩余两个下标 $k,\ell$。从 $B_a$ 在 $t_\ell^0$ 的边进入该接点，经 $B_k$ 的唯一路径到 $t_\ell^1$，再沿 $B_b$ 的关联边出去。中间路径从一层的叶到另一层的对应叶，经过一次 $y_k^0y_k^1$，两边到中心边的距离相同，故中间边数为三或五。它们都允许 $a,b$。两端额外的内部顶点分属 $B_a,B_b$，互异并且不在 $B_k$ 中，整段确为简单路。首尾单选色不同，中间双选边数为奇数，满足不相容条件。这样就在两块间连了一条辅助边。

下表为六条证书。首尾以外的边都在 $B_k$，按附录边号可逐条复核。

|色对|$k,\ell$|路径的顶点序|中间双选边数|
|---|---|---|---:|
|1,2|3,4|2–20–9–10–11–12–24–8|5|
|1,3|2,4|2–20–5–6–7–8–24–12|5|
|1,4|2,3|1–19–5–6–7–8–23–15|5|
|2,3|1,4|5–20–2–3–24–12|3|
|2,4|1,3|5–19–1–2–3–4–23–15|5|
|3,4|1,2|10–18–1–2–3–4–22–16|5|

因此六个 $H_{ab}$ 都已有连通生成子图。其余简单路或偶圈只可能再加辅助边。相邻异表边的差异色对唯一，全部落在同一分量，换顺序也一样。即使把整个分量都翻转，也只相当于全图对调这两个名字，分数不变。

### 4.3　D③ 对所有普通见证和换名都失败

固定任意块 $B_i$。其接点为六个 $t_j^h$（$j\ne i$），每处只有一条块内边，另外两条外边来自两个不同的块，外表分别缺不同的颜色。因此两张外表之并为 $Q$，每处都有

$$
U_v=S_i,\qquad \pi^{-1}(U_v)=[3],\qquad A_v^+=[3].
$$

这一等式对任意全图普通三边染色 $r$ 和任意双射 $\pi$ 成立。补叶图在全行上连通，所以每个初始分量就是整个补叶图。它们共边，最细分组强制为一个六接点组。三角形规则只收两个接点。合点要求不同接点的真实外行集两两不交，但每个集有两行，六个集共有十二次行出现，只有三行可用。两个操作均不适用，尚未进入计分比较。

至此在同一份原表上有 $\neg K\land\neg D_1\land\neg D_2\land\neg D_3$。无需调用任何极小性假设。

## 5　范围、复算和对两组的影响

**凯尔希组。** 不能靠“若没有三种降步，就必有一份退出点界为一的可延伸极大匹配”消去高负担分支。本例在四种颜色下都有零遗憾的极大匹配，不满足“所有极大匹配遗憾均正”的假设。KELSHI_RELEASE §4.3 的一般判定和在假想坏图上比较多份匹配的任务仍保留。

**原无穷递降组。** 即使已知 K 失败，也不能仅凭题设图条件保证三条指定规则之一启动。本图可染，没有检验在同一极小坏图上是否必有降步，也没有排除依缩图解改变分组、外圈删路、共同中心还原等其他规则。较强或较宽的判据须按自身前提另论。

**完备性与停止。** 这份证书解决的是全称命题的否定。仅构造并检查这一份固定输入。每种色的强制孤点对所有匹配有效，每对差异色有一份连通证书，分组阻塞对所有 $r,\pi$ 同时有效。没有用有限 UNSAT 外推，没有增加图阶、寻找最小例或启动其他任务。本图有显式列表解，无需证明列表不可染。本轮未作 Lean 验收或外部独立复核，不主张首创。

**复算范围。** Python 3.11.1。默认脚本从逐边数据重建邻接、块、符号支撑和双色辅助图的一组生成边，逐项验见证。从 36 条边中删去零至三条，遍历 $1+36+630+7140=7807$ 组。恰 24 组断开，全为 $1+23$。任一不合规小割的全部割边必在这些删边集中，删除后两岸不能相通，故不会遗漏。K 与 D③ 依靠脚本核对的充分排除条件和正文量词证明，无需遍历匹配、普通染色或换名。

另运行过 `python ENUMERATION/check.py --sat`，用 PySAT 1.9.dev27 的 MiniSat22 从同一边表重新求两份正见证。对每条边的每种允许色设一个变量，逐边至少一个、同边两两互斥、同点邻边同色互斥。普通问题每边允许 $1,2,3$，真色问题每边使用其实际表。两个模型都直接验色，不以求解器报告代替核验。不同版本可输出不同见证。两次求解与手证共用输入，均为作者自查。没有依赖求解器的不可满足判定，未引入消重、CEGIS 或额外证书库。

## 6　检索与方法边界

本轮先核对项目原稿，再联网查一般问题和子问题。查阅范围截至本机 2026-12-27，网页、摘要和登记项未穷尽。所查范围未见一般静态 LECC 的完整解答，也未见直接处理这条 K 与 D 析取的结果。这仅说明本轮检索范围。

- [arXiv 美式拼写](https://arxiv.org/search/?query=%22list+edge+coloring%22+conjecture&searchtype=all)与[英式拼写](https://arxiv.org/search/?query=%22list+edge+colouring%22+conjecture&searchtype=all)之外，查了 [cubic](https://arxiv.org/search/?query=%22list+edge+colouring%22+cubic&searchtype=all)、[匹配延伸](https://arxiv.org/search/?query=%22list+edge+coloring%22+matching+extension&searchtype=all)和 [Kempe 交换](https://arxiv.org/search/?query=%22edge+coloring%22+Kempe+cubic&searchtype=all)。[Jafari 预印本 v2](https://arxiv.org/abs/2608.22895v2)摘要涉及特定完全图和删匹配族，只核范围。
- [Edwards 等原文定理 8](https://arxiv.org/pdf/1407.4339)考虑次三正则多重图用统一四元调色板延伸预染匹配。这里每条边另禁一色，不能直接套用。[Cranston–Rabern 原文定义 1](https://arxiv.org/pdf/1507.05600)对顶点色表和所有至多二元的划分量化，和本题边表的固定辅助图规则有区别。正文手证无需引用上述结果。
- [Palomar coloring](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring) 与 [colouring](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring) 返回修订 4680，另查 cubic list edge colouring、edge choosability、precolored matching、Kempe cubic、cubic maximal matching list edge coloring 和 list edge colouring reducible configurations。检到在线分离、渐近结果等登记，若干细项为空。登记未当作本题的形式化证明。
- GitHub 检索 [coloring](https://api.github.com/search/repositories?q=list+edge+coloring)、[colouring](https://api.github.com/search/repositories?q=list+edge+colouring) 与 [cubic edge choosability](https://api.github.com/search/repositories?q=cubic+edge+choosability)。[静态 Lean 题面](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean)所见版本保留占位。[在线分离的固定版本源码](https://raw.githubusercontent.com/truth-mines/online-list-edge-colouring-counterexample/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)给出八点图离线 3、在线 4 的定理声明。未重新编译这些外部工程。
- 核对 [NetworkX 3.6.1 匹配实现](https://github.com/networkx/networkx/blob/networkx-3.6.1/networkx/algorithms/matching.py)中的极大性与最大基数的区别，以及 [PySAT 接口](https://github.com/pysathq/pysat/blob/master/pysat/solvers.py)和本机实现。这里直接用孤点给出全体匹配的证书，另以 SAT 构造正见证。项目 ATG/STAR_EXTENSION.md §1 要求未覆盖点独立，本例强制出现相邻未覆盖点，该条件在延伸前已失败，故未用张量结论。
- 原项目依据为 A53/LECC_KELSHI_RELEASE.md §§2–6、A53/LECC_INTERFACE_COMPONENTS.md §§1–4.3、A53/LECC_INTERFACE_REDUCTIONS.md §2.1 和 A53/LECC_TWO_COLOUR_DESCENT.md §2。§1 已重述本题实际用到的规则。

## 附录 A　原始边表

每行的表列按真色集合解读，例如 234 表示 $\{2,3,4\}$。两份染色均按边号递增给出，程序也逐边保留同一数据。

|边号|端点 $u$|端点 $v$|表|普通行 $r$|真色 $c$|
|---:|---:|---:|---:|---:|---:|
|1|1|2|234|2|3|
|2|2|3|234|3|4|
|3|3|4|234|2|3|
|4|1|18|234|3|2|
|5|1|19|234|1|4|
|6|2|20|234|1|2|
|7|4|22|234|3|2|
|8|4|23|234|1|4|
|9|3|24|234|1|2|
|10|5|6|134|1|4|
|11|6|7|134|3|1|
|12|7|8|134|1|4|
|13|5|19|134|3|3|
|14|5|20|134|2|1|
|15|6|17|134|2|3|
|16|8|23|134|3|3|
|17|8|24|134|2|1|
|18|7|21|134|2|3|
|19|9|10|124|2|1|
|20|10|11|124|3|2|
|21|11|12|124|2|1|
|22|9|20|124|3|4|
|23|9|17|124|1|2|
|24|10|18|124|1|4|
|25|12|24|124|3|4|
|26|12|21|124|1|2|
|27|11|22|124|1|4|
|28|13|14|123|1|2|
|29|14|15|123|3|3|
|30|15|16|123|1|2|
|31|13|17|123|3|1|
|32|13|18|123|2|3|
|33|14|19|123|2|1|
|34|16|21|123|3|1|
|35|16|22|123|2|3|
|36|15|23|123|2|1|

## 附录 B　完整复算脚本

~~~python
"""A fixed positive colouring certificate and structural obstructions. Python 3.10+."""
from itertools import combinations
import sys

# edge id, endpoints, actual list, ordinary row, list colour
DATA = """
 1  1  2 234 2 3
 2  2  3 234 3 4
 3  3  4 234 2 3
 4  1 18 234 3 2
 5  1 19 234 1 4
 6  2 20 234 1 2
 7  4 22 234 3 2
 8  4 23 234 1 4
 9  3 24 234 1 2
10  5  6 134 1 4
11  6  7 134 3 1
12  7  8 134 1 4
13  5 19 134 3 3
14  5 20 134 2 1
15  6 17 134 2 3
16  8 23 134 3 3
17  8 24 134 2 1
18  7 21 134 2 3
19  9 10 124 2 1
20 10 11 124 3 2
21 11 12 124 2 1
22  9 20 124 3 4
23  9 17 124 1 2
24 10 18 124 1 4
25 12 24 124 3 4
26 12 21 124 1 2
27 11 22 124 1 4
28 13 14 123 1 2
29 14 15 123 3 3
30 15 16 123 1 2
31 13 17 123 3 1
32 13 18 123 2 3
33 14 19 123 2 1
34 16 21 123 3 1
35 16 22 123 2 3
36 15 23 123 2 1
"""

# (a,b) -> vertices of a simple path. Interior edges allow both colours.
PATHS = {
    (1, 2): [2, 20, 9, 10, 11, 12, 24, 8],
    (1, 3): [2, 20, 5, 6, 7, 8, 24, 12],
    (1, 4): [1, 19, 5, 6, 7, 8, 23, 15],
    (2, 3): [5, 20, 2, 3, 24, 12],
    (2, 4): [5, 19, 1, 2, 3, 4, 23, 15],
    (3, 4): [10, 18, 1, 2, 3, 4, 22, 16],
}
if not __debug__:
    raise SystemExit("Run without -O or -OO.")
Q = {1, 2, 3, 4}
V = set(range(1, 25))
E, L, row, actual, edge_id = {}, {}, {}, {}, {}
inc = {v: set() for v in V}
for line in DATA.strip().splitlines():
    n, u, v, label, r, c = line.split()
    n, u, v = int(n), int(u), int(v)
    key = frozenset([u, v])
    assert n == len(E) + 1 and key <= V and len(key) == 2 and key not in edge_id
    E[n] = (u, v)
    edge_id[key] = n
    inc[u].add(n)
    inc[v].add(n)
    L[n] = set(map(int, label))
    assert len(label) == len(L[n]) == 3 and L[n] < Q
    row[n], actual[n] = int(r), int(c)
assert len(E) == 36 and set.union(*L.values()) == Q
assert all(len(s) == 3 for s in inc.values())

def colour_check(col, lists):
    assert col.keys() == E.keys()
    assert all(col[e] in lists[e] for e in E)
    assert all(len({col[e] for e in s}) == len(s) for s in inc.values())

ordinary = {e: {1, 2, 3} for e in E}
colour_check(row, ordinary)
colour_check(actual, L)

def path_ids(vs):
    return [edge_id[frozenset([u, v])] for u, v in zip(vs, vs[1:])]

odd = [1, 19, 5, 20, 2, 1]
assert odd[0] == odd[-1] and len(set(odd)) == len(odd)-1
assert len(path_ids(odd)) % 2 == 1
print("Input: simple cubic, n=24 m=36, odd cycle", odd, "both colourings OK")

def reached(start, adj):
    seen, stack = {start}, [start]
    while stack:
        for w in adj(stack.pop()):
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return seen

def other(v, e):
    x, y = E[e]
    return x + y - v

# Every prohibited cut is itself a deletion set in this loop.
trials, trivial = 0, 0
for size in range(4):
    for gone in combinations(E, size):
        trials += 1
        unseen = V.copy()
        parts = []
        while unseen:
            u = min(unseen)
            comp = reached(u, lambda v: (other(v, e) for e in inc[v] if e not in gone))
            parts.append(len(comp))
            unseen -= comp
        if len(parts) > 1:
            assert size == 3 and sorted(parts) == [1, 23], (gone, parts)
            trivial += 1
assert (trials, trivial) == (7807, 24)
print("Cuts: checked", trials, "deletions; disconnected", trivial, "all 1+23")

# K: I is forced into Z for every matching, even before maximality.
for a in sorted(Q):
    I = {v for v in V if all(a not in L[e] for e in inc[v])}
    bad = {v for v in I if sum(other(v, e) in I for e in inc[v]) >= 2}
    assert bad
    # The displayed solution itself has four maximal classes outside K.
    F = {e for e in E if actual[e] == a}
    Z = {v for v in V if not (inc[v] & F)}
    assert len(F) == 9 and Z == I | {17+(a%4), 21+(a%4)}
    assert all(a not in L[e] or u not in Z or v not in Z for e, (u,v) in E.items())
    print("K", a, "forced", sorted(I), "b>=2 at", sorted(bad), "maximal class size", len(F))

# Recover maximal same-list blocks as line-graph components.
def line(e):
    u, v = E[e]
    return (inc[u] | inc[v]) - {e}

B = {i: {e for e in E if i not in L[e]} for i in Q}
for i, block in B.items():
    assert len(block) == 9
    assert reached(min(block), lambda e: line(e) & block) == block
at = {v: {i for i in Q if inc[v] & B[i]} for v in V}
J = sum(len(s)-1 for s in at.values())
cost = sum(3-len(L[e] & L[f]) for s in inc.values() for e, f in combinations(s, 2))
assert (J, cost) == (16, 24)
print("Blocks: 4 x 9 edges; score", (J, cost, len(E)))

# D1: actual symbol supports, one component for each true colour.
H = {i: set().union(*(s for s in at.values() if i in s)) - {i} for i in Q}
assert all(H[i] == Q-{i} for i in Q)
support = {c: {i for i in Q if c in L[min(B[i])]} for c in Q}
for S in support.values():
    assert reached(min(S), lambda i: H[i] & S) == S
for i in Q:
    for j in H[i]:
        assert len(support[j] & support[i]) == 2
print("D1: H=K4, every difference pair has two common blocks")

# D2: t=0 inside each block, plus one certified cross-edge in H_ab.
assert set(PATHS) == set(combinations(sorted(Q), 2))
for (a, b), vs in PATHS.items():
    assert len(set(vs)) == len(vs)
    es = path_ids(vs)
    assert es[0] in B[a] and es[-1] in B[b]
    assert L[es[0]] & {a,b} == {b} and L[es[-1]] & {a,b} == {a}
    assert (len(es)-2) % 2 == 1 and all({a,b} <= L[e] for e in es[1:-1])
    singles = {e for e in E if len(L[e] & {a,b}) == 1}
    assert singles == B[a] | B[b]
    def certified(e):
        nbr = {f for f in line(e) & singles if L[e] & {a,b} == L[f] & {a,b}}
        if e in (es[0], es[-1]):
            nbr |= {es[0], es[-1]} - {e}
        return nbr
    assert reached(es[0], certified) == singles
    print("D2", a, b, "edge ids", es, "connected", len(singles))

# D3: U_v=S forces all rows for every global r and every bijection pi.
for i in sorted(Q):
    S = Q-{i}
    W = {v for v in V if inc[v] & B[i] and inc[v] - B[i]}
    assert len(W) == 6
    for v in W:
        outside = inc[v] - B[i]
        assert len(outside) == 2 and S & set.union(*(L[e] for e in outside)) == S
    slots = sum(len(inc[v] - B[i]) for v in W)
    assert len(W) > 2 and slots > 3
    print("D3", i, "one forced group", sorted(W), "outside incidences", slots)
print("PASS: list-colourable; K, D1, D2 and D3 all fail")

# Optional second construction. Only positive SAT models are used.
if "--sat" in sys.argv:
    from pysat.solvers import Solver
    for kind, lists in [("ordinary", ordinary), ("list", L)]:
        x = {(e, c): 4*(e-1)+c for e in E for c in lists[e]}
        with Solver(name="m22") as solver:
            for e in E:
                solver.add_clause([x[e,c] for c in sorted(lists[e])])
                for c, d in combinations(sorted(lists[e]), 2):
                    solver.add_clause([-x[e,c], -x[e,d]])
            for edges in inc.values():
                for e, f in combinations(sorted(edges), 2):
                    for c in lists[e] & lists[f]:
                        solver.add_clause([-x[e,c], -x[f,c]])
            assert solver.solve()
            positive = {z for z in solver.get_model() if z > 0}
            chosen = {e: c for (e,c), var in x.items() if var in positive}
            colour_check(chosen, lists)
            print("SAT", kind, "".join(str(chosen[e]) for e in E))
~~~

## 附录 C　本机运行记录

前面的 PASS 即为标准库检验结论。末两行是附加 SAT 模型，数字串从左至右对应边号 1 至 36。

~~~text
Input: simple cubic, n=24 m=36, odd cycle [1, 19, 5, 20, 2, 1] both colourings OK
Cuts: checked 7807 deletions; disconnected 24 all 1+23
K 1 forced [1, 2, 3, 4] b>=2 at [2, 3] maximal class size 9
K 2 forced [5, 6, 7, 8] b>=2 at [6, 7] maximal class size 9
K 3 forced [9, 10, 11, 12] b>=2 at [10, 11] maximal class size 9
K 4 forced [13, 14, 15, 16] b>=2 at [14, 15] maximal class size 9
Blocks: 4 x 9 edges; score (16, 24, 36)
D1: H=K4, every difference pair has two common blocks
D2 1 2 edge ids [6, 22, 19, 20, 21, 25, 17] connected 18
D2 1 3 edge ids [6, 14, 10, 11, 12, 17, 25] connected 18
D2 1 4 edge ids [5, 13, 10, 11, 12, 16, 36] connected 18
D2 2 3 edge ids [14, 6, 2, 9, 25] connected 18
D2 2 4 edge ids [13, 5, 1, 2, 3, 8, 36] connected 18
D2 3 4 edge ids [24, 4, 1, 2, 3, 7, 35] connected 18
D3 1 one forced group [18, 19, 20, 22, 23, 24] outside incidences 12
D3 2 one forced group [17, 19, 20, 21, 23, 24] outside incidences 12
D3 3 one forced group [17, 18, 20, 21, 22, 24] outside incidences 12
D3 4 one forced group [17, 18, 19, 21, 22, 23] outside incidences 12
PASS: list-colourable; K, D1, D2 and D3 all fail
SAT ordinary 121323323212313313313212212323211211
SAT list 424323323414313313414212212323211211
~~~
