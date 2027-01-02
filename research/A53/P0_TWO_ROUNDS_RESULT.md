# P0 两轮外围交换的反例

2026-12-22 · 项目内部证明稿，附可直接检查的见证。尚未外审。

**结论**　存在一张 90 点、135 边的简单三连通平面三正则 Class-1 图，先删根，在所有普通三边分解、所有行对、所有完整分量子集和全部最终双射中，**至多两轮连正常补全都做不到，第三轮却能逃逸**。根为 $(34,64)$，$P=\{x,y,z\}$，仅用一个外色 $a$，$B=54$。三轮后的两个端点都缺 $x$。

这否定了“两轮总够”。图有合法列表解，因而不反驳 P0 第一类目标或离线列表边染色猜想。没有假设小图归纳命题，没有主张点数、表项数或翻转边数最少，也没有断定三轮对任意图足够。

## 1　文献范围和三项检查

本轮在 arXiv 用精确短语 “list edge colouring conjecture” 与 “list edge coloring conjecture” 分别检出 2 项和 6 项，另检索 cubic、edge-Kempe、multipoles、snarks、list edge、reconfiguration，并用 Crossref 补查。OpenAlex 返回 429，部分出版商只能读摘要。在能核对的资料中，未见一般离线 LECC 或本题先删根、限制两轮且可自由补异表边的直接解答。关键词检索不支持优先权断言。

- **期刊及作者稿。** Fiol–Vilaltella 的[期刊全文](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i1p45/pdf)和[作者稿](https://arxiv.org/abs/1308.0480)给出多极点的奇偶引理与开路径换色。belcastro–Haas 的[作者稿引理 3.3 和定理 3.4](https://arxiv.org/pdf/1209.1730)及[期刊记录](https://doi.org/10.1016/j.disc.2014.02.014)讨论三正则图的割与换色。本文把普通三色奇偶性用于完整图 $H$ 的起点。
- **适用范围。** Goedgebeur–Östergård [作者稿定理 5](https://arxiv.org/pdf/2105.01363)展示有多个交换类的三正则图族。不能普遍假定起点交换连通。Cranston 的[列表换色论文](https://arxiv.org/abs/2110.06191)在高最大度平面图上研究保表换色，未提供这里的两轮上界。[2026 年交换类论文](https://doi.org/10.1007/s00373-026-03060-6)本轮只据出版商摘要判断范围。
- **预印本与登记。** [Jafari 的预印本](https://arxiv.org/abs/2608.22895)摘要主张若干特殊图族的结果，未在本轮复核。[Palomar 000053](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json)与固定提交的 [Main.lean](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)已核对，未重编。以下证明和核验均针对新构造。

在线检查　Catlin 八点图的普通、离线列表、在线指标分别为 3、3、4。本题从开始就固定全部列表。  
核定向检查　只使用普通分解和双色分量，不假设线图有出度至多 2 的核完美定向。  
DP 检查　相邻边按相同的全局色名判冲突。扭转对应可破坏偶圈交替，本文不将结论外推到 DP 染色。

## 2　怎样认出两轮可达的染色

在 $H$ 上取任一正常普通三边染色，行号为 $1,2,3$，根所在行记为 1。记 $X=H-r$，$U$ 由 $X$ 中表恰为 $P$ 的边组成，$T=E(X)\setminus E(U)$，顶点始终保留。每轮全局选一个行对，在当前 $U$ 的这两行中翻转若干整分量，允许空操作。最后用任一双射把行号换成 $P$ 中的色，并从固定三列表任意补 $T$。下文“原行”指交换前的行号。

正常补全要求 $X$ 中相邻边异色。若根为 $uv$，记两端在 $X$ 上的用色集为 $F_u,F_v$。逃逸条件为 $x\notin F_u\cap F_v$ 或 $y\notin F_u\cup F_v$。

**两轮判据。** 固定起点，给定一个正常的 $X$ 上列表染色 $\phi$。它在至多两轮后可得，当且仅当存在原行 $k$ 和颜色 $c\in P$，同时满足

1. $U$ 上原第 $k$ 行的每条边都避开 $c$。
2. 如果一个顶点有两条 $U$ 边原来都不在第 $k$ 行，则其中恰有一条取 $c$。

**必要性。** 两轮选同一行对时，该行对的边集与各分量都不变，同一分量翻两次抵消。因此可合成一轮。用空操作补齐后，可以一律按两个不同行对讨论。设第一轮没动的行为 $k$，第二轮没动的行为 $h$，则 $h\ne k$。记最后双射把 $h$ 映成 $c$。原第 $k$ 行第一轮后仍是 $k$，第二轮不能进入 $h$。原来相邻的两条非 $k$ 行边在第一轮后仍占另外两行，恰有一条是 $h$。第二轮完整保留所有 $h$ 的位置，故两条要求成立。

**充分性。** 任选 $h\ne k$，余行为 $j$。给中间状态赋行号，原 $k$ 行仍取 $k$，其余边中最终色为 $c$ 的取 $h$，剩下的取 $j$。条件 1 和 2 保证中间状态正常，且 $h$ 的位置恰为最终色 $c$ 的位置。选任一把 $h$ 映成 $c$ 的双射，将最终颜色拉回行号。初态到中间状态保留 $k$，中间状态到末态保留 $h$。两个正常状态若完整保留某一行，其余两行在每个连通分量上都只能整体不动或整体互换，因为一条边的选择就决定相邻边，沿分量传递即可。单边分量也成立。两步均合法，$T$ 直接照 $\phi$ 补色。证毕。

下界只需要必要性。这样把所有行对次序和最终换名化成至多九种 $(k,c)$，不必猜两轮选了哪些路径。

## 3　五点构件强制一条边的颜色

固定 $(k,c)$。记另两行为 $f<g$，即 $\{f,g\}=\{1,2,3\}\setminus\{k\}$。任选 $q\in P\setminus\{c\}$，剩下的一色记为 $p$。记 $L_d=(P\setminus\{d\})\cup\{a\}$。五个顶点依次记为 $A,B,C,D,E$。从 $A,B,E$ 引出外边，分别称为 $K,J,I$。

~~~text
              J
              |
       C------B
       | \     \
       |  \     A------ K
       |   \   /
  I----E-----D
~~~

| 边 | 原行 | 列表 |
|---|---|---|
| $K,DE$ | $k$ | $P$ |
| $AB,I$ | $f$ | $P$，若 $I$ 是根则删去 |
| $AD,J$ | $g$ | $P$ |
| $BC$ | $k$ | $L_q=\{c,p,a\}$ |
| $CD$ | $f$ | $L_c=\{p,q,a\}$ |
| $CE$ | $g$ | $L_c=\{p,q,a\}$ |

**强制引理。** 满足第 2 节两项要求的任何正常补全，必有 $\phi(K)=p$。证明完全不用外边 $I$。

1. 在 $B$，边 $AB,J$ 是两条原非 $k$ 行的 $U$ 边，故恰有一条为 $c$。于是 $BC$ 避 $c$，只能取 $p$ 或 $a$。
2. 在 $C$，现在 $BC,CD,CE$ 都只能用 $\{p,q,a\}$，且三色各用一次。$DE$ 属于原第 $k$ 行，必须从 $\{p,q\}$ 取色，又须同时避开 $CD,CE$。故 $DE$ 与 $BC$ 同色，且这个颜色只能是 $p$。
3. $AB$ 邻接 $BC$，$AD$ 邻接 $DE$，所以 $AB,AD$ 都避 $p$。它们在 $A$ 相邻且都用 $P$，从而占去 $P$ 中另外两色。$K$ 被迫取 $p$。

将两份构件的 $A$ 点用同一条边 $K$ 连接，左右的 $q$ 分取 $P\setminus\{c\}$ 中不同的两色。左右强制出的 $p$ 也不同。因此该中心边排除 $(k,c)$。例如 $(k,c)=(1,x)$ 时，左侧 $BC$ 缺 $y$，中心边只能是 $z$。右侧 $BC$ 缺 $z$，中心边只能是 $y$。

## 4　完整图、普通分解与静态列表

顶点为 $0,\ldots,89$。每个起始编号 $b=0,5,\ldots,85$ 定义一份五点构件，$(A,B,C,D,E)=(b,b+1,b+2,b+3,b+4)$。内部的六条边及原行、列表全部由第 3 节给出。以下每行指定两份构件的起始编号及相连的中心边。$q$ 的顺序按 $x,y,z$ 去掉 $c$ 后从左到右。

| $k$ | $c$ | 左、右起始编号，即中心边 | 左、右 $q$ | 被要求的左、右中心色 |
|---|---|---|---|---|
| 1 | x | 0, 15 | y, z | z, y |
| 1 | y | 5, 10 | x, z | z, x |
| 1 | z | 20, 25 | x, y | y, x |
| 2 | x | 35, 50 | y, z | z, y |
| 2 | y | 30, 40 | x, z | z, x |
| 2 | z | 45, 55 | x, y | y, x |
| 3 | x | 70, 85 | y, z | z, y |
| 3 | y | 60, 65 | x, z | z, x |
| 3 | z | 75, 80 | x, y | y, x |

全部 27 条构件间边如下，**已含九条中心边和根**。每行左端为普通行号。除根外，全部取列表 $P$。

~~~text
1   0-15   5-10  20-25  34-64  39-44  49-79  54-59  69-74  84-89
2   4-14   9-66  19-29  24-81  30-40  35-50  45-55  61-71  76-86
3   1-6   11-41  16-21  26-56  31-36  46-51  60-65  70-85  75-80
~~~

根 $r=(34,64)$ 在原第 1 行，是起始编号 30 和 60 两份构件共用的 $I$ 边。求起点后先删它，再删 $T$。两端的构件仍可直接使用强制引理。全图共 $18\cdot6+27=135$ 条边，$X$ 有 134 条，$|U|=80$，$|T|=54$。每张异表只含一个外色，故 $B=54$。

**为什么覆盖每个普通起点。** 每个点关联的三条边行号互异，因此表中确实给出 Class-1 分解。以下所有收缩都在删根前进行，每次保留三角形的最小编号。

1. 每份先缩 $CDE$，再缩所成的 $ABC$，留下起始编号。共 36 次。
2. 对 $b=0,15,30,45,60,75$，各缩一次 $(b,b+5,b+10)$，得到三棱柱。上下三角形是 $(0,30,60)$ 和 $(15,45,75)$，对应边为 $(0,15),(30,45),(60,75)$。
3. 再缩 $(0,30,60)$，得到顶点为 $0,15,45,75$ 的 $K_4$。

反向看是 $K_4$ 上 43 次三角展开。展开保持简单性、连通性和平面性。删至多两个点时，若都在新三角形以外，收缩新三角形后由原图的三连通性判断。若至少一个在新三角形内，原图去掉被展开点及至多另一个点后仍连通，而新三角形剩下的部分连通且至少保留一条外接边。因此图也三顶点连通。

任一普通分解中，每个色类是完美匹配，在三角形的三个点上必穿出奇数条边。三类共穿出三条，故恰好各一条。给定外边三色后，三角形内部延拓唯一。收缩和展开在普通分解之间给出双射，$K_4$ 模整体换名只有一份。因此任意起点都可以还原到表中行名，同时重命名交换行对和末尾双射即可，根行归一化也不影响这一点。

**下界收束。** 若有至多两轮的正常补全，第 2 节给出一对 $(k,c)$。上表相应行的左右两份构件共同要求一条真实的 $U$ 边同时取两个不同颜色，矛盾。整个推理没有对根端用色或逃逸另加要求。

## 5　三轮见证与无条件逃逸解

以第 4 节普通分解起步，先删根，再删异表边。在下表每行的当前双色子图中，同时翻转列出的全部路径，不动其余分量。连字符按顶点依次连接，单条边也表示一个整分量。分量数只计含边的分量。

| 轮次 | 行对 | 翻转的完整路径 | 当前分量总数 | 翻转边数 |
|---|---|---|---:|---:|
| 1 | 2,3 | 9-66　31-36　49-48-45-55-58-59 | 18 | 7 |
| 2 | 1,3 | 1-6　16-21　36-35-38　83-84-89-88 | 17 | 7 |
| 3 | 2,3 | 6-5-8 | 21 | 2 |

最后取 $1\mapsto x,2\mapsto y,3\mapsto z$。按起始编号 $0,5,\ldots,85$ 排列，每组三字符依次给出 $BC,CD,CE$ 的补色。

~~~text
ayz yza xaz ayz zya xya axz xaz yxz yxa yaz axy zxa yxa zay zxy zay azy
~~~

也可以直接读取 $X$ 的完整列表解。每条边写成较小端点在前的二元组，按数值字典序排列，去掉根后依次使用下列 134 个字符。

~~~text
yzxaxyzxyzyxyzaxzyzxzazxyzaxyzxyyzxzyaxyyzxzyaxxzyayxzyzxyxazyxxzyxzyxyzyzxazxxzyazyxxyaxyzxyzzyxazxyyxazxxyzzayzxyzzyxyzxyzayxzxyazyx
~~~

$(32,34),(33,34)$ 分别取 $z,y$，$(62,64),(63,64)$ 分别取 $a,z$。所以 $F_{34}=\{y,z\}$，$F_{64}=\{a,z\}$，两端均缺 $x$。还可以在最后把根按 $x$ 加回。不允许根参与任何一次交换。结合下界，最少轮数恰为 3。

## 6　发现过程与复核范围

发现阶段把三端口构件的可行边界记为颜色三元组集合。在原第 $k$ 行避 $c$ 以及另两行相遇必须用一次 $c$ 的条件下，从单点开始，用三角展开合并三个边界关系，固定相同端口列表并保留较小的可行集。四色端口每个只有 $P$ 或缺一种内色的三张异表可选。到五点出现中心端口只能取一个颜色的关系，随即转向拼接与见证核对。三轮见证用 PySAT 1.9.dev27 的 Glucose 4 接口找到，在同一图、同一行对次序下用 RC2 缩短翻转记录。本文下界不依赖该搜索或优化。

**标准库核验。** 将附录 A 的代码保存为 verify.py，使用 Python 3.10 以上版本执行下列命令。保持断言开启。第一条只做验证，第二条还写出完整逐边数据。CSV 的 H_row 是原分解，L_X 为删根后的列表，U_0 至 U_3 是交换前后各步的行号，X_color 为最终色。空白表示该边不属于对应层。

~~~text
python verify.py
python verify.py --csv
~~~

检查器核对了 43 次三角收缩，在 18 份构件上分别枚举 $3^8$ 种局部选色，连 $I$ 边都忽略。每份恰余 3 种局部选色，中心颜色相同。它还在每一轮重新求分量，逐边核表，逐点查冲突。本机另用 NetworkX 3.6.1 得到连通、点连通度 3、平面性为真。这些检查由本轮同一工作过程完成，尚无外部独立审查。

**额外的全图不可满足证书。** 附录 B 从 CSV 仅读取两个端点和列表。它不使用给定起点、五点结构、三角收缩或强制引理。每个变量组恰选一项，相邻边不得同色。四层依次是 $H$ 全部普通行、第一轮后 $U$ 行、第二轮后 $U$ 行、$X$ 最终列表色。每轮全局选一个保持不动的行，并逐边约束该行前后成员相同。由第 2 节的分量论证，这恰好允许其余两行的任意整分量翻转。末层任选六个双射之一，异表边只受列表和相邻冲突约束。

不固定根行，不做对称约化，不要求逃逸，允许两轮选同一行对和空操作。所得 1,299 个变量、7,682 个子句的 CNF 在 CaDiCaL 3.1.1 默认单线程、文本证明模式下返回 20 和 UNSATISFIABLE。DRAT-trim 检查通过并转出 LRAT，lrat-check 再检查通过，两者均返回 0 并打印 VERIFIED。证书验证的是该 CNF 的不可满足性。图和规则与 CNF 的对应关系由上述编码及源码给出。

如只持有本 Markdown，可先用附录 A 生成 edges.csv，再将附录 B 保存为 audit.py。完整复现包另含原始 CNF、两份证明、检查记录和示意图。以下重建命令请在单独目录执行，避免覆盖归档文件。

~~~text
python verify.py --csv
python audit.py
cadical --no-binary two.cnf two.drat
drat-trim two.cnf two.drat -L two.lrat
lrat-check two.cnf two.lrat
~~~

在已有归档目录可用 `python audit.py --compare` 比对重新生成的输入，并直接执行 `lrat-check two.cnf two.lrat`。工具源见 [CaDiCaL](https://github.com/arminbiere/cadical/tree/601d873c26b9061c6f35a5a39d59a18ed175010e) 和 [DRAT-trim / LRAT-check](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985)。

## 附录 A　完整标准库检查器与图数据

~~~python
"""P0: exact distance three. Requires only Python 3.10+."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from sys import argv

if not __debug__:
    raise RuntimeError("Run without -O")
P, R = "xyz", (1, 2, 3)
V = set(range(90))
root = (34, 64)
# k, c, left A, right A. On the left omit the earlier q in xyz minus c.
pairs = [(1,"x",0,15), (1,"y",5,10), (1,"z",20,25),
         (2,"x",35,50), (2,"y",30,40), (2,"z",45,55),
         (3,"x",70,85), (3,"y",60,65), (3,"z",75,80)]
links = {1:[(0,15),(5,10),(20,25),(34,64),(39,44),(49,79),(54,59),
            (69,74),(84,89)],
         2:[(4,14),(9,66),(19,29),(24,81),(30,40),(35,50),(45,55),
            (61,71),(76,86)],
         3:[(1,6),(11,41),(16,21),(26,56),(31,36),(46,51),(60,65),
            (70,85),(75,80)]}
fill = ("ayz yza xaz ayz zya xya axz xaz yxz yxa yaz axy "
        "zxa yxa zay zxy zay azy").split()
# Paths are vertex sequences. Each must be a complete current component.
steps = [((2,3), [(9,66),(31,36),(49,48,45,55,58,59)]),
         ((1,3), [(1,6),(16,21),(36,35,38),(83,84,89,88)]),
         ((2,3), [(6,5,8)])]
H, L, marked, labels = {}, {}, {}, {}


def add(e, i, omit=None):
    u, v = e
    assert u in V and v in V and u < v and e not in H and i in R
    H[e] = i
    if e != root:
        L[e] = P if omit is None else P.replace(omit, "") + "a"
        assert len(set(L[e])) == len(L[e]) == 3


for row in R:
    for e in links[row]:
        add(e, row)
assert {(k,c) for k,c,_,_ in pairs} == set(product(R,P))
for k,c,u,v in pairs:
    assert H[u,v] == k and L[u,v] == P
    f, g = sorted(set(R) - {k})
    for base,q in zip([u,v], P.replace(c,""), strict=True):
        A,B,C,D,E = range(base, base+5)
        labels[A] = k,c,q
        add((A,B),f)
        add((A,D),g)
        add((B,C),k,q)
        add((C,D),f,c)
        add((C,E),g,c)
        add((D,E),k)
        for e,a in zip([(B,C),(C,D),(C,E)], fill[A//5], strict=True):
            marked[e] = a
assert sorted(labels) == list(range(0,90,5))
U = {e for e in L if L[e] == P}
T = set(L) - U
assert set(marked) == T
assert (len(H),len(L),len(U),len(T)) == (135,134,80,54)
assert sum(len(set(l)-set(P)) for l in L.values()) == 54
assert set(H)-set(L) == {root} and H[root] == 1
inc = {v:{e for e in H if v in e} for v in V}
assert all(sorted(H[e] for e in es) == list(R) for es in inc.values())
for A,(k,c,q) in labels.items():
    B,C,D,E = range(A+1,A+5)
    # The only external edges needed in the local contradiction.
    assert inc[A] <= U and inc[B]-{(B,C)} <= U
    assert len(inc[B] & U) == 2 and all(H[e] != k for e in inc[B] & U)
    assert H[D,E] == k and (D,E) in U
print("H 90 135 | root",root,"| X 134 | U 80 | T 54 | B 54")


def check_contractions():
    # Contract CDE triangles, the outer triangles, the 6 groups,
    # then one face of the triangular prism. Check every resulting row.
    graph = H.copy()
    def contract(a,b,c):
        S = {a,b,c}
        assert len(S) == 3 and all(e in graph for e in combinations(sorted(S),2))
        new = {}
        for e,i in graph.items():
            if set(e) <= S:
                continue
            t = tuple(sorted(a if x in S else x for x in e))
            assert t not in new
            new[t] = i
        graph.clear()
        graph.update(new)
        for v in {x for e in graph for x in e}:
            assert sorted(i for e,i in graph.items() if v in e) == list(R)
    for A in sorted(labels):
        contract(A+2,A+3,A+4)
        contract(A,A+1,A+2)
    for a in range(0,90,15):
        contract(a,a+5,a+10)
    contract(0,30,60)
    assert set(graph) == set(combinations([0,15,45,75],2))
    print("43 triangle contractions -> K4 | one ordinary decomposition up to names")


def check_forcing():
    # Columns: K at A, AB, AD, external at B, BC, CD, CE, DE.
    # The E-port is deliberately omitted in every test.
    for A,(k,c,q) in labels.items():
        B,C,D,E = range(A+1,A+5)
        edges = [next(e for e in inc[A] if H[e] == k), (A,B), (A,D),
                 next(e for e in inc[B] if e[0]//5 != e[1]//5),
                 (B,C), (C,D), (C,E), (D,E)]
        assert len(set(edges)) == 8 and set(edges) <= set(L)
        assert [H[e] for e in edges[:4]] == [k, min(set(R)-{k}),
                                             max(set(R)-{k}), max(set(R)-{k})]
        counts = Counter()
        for z in product(*(L[e] for e in edges)):
            K,ab,ad,b,bc,cd,ce,de = z
            if c in (K,de) or c not in (ab,ad) or c not in (ab,b):
                continue
            if all(len(set(z[i] for i in ids)) == len(ids)
                   for ids in [(0,1,2),(1,3,4),(4,5,6),(2,5,7),(6,7)]):
                counts[K] += 1
        assert counts == Counter({P.replace(c,"").replace(q,""):3}), (A,counts)
    print("18 local checks x 3^8 | 3 survivors per side, 1 forced color")
    print("9 incompatible center edges | 0 possible completions in <= 2 rounds")


def proper(colors):
    for v in V:
        vals = [colors[e] for e in inc[v] if e in colors]
        assert len(set(vals)) == len(vals), (v,vals)


def replay():
    state = {e:H[e] for e in U}
    history = [state.copy()]
    proper(state)
    for (i,j),paths in steps:
        pool = {e for e in U if state[e] in (i,j)}
        components = set()
        while pool:
            stack = [pool.pop()]
            part = set(stack)
            while stack:
                for v in stack.pop():
                    adjacent = pool & inc[v]
                    pool -= adjacent
                    part |= adjacent
                    stack.extend(adjacent)
            components.add(frozenset(part))
        flip = set()
        for path in paths:
            part = frozenset(tuple(sorted(e)) for e in zip(path,path[1:]))
            assert len(part) == len(path)-1 and part in components and not flip & part
            flip |= part
        for e in flip:
            state[e] = i+j-state[e]
        proper(state)
        history.append(state.copy())
        print("pair",i,j,"| components",len(components),"| selected",len(paths),
              "| flipped edges",len(flip))
    W = {e:P[state[e]-1] for e in U} | marked
    assert set(W) == set(L) and all(W[e] in L[e] for e in W)
    proper(W)
    ends = [{W[e] for e in inc[v] if e != root} for v in root]
    assert ends == [set("yz"),set("az")]
    assert "x" not in (ends[0]&ends[1]) or "y" not in (ends[0]|ends[1])
    proper(W | {root:"x"})
    print("F_34 = {y,z}, F_64 = {a,z} | root can even be reinserted with x")
    print("X (lex order)", "".join(W[e] for e in sorted(W)))
    if "--csv" in argv:
        rows = ["id,u,v,H_row,L_X,part,U_0,U_1,U_2,U_3,X_color"]
        for idx,e in enumerate(sorted(H),1):
            part = "root" if e == root else "U" if e in U else "T"
            rows.append(",".join(map(str,[idx,*e,H[e],L.get(e,""),part,
                                      *(z.get(e,"") for z in history),W.get(e,"")])))
        Path("edges.csv").write_bytes(("\n".join(rows)+"\n").encode("ascii"))
    print("PASS | minimum rounds = 3")


if __name__ == "__main__":
    check_contractions()
    check_forcing()
    replay()
~~~

## 附录 B　可选全图 SAT 编码

~~~python
"""Optional direct two-round CNF from edges.csv, with no starting symmetry fixed."""
import csv
import itertools as it
from pathlib import Path
import sys


def encode(table):
    rows, edges, blocks, cnf = (1,2,3), {}, {}, []
    fresh = it.count(1)
    for r in table:
        e = int(r["u"]), int(r["v"])
        assert e[0] < e[1] and e not in edges
        edges[e] = r["L_X"]
    X = {e for e in edges if edges[e]}
    U = {e for e in X if set(edges[e]) == set("xyz")}
    assert set(edges)-X == {(34,64)}
    assert (len(edges),len(X),len(U)) == (135,134,80)
    vertices = sorted({a for e in edges for a in e})
    assert vertices == list(range(90))
    def one(name, keys):
        d = {k:next(fresh) for k in keys}
        blocks[name] = d
        cnf.append(list(d.values()))
        cnf.extend([-a,-b] for a,b in it.combinations(d.values(),2))
        return d
    def bind(g, a, b):
        cnf.extend([[-g,-a,b], [-g,a,-b]])
    for t,domain in enumerate((edges,U,U,X)):
        for e in sorted(domain):
            one((t,e), rows if t<3 else edges[e])
        for v in vertices:
            for e,f in it.combinations(sorted(e for e in domain if v in e),2):
                left,right = blocks[t,e],blocks[t,f]
                for a in left:
                    if a in right:
                        cnf.append([-left[a],-right[a]])
    for t in (1,2):
        choices = one(("fixed",t),rows)
        for i,g in choices.items():
            for e in sorted(U):
                bind(g,blocks[t-1,e][i],blocks[t,e][i])
    perm = one("bijection", it.permutations("xyz"))
    for p,g in perm.items():
        for e in sorted(U):
            for i,c in enumerate(p,1):
                bind(g,blocks[2,e][i],blocks[3,e][c])
    return next(fresh)-1,cnf


if __name__ == "__main__":
    with open("edges.csv",encoding="ascii",newline="") as f:
        n,clauses = encode(csv.DictReader(f))
    result = [f"p cnf {n} {len(clauses)}"]
    result += [" ".join(map(str,c))+" 0" for c in clauses]
    data = ("\n".join(result)+"\n").encode("ascii")
    if "--compare" in sys.argv:
        assert data == Path("two.cnf").read_bytes()
        print("Exact match with archived input")
    else:
        Path("two.cnf").write_bytes(data)
    print(result[0])
~~~
