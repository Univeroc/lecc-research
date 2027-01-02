# 从局部色支撑的压缩到不可等量分组的坏表

2027-01-02　四十人协作 compression。接续 [极值坏表](../../COLOUR_COMPRESSION.md)、[局部改表](../../LECC_STAR_SEPARATION.md)、[等量分组](../../../A53/LECC_PALETTE_BLOCKS.md)。本轮手证自查，未作独立审查、Lean 验收或首创性判断。

**在线检查**　需要先看全体静态表，再按颜色支撑分量选择压缩位置。没有在线推论。  
**核定向检查**　不假设一般线图具有核完美定向。  
**DP 检查**　每条边两端必须共用真色。对任意 DP 对应，沿路交换及按原名读回两步都不成立。
## 1　同图严格降步

对固定普通正常 $k$ 边可染的有限无自环多重图，每边恰有 $k$ 项，平行边按身份计。固定两个真色 $a,b$。把交于这两色的部分为 $\{a\},\{b\},\{a,b\},\varnothing$ 的边分别记为 $A,B,C,D_0$。$U=A\cup B$ 为单选边集，在其上记 $\sigma=0,1$ 对应 $A,B$。

在 $U$ 上造图 $J$。若有一条简单路，首末是两条不同单选边 $e,f$，中间为 $t$ 条 $C$ 边，且
$$
 t\equiv \sigma(e)+\sigma(f)\pmod 2,
$$
就连 $ef$。也允许序列首尾的外端重合且全序列为偶圈，包括平行二圈。此处 $t=0$ 合法。等价地可以只取在路和偶圈并的某个双色交替段上相继出现、原表不能同时满足的单选对。不要求余边可染。

**定理一。** 取 $J$ 任意若干整分量的并 $S$，只在 $S$ 上交换 $a,b$ 的列入资格。每份改表部分解都能在同一批已染边上读回原表，且不动任何实际用其他颜色的边。各点所见色数不增，各对相邻表交大小不减，旧同表邻边仍同表。若相邻的 $A,B$ 边有且只有一条入 $S$，则
$$
 D=\sum_v\sum_{\{e,f\}\subseteq\delta(v)}(k-|L(e)\cap L(f)|)
$$
严格下降。

**证明。** 在改表解中取实际用 $a,b$ 的边，得到路和偶圈之并。每个分量只需选一个交替相位。在相继出现的两个单选位置间，间隔 $t$ 条双选边，交替要求两端资格的异或为 $t+1\pmod2$。若原表违反，则二者在 $J$ 中相连，被同时翻转或同时保留，改表也违反，矛盾。故全部相继要求在原表一致，沿路或圈重取相位即成。无单选边时原样保留。一条单选边时相位由它决定。只取实际解中的双色边，未把不同解拼接。反向未主张每份旧解都能保持。

同星同侧单选边因 $t=0$ 全在同一分量，故不会被拆开。双选边保留两色，异侧单选相遇时只可能新增一个公共色。逐对及逐星的结论随即成立。相邻平行边贡献按两个端点都计入。

这与[极值坏表 §3](../../COLOUR_COMPRESSION.md)的固定频数分量不等式有同一相位依据。这里的图只读列表，给出逐邻对单调性、部分解读回和固定原图上的严格下降。与[旧支撑拆名 §2.1](../../../A53/LECC_INTERFACE_REDUCTIONS.md)相比，允许不同真色在别处已同表，读回时可改变共同支撑上的实际颜色。

## 2　可线性检查的割与圈

每对 $a,b$ 单独处理。令 $F$ 为 $A\cup B\cup C$ 的边图，保留母图端点。造两层图，点为 $(v,i)$，$i\in\{0,1\}$。每条 $C$ 边 $uv$ 加入连接 $(u,i),(v,1-i)$ 的两条边。每条单选边 $uv$ 只加一条连接 $(u,\sigma),(v,\sigma)$ 的边。取这张图中任意连通分量所含的单选边作为 $S$。每条 $J$ 邻接都在这张图的一个分量中，故定理一适用。每对色只需一次线性时间连通性检查。两层图允许重复的走法，未断言其划分恰等于 $J$。

若某个 $F$ 分量上 $C$ 是一个割，即有二值点标号 $h$ 使
$$
 h(u)\oplus h(v)=1_{uv\in C},
$$
则 $(v,i)$ 上的 $h(v)\oplus i$ 沿两层边恒定。把值为一的单选边全翻，所得每条单选边都只列 $h(u)=h(v)$ 指定的色。于是这一分量内所有相邻异侧单选对同时消失。这一割条件等价于每个圈都经过偶数条 $C$ 边，可沿生成树赋值再查非树边。

**直接后果。** 固定最少边坏图，再取 $D$ 最小坏表。在每个异表相邻对 $e,f$ 上，任取 $a\in L(e)\setminus L(f)$ 和 $b\in L(f)\setminus L(e)$，两边必在同一 $J$ 分量中。更具体地，在它们的公共端点 $v$，两层副本之间必须有路。故其 $F$ 分量必有经过奇数条 $C$ 边的圈。这些结论可逐一用于同一张极小坏表。只需有限个边表项，换名后候选有限。也可在最少边前先最小化[局部超额](../../LECC_STAR_SEPARATION.md)以同时取得该稿的局部连通性，但此时少边归纳必须查超额不增。

**严格差别。** 四圈依次给表 $axy, abx, abx, bxy$。两色 $a,b$ 的支撑都连通且已有共同表。两条单选边相邻，$C$ 是连续两边，构成割。翻 $bxy$ 为 $axy$ 严降 $D$。对这一对，按原支撑分量直接合名会使两张中间表长度减一。这里保留它们并允许重新交替。四圈本来可染，此例只比较规则。

## 3　部分解读回的精确边界

若要求每份改表部分解都能保持已染边集、实际双色边集及所有非双色赋值地读回，定理一的条件也必要。若 $S$ 切开一条 $J$ 边，只染见证路或偶圈，余边全空。改表恰修正这对相位冲突，存在双色交替解。恢复原表后首末不能同时满足，故不存在所需读回。这个必要性不适用于只需救一份完整解的任务。

**同时得出的频次限制。** 在最少边后取 $D$ 最小，再取 $\sum_c n_c^2$ 最大，其中 $n_c$ 为列出 $c$ 的边数。此时 $n_a\ge n_b$ 蕴含每个 $J$ 分量有至少同数的 $A$ 边和 $B$ 边，即 $|A\cap S|\ge |B\cap S|$。否则翻该分量，$D$ 不增且按[旧频次公式](../../COLOUR_COMPRESSION.md)平方和严格增加。由于 $D$ 优先，不能任取增频改表后声称可染。若先取频次最大，则只能直接使用分量频次条件。最小失败参数下，先将各色分量分开命名，若分开后有非平凡等量分组，也可按[原分组稿](../../../A53/LECC_PALETTE_BLOCKS.md)和低参数归纳直接求解，故不可分是同一坏例的必要条件，另取新名不要求保留最大频次。

**同时卡住六对。** 取 $K_{3,3}$ 的两岸 $012,345$，按行优先给边编号 $0,\ldots,8$。每边从 $0123$ 去掉一色，缺色序列为 $000012133$。正常解为 $123201012$。四个支撑都连通，四张表齐，比较每两张表可知等量分组只能让四色同组。每对颜色给出以下简单路，数字逐位为边号，每个词的首尾是一个 $J$ 邻接。这些邻接连通全部单选边。

| 色对 | 见证路 |
|---|---|
| 01 | 01，02，03，176，254 |
| 02 | 01，02，03，145 |
| 03 | 01，02，03，067，78 |
| 12 | 4106，536 |
| 13 | 458，4106，78 |
| 23 | 547，78 |

故每个色对唯一非空允许步为整体换名，反复使用也不会改变 $D$。即便允许在每步后拆开不连通支撑，仍无从开始。这个二部例有现成解，只限定上述普遍部分解读回规则。没有排除利用真正的不可染性、重选双色边集或改用三色的做法。

[核对程序](check.py)在项目根目录执行 `python -X utf8 audit/forty/compression/check.py`。逐条检查上表见证、四支撑和完整解。另穷尽四圈例改前、改后各 $4^4$ 个允许空边的赋值，保留正常赋值，把每个实际双色统一记星号，两套不同投影分别 100、92 项，改后包含于改前。程序未穷尽其他图。

## 4　查新与停止点

已读本轮通查索引、两种拼写的 Palomar 登记和 arXiv 元数据、[在线反例源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)、[局部限制稿](https://github.com/jtraverso/galvin-dinitz/blob/main/GalvinMultigraph/Local/Main.lean)。在线 G8 分离对静态猜想无否定作用，未在本轮编译 Lean。专项查了 Crossref、arXiv、Palomar 与 GitHub。旧颜色支撑 v1 链接 404，按 GitHub 目录与提交取回 [Goel v2](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/f4807c8dbe90a0e3296a6a9f659bbf83551acdbf/paper/list_edge_colouring_colour_supports_v2.tex)，核对摘要与 A:girth 的分量改名范围。另查重复三表、相交至多两色稿，均作预印本线索，未复核整篇。通查中 DataCite 超时，未找到已核的一般解或直接解决此子题的资料。

**停止点。** 这里得到任意表长同图上的条件严格降步及上述限定读回的充要条件。最小坏表必须在每个差色接触处具备奇偶阻塞，但还没有从普通行证明其中至少一对能在所有实际可延伸的双色边集上放松条件。缺同一色三条匹配边的旧问题也未闭合。一般静态 LECC 未证，无待跑。

## 5　续原题，整行无公共色时让外侧参与重选

在线检查　先读完整表和改表实际解，再找相位矛盾段。  
核定向检查　只用路圈交替与布尔蕴含图强连通分量。  
DP 检查　双色相位按同一对真名传递，不能直接使用任意对应。

全行交空在这里取最强量词，对每份普通正常 $k$ 边染色的每行，其所有原表的交为空。若 $k$ 为最小失败参数，确有这个必要条件。否则该行全用公共色，其余边删该色后由 $T_{k-1}$ 收尾。此处允许空行作为可直接删去的一行。旧[行色限制](../../../A53/LECC_ROW_PALETTE.md)已排除总让一行只用两色的规则。

**定理二，允许任意多段并行修复。** 在 §1 记号下这次允许翻任意单选子集，已知改表一份解。令 $H$ 为其中实际用 $a,b$ 的边。沿每条路或偶圈看相继单选对，原表相位矛盾时记下从第一条到第二条的闭段，含两端。偶圈取循环次序，恰两条单选时要分别记录两侧。至多一条单选时不记段。

在 $H$ 中任挑一些边，分别配一个原表中异于 $a,b$ 的备选真色。每段指定一个或两个这样的边作候选，允许各段共用边。每条外侧边给一个或两个原表非双色候选，可含当前色。无需限制不同边的并集大小。做以下检验。

1. 每条有备选的内边用布尔量决定是否使用备选，其他内边留给双色。每段指定候选至少一条启用。
2. 外边各自二选一，单项固定。任意两条相邻边，禁掉每对同名非双色选择，含内内、内外和外外。

这是 2-SAT。每个二元子句加两个逆否蕴含，单项复制成二元。变量及其否定同属一个强连通分量就失败，否则取缩图拓扑序较后的一侧为真。任取真前件指向假后件，逆否边与两次严格先后将构成矛盾，故取值满足。固定菜单后，检验时间线性于图和所列约束总量。

**证明及范围。** 去除所有启用备选的内边。剩余连续段中相继单选边仍是原次序相继的一对，其间没有切口，因此不可能原相位矛盾。各分量按原表独立重取相位。其余边全部来自同一份布尔解，与双色无交，已被第 2 条保证正常。反过来若保持上述菜单并要求每段从指定位置打断，则完整解必给出布尔解。特别当每段有备选的边都已列入候选时，断开条件自动必要，因未断开的矛盾段无法交替。若每段只挑两处但仍有其他边可改，检验失败只排除指定断法。未证明普遍存在成功菜单。

## 6　全行交空且指定解必须改变线性多条外边的例族

取 $2m$ 份四点图，$m\ge2$，点为 $0_i,1_i,2_i,3_i$，下标模 $2m$。每份六条边如下。除出口外均在本份。从零开始编号，按相邻两份一组。数字 3 只在组内共用，其他数字色各份独立。$a,b$ 全图通用。

| 边 | 01 | 23 | 12 | 出口 $0_i3_{i+1}$ | 02 | 13 |
|---|---|---|---|---|---|---|
| 原表 | a23 | b23 | ab2 | 345 | 246 | 257 |
| 改表解 | a | a | b | 3 | 2 | 2 |
| 原表解 | a | 3 | b | 4 | 2 | 2 |

改表只把每份 23 的 b 改成 a。表内两个解可逐点核对。底图简单、连通、三正则，按表格每相继两列配成一行即普通三染。任意普通三染在每份的两条割边必同色，因为每个普通色在四点上的外出次数为偶数。所以每行每份都有内部边，各组之间数字色不交，可能的公共真色只有 $a,b$。每份内部列 a 的只有 01、12，列 b 的只有 23、12，各对都相邻。跨两口的行只取一条内边，必为 12，其出口表不含 a 或 b。未跨口的行取两条内边，不可能同列 a 或同列 b。故所有行都交空。例中直接给出改表解。

改表实际双色路为 01、12、23，其两端原要求相反但必须同相位。此时每组第二份的 23 和 01 均被真实外色堵住，12 也被堵住。任何保持外侧不用 a,b 的修复，必须改变每组第二份至少一条关联外边，且各组这些边不交，故至少改 $m$ 条。全行交空由跨组数字色不交和前述 a,b 论证得到。所有出口同时改为 4 即可按表接回。定理二每段指定 23 的备用 3，出口菜单 3、4，其他外边固定，见表的原解。此下界限指定改表解及固定内外划分，不能排除其他改表解。

## 7　续查与复核

续查 arXiv 两拼法、Palomar 修订 4916 的 Kempe list colouring 查询，后者零返回。对照 Goel 局部限制源稿关于预留匹配的一次损失条件，并查 [AtCoder Library 二元子句及强连通分量源码](https://github.com/atcoder/ac-library/blob/master/atcoder/twosat.hpp)。使用 NetworkX 的强连通缩图实现该检验。以下第一项脚本为前轮原例，第二项脚本为四点单份闭合的布尔求解和多份核对。单份不主张全行交空。未获得一般证明。

### check.py

~~~python
from itertools import product,combinations
Q=range(4)
E=list(product(range(3),range(3,6)))
w=(0,0,0,0,1,2,1,3,3)
sol=(1,2,3,2,0,1,0,1,2)
paths={'01':['01','02','03','176','254'],'02':['01','02','03','145'],'03':['01','02','03','067','78'],'12':['4106','536'],'13':['458','4106','78'],'23':['547','78']}
assert all(sol[i]!=x for i,x in enumerate(w))
assert all(len({sol[i] for i,e in enumerate(E) if v in e})==3 for v in range(6))
def connected(U,edges):
 seen={min(U)}
 for _ in U:
  for x,y in edges:
   if x in seen or y in seen:seen.update((x,y))
 return seen==U
for c in Q:
 U={i for i,x in enumerate(w) if x!=c}
 assert connected(U,[(i,j) for i,j in combinations(U,2) if set(E[i])&set(E[j])])
for a,b in combinations(Q,2):
 U={i for i,x in enumerate(w) if x in (a,b)}
 links=[]
 for P in paths[str(a)+str(b)]:
  p=list(map(int,P));i,j=p[0],p[-1]
  assert i in U and j in U and not U.intersection(p[1:-1])
  assert (len(p)%2)==(w[i]!=w[j])
  assert all(set(E[x])&set(E[y]) for x,y in zip(p,p[1:]))
  assert len(set().union(*(E[h] for h in p)))==len(p)+1
  links.append((i,j))
 assert connected(U,links)
print('K33: 6 pairs, 4 connected supports, proper solution OK')
def records(lists):
 ans=set()
 for z in product(*(s+'-' for s in lists)):
  if all(z[i]=='-' or z[i]!=z[i-1] for i in range(4)):
   ans.add(tuple('*' if x in 'ab' else x for x in z))
 return ans
X=records(('axy','abx','abx','bxy'))
Y=records(('axy','abx','abx','axy'))
print('C4: original and compressed projected partial solutions',len(X),len(Y))
assert Y<=X

~~~

### repair.py

~~~python
from itertools import combinations
import networkx as nx
E=['01','23','12','03','02','13']
L=['a23','b23','ab2','345','246','257']
H=[0,2,1]
adj=[(i,j) for i,j in combinations(range(6),2) if set(E[i])&set(E[j])]
def solve(release):
    menu=['a3','b3','ab','34' if release else '33','22','22']
    G=nx.DiGraph()
    G.add_nodes_from(range(12))
    for i,j in adj:
        for x in range(2):
            for y in range(2):
                if menu[i][x]==menu[j][y]:
                    G.add_edge(2*i+x,2*j+1-y)
                    G.add_edge(2*j+y,2*i+1-x)
    C=nx.condensation(G)
    rank={p:i for i,p in enumerate(nx.topological_sort(C))}
    r=[rank[C.graph['mapping'][x]] for x in range(12)]
    if any(r[i]==r[i+1] for i in range(0,12,2)):return None
    return ''.join(m[int(r[2*i+1]>r[2*i])] for i,m in enumerate(menu))
def valid(s,t):
    return all(y in z for y,z in zip(s,t)) and all(s[i]!=s[j] for i,j in adj)
assert valid('aab322',['a23','a23',*L[2:]])
assert solve(False) is None
s=solve(True)
assert valid(s,L)
print('released:',s)
for m in [2,3,7]:
    edges=[];lists=[];old=[];new=[]
    for i in range(2*m):
        def col(c):return (c,None if c in 'ab' else i//2 if c=='3' else i)
        for j,(u,v) in enumerate(E):
            edges.append({(i,u),((i+(j==3))%(2*m),v)})
            lists.append(set(map(col,L[j])))
            old.append(col('aab322'[j]))
            new.append(col('a3b422'[j]))
    for h in (old,new):
        assert all(h[i]!=h[j] for i,j in combinations(range(len(h)),2) if edges[i]&edges[j])
    assert all(c in l for c,l in zip(new,lists))
    assert all(c in l or (i%6==1 and c==('a',None)) for i,(c,l) in enumerate(zip(old,lists)))
    for i in range(1,2*m,2):
        for j in range(6*i,6*i+3):
            blocked={old[t] for t in range(len(old)) if t%6>=3 and edges[t]&edges[j]}
            assert not (lists[j]-blocked-{('a',None),('b',None)})
    print(m,'groups checked')

~~~
