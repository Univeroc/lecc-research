# P0｜六端口外侧必须能接住多少种状态

2026-12-22　继续同一项 P0，不需要等待九词实现或两轮换色的结果。

在线检查　外侧的可行集合从全部静态列表同时算出，不能据此在线选色。  
核定向检查　只使用普通分解、替换及路径计数，不要求 Galvin 定向。  
DP 检查　端口的全局色名和临时补齐须两端一致，任意 DP 对应不能直接套用。

本轮重查 arXiv 的 list edge coloring conjecture 及 list edge colouring conjecture，分别 6、2 条，另检索 multipoles 与 snarks、coloring count cones、6-decomposition、Kempe reducibility、Crossref 与 GitHub。查阅 [Palomar 登记](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json)、[Lean 主文件](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)，八点在线反例的离线指标为 3，未重编。对照 [Fiol–Vilaltella](https://arxiv.org/abs/1308.0480) 的色闭定义、[Dvořák–Lidický](https://arxiv.org/abs/1907.04066) Observation 4 与 Theorem 5 和[作者代码页](https://lidicky.name/pub/4cone/)。文献对平面配对的限制不移用到一般图。未见一般离线证明或以下指定状态检验的现成解答，检索不保证穷尽。

## 核心推论

**内部计算机辅助证明稿。** 本文讨论有限连通、三正则、无自环、可普通三边染色的多重图 $H$。删根 $uv$ 后每边给任意三列表。固定 $x\ne y$。逃逸指有正常列表染色使 $u$ 或 $v$ 避开 $x$，或者两端都避开 $y$。反设有第一类障碍，即没有逃逸，取其中顶点数最少的连通实例。取避开 $u,v$ 的区域 $U$，内部边同一张三色表 $Q$，恰有六条割边。假定 $H-U$ 连通，且割边在 $U$ 内的接点互异。割边列表可任意。也可用[上稿](PORTS_REDUCTION.md)第一节的表外色不冲突条件代替接点互异。

端口按 0 至 5 编号，状态按三色全局置换取商。令 $I$ 表示区域内的普通状态，$E$ 表示外部**包含根边**的普通状态。定义外侧好词集合 $G$，判定时**删除根边**。对一个状态，尝试它在 $Q$ 上的所有带名代表 $w$，给外部边及割边作合法列表染色，要求外侧逃逸，割边 $j$ 使用 $w_j$ 或 $Q$ 以外的颜色。在外侧各点正常即可，此时暂不检验内部延拓。至少一个代表成功，该状态即属 $G$。因每色重数为偶，六端口共有 31 个候选状态。

| $|U|$ | 外侧好词至少有 | 达到下界时，本轮筛选剩余的形状数 |
|---:|---:|---:|
| 8 | 7 | 1 |
| 10 | 8 | 4 |
| 至少 12 | 8 | 3 |

更强地，若 $|U|\ge10$ 且 $|G|=8$，外部普通状态集 $E$ 恰有 5 或 6 个词。存在一对端口在所有外部普通三边染色下始终同色，且 $|I\cap E|\le3$。所以若外部普通状态至少 7 个，或每一对端口都能在某份外部普通染色中异色，或已有 4 个不同的内外公共普通状态，则 **$|G|\ge9$**。不同端口对可以使用不同见证。这里外部普通染色允许不延拓到原内部。

以上还给出一个**上界**。因为 $I\cap G=\varnothing$，$|U|\ge10$ 时 $|I|\le23$。结合上一稿的替换定理，必有 $9\le |I|\le23$。若该区域可在圆盘中嵌入且端口位于边界，则 $13\le |I|\le23$。若上一段的九词下界适用，两个上界均可收紧为 22。这里的九词下界约束 $G$，与另外一个 AI 要研究的九词内部实现性是不同问题。

若不用外部连通性，$|U|\ge18$ 时可用上稿的八点连接件把所有小构件连成一体，点数至多 16，仍可用第三行结论。理由是本库不连通的只有三独立边、独立边加两点树、两颗三叉星三种，最多使用两次连接。若直接用于普通三正则 Class-1 最小 LECC 反例，取消根及逃逸要求，把 $G$ 改成外部可列表染色的状态即可。严格更小的各分量均可使用 IH，表格三行在此版本都无需外部连通。

## 推理

**第一步。** 由于 $H$ 有普通分解，$I\cap E$ 非空。若 $I$ 与 $G$ 相交，按对应带名元组给内部着色，再把表外的割边恢复到外部实际颜色。它们不会与任何内部边冲突，故原图逃逸，矛盾。

**第二步。** 令 $R$ 是一个严格较小替换件的全部普通状态。若 $R\cap E\ne\varnothing$，重接后母图仍可普通三边染色，故按最小性有逃逸。把新解中取 $Q$ 外色的割边临时改为所在新点尚缺的 $Q$ 内色，按点一一补齐。得到 $R\cap G\ne\varnothing$。这里只需某个可与外部对接的普通状态，不必保住最初选定的那份分解。若 $R$ 与 $G$ 不交，**整套 $R$ 都得从外部普通状态候选中删除**。抽象覆盖的一个手算版本见[三独立边引理](PORTS_MATCH.md)。

**第三步。** 对集合 $T$，令 $K(T)$ 为反复删除违反换色一致性的词后得到的最大一致子集。对某词、某对颜色，若不存在将这两色端口完美配对、使任意子集翻转后仍在 $T$ 内的配对，就删除此词。由于任一真实普通着色产生相应双色路径，任一真实普通状态集若包含在 $T$ 中，必也包含在 $K(T)$ 中。两侧都只对普通着色使用此操作。记全集为 $\Omega$，小构件库为 $\mathcal R$，于是必要条件为

$$
 I\subseteq I_* = K(\Omega\setminus G),\qquad
 E\subseteq E_* = K\left(\Omega\setminus\bigcup_{\substack{R\in\mathcal R\\R\cap G=\varnothing}}R\right),
 \qquad I_*\cap E_*\ne\varnothing .
$$

这条检验不要求把某个抽象的内侧一致子集认作真实可实现。也没有把不同替换件获得的列表解混成同一个解。

## 有限核对

[主检查程序](ports_hits_core.py)逐一重算 [15 个小构件](ports_graphs.json)和[附加构件](ports_extra.json)的完整普通状态。每个独立边以两个点的二边形接回，割边保留原表。把全部端口排列一并加入，按用点上限 6、8、10、12 得到 415、975、2295、2475 个不同关系。仅用这些关系足以推出本文必要条件，不假设已搜尽全部小图。每次只使用点数严格少于 $|U|$ 的构件。每个构件都与外部相接。

从空集开始，每次往每个已保留的集合加入一个新词，对 720 个端口排列取最小掩码并去重。任何非空集合都可从它去掉一个词的集合再加回来，该步骤保留每个轨道。空的 $G$ 已不可能，因为每个普通状态都能把同色端口两两配对，因而至少有一个三独立边替换件与 $E$ 相交。大小 1 至 8 的集合轨道数分别为 3、8、30、114、416、1436、4512、12570。对每个 $G$ 取上式两核。下表为小构件点数上限 8、$|G|\le8$ 的全部幸存形状。把满足奇偶约束的正规词按字典序从零编号，位权 $2^j$。各行可整体重排端口。

| $G$ 掩码 | $E_*$ 掩码 | $I_*\cap E_*$ | 外部始终同色的端口对 |
|---|---|---|---|
| 0x43b18 | 0x499 | 0x481 | 01、25、34 |
| 0xc6642 | 0x1c3 | 0x181 | 01、23、45 |
| 0xce640 | 0x1ce000 | 0x100000 | 45 |
| 0x108659 | 0x63c | 0x24 | 01 |

四个 $E_*$ 都满足删任一词再取一致核就为空，故真实的非空 $E$ 只能等于 $E_*$。加入十点构件排除第四行，十二点库也只留前三行。若只用六点构件，大小 7 的唯一幸存者是 0x7808101，外部上界 0x1c0003。详见[数据](ports_hits_data.json)和[核验日志](ports_hits.log)。另用 [SAT 编码](ports_hits.py)直接要求内外两集合各自一致、有公共词、内侧避开好词、外侧满足替换约束。按公共词全同、四二、二二二分别检验，六点库的抽象最少好词数为 8、7、7，十二点库为 8、8、8。两程序共用换色及状态定义，并非外部独立复核。

## 已定位的限制

对六点库留下的 11 个 $|G|\le8$ 形状，取 $I_*$ 为完整候选支撑。按[上稿第 4.2 节](PORTS_REDUCTION.md)构造六端口非负计数系统。十一项均有[可行的整数权重](ports_hits_weights.json)，主程序逐行以整数检验。特别是上表四项的 $E_*$ 又有真实构件实现。故仅凭这套计数约束、两侧一致性及本库的替换条件，无法把一般下界统一再加一。这里没有验证任何真实外侧在给定列表下的好词集合恰为表中形状，也没有证明 $I_*$ 真实可实现。下一步须约束**同一外部图上的普通状态与列表逃逸状态之间的关系**，或加入其他图结构。未提高 $B_X(P)\ge10$ 的已有必要界。

在 A53 目录用 Python 3.11 运行 python ports_hits_core.py 即可重建所有小好词集并核验权重，需 NumPy。可选 python ports_hits.py 使用 python-sat 作第二种编码检查。没有依赖两份外部任务的结果。



---

# 六端口三独立边的好词下界

本轮内部组合推论。沿用[本轮查新](PORTS_ORBITS.md)与[六端口文献核对](PORTS_SOURCES.md)。使用 [Fiol–Vilaltella 作者稿第 3、4 节及引理 4.1](https://arxiv.org/abs/1308.0480)的半边、换名及双色路径翻转方法。以下计数不调用 483 形状的枚举。

在线检查　外侧好词集合依赖全部静态列表。  
核定向检查　只在同表区域内用普通双色路径翻转。  
DP 检查　独立边要求两端具有同一个全局色名。

## 条件和结论

按[原稿第 2 至 4 节](PORTS_REDUCTION.md)记 $A$ 为六位全同，$B_e$ 为少数位置是边 $e$ 的四二词，$C_D$ 为等色对组成完美匹配 $D$ 的二二二词。设 $S$ 是内侧的真实普通状态集。外侧好词集合 $G$ 由可接出逃逸的词组成，允许按原稿对割边的表外色作临时补色。内外普通状态有公共词 $s$。普通可延拓和列表可逃逸是两个条件。

完美匹配 $D$ 的三条独立边恰有五个状态
\[
 W_D=\{A,C_D\}\cup\{B_e:e\in D\}.
\]
假定 $s\notin G$，且对每个 $s\in W_D$ 均有 $G\cap W_D\ne\varnothing$。结论如下，表中计数均按整体换名取商。

| 公共词 $s$ | 含 $s$ 的构件数 | 仅题设时 $|G|$ 下界 | 再假设 $A\notin G$ | 再要求原图无逃逸，即 $S\cap G=\varnothing$ 且 $A\notin G$ |
|---|---:|---:|---:|---:|
| $A$ | 15 | 5 | 5 | **7** |
| $B_e$ | 3 | 1 | **3** | **3** |
| $C_D$ | 1 | 1 | 1 | 1 |

若 $A\in G$，它可单独命中所有替换件。不能仅从 $s$ 坏就排除这种情况，除非 $s=A$。表中仅讨论三独立边的必要条件，不主张存在达到下界的真实外侧列表。

## 证明

全同词在 15 个匹配中均出现，坏时每个 $B_e$ 最多命中 3 个，每个 $C_D$ 只命中 1 个，故至少 5。取同一个位置关联的五个 $B_e$ 即满足抽象覆盖条件。对于 $s=B_e$，含 $e$ 的三个匹配两两只共用 $e$，所以三个五词集去掉 $A,B_e$ 后互不相交。两者均坏时至少各取一个好词。对于 $s=C_D$，只有 $W_D$ 可用，若 $A$ 也坏，必须有某个 $e\in D$ 使 $B_e$ 好。

**无逃逸时全同词的加强。** 从内侧真实全同状态出发，取使用的颜色和另一色，六端口沿这两色形成三条路径，端点组成匹配 $D_0$。逐条单独翻转，得到三种 $B_e\in S$，$e\in D_0$。若 $S\cap G=\varnothing$，这三个词全坏，所以 $W_{D_0}$ 唯一可能的好词是 $C_{D_0}$。再看恰与 $D_0$ 共一条边的六个匹配，每条边有两种选法。它们都不能由 $C_{D_0}$ 命中。任意 $f\notin D_0$ 横跨 $D_0$ 的两对，因而含 $f$ 的这六个匹配中只有一个可能，即保留未触及的第三对，再补上剩余两点。每个好 $B_f$ 最多命中一个，每个好 $C$ 也至多命中一个，故至少还需六个不同好词。总计至少七个。

此计数在只加上 $D_0$ 三个坏 $B$ 的覆盖问题中可达。取 $D_0=12|34|56$，选 $C_{D_0}$ 及少数对为 $13,14,15,16,35,36$ 的六个词。匹配若不含 12 则已命中，若含 12 则等于 $D_0$ 或含 35、36 之一。此处没有构造真实外侧。

## 哪些形状不能套用加强

- 每个合法六端口词都在至少一个 $W_D$ 中，因为各色重数均为偶数。这不意味着整个 $W_D$ 都在原内侧关系中。若 $s\in W_D\subseteq S$，则题设覆盖与原图无逃逸立即矛盾。
- 若内侧没有任何 $B$，则不能有 $A$，否则上述三条真实路径会产生 $B$。此时公共词只能是 $C_D$。若内侧有 $B$ 但 $B$ 边集不含完美匹配，同样排除 $A$，仍可能有 $B_e$ 型公共词。两种情况都不能强套七词下界。
- 若说的是好词没有 $B$，则 $A$ 坏时只能逐个用 $C_D$ 命中。对 $s=A,B_e,C_D$ 分别需要 15 个、3 个、无解。若还要求 $S\cap G=\varnothing$，前两种也无解，因为内侧任一 $B_e$ 的四个多数位置可与未用色翻转一条路径，产生某个含 $e$ 的内侧 $C_D$。
- 归纳得到“每个允许的替换件都有好词”需先保证替换严格缩小并满足连通及边界条件，详见原稿。这里不要求原内侧本身长成三条独立边，也不需要重跑旧分类。


## ports_hits_core.py

~~~python
"""Enumerate good sets modulo S6, compare both Kempe cores. Python 3.11."""
from ports_gadgets import Pole,base,bits,json,rel,Counter
from itertools import combinations
ALL=(1<<31)-1
def core(p,m):
    old=None
    while m!=old:
        old=m
        for i in bits(old):
            if any(not any(t&m==t for t in r) for r in p.req[i]):
                m ^= 1<<i
    return m
def models(p,limit):
    out=set()
    for file in ['ports_graphs.json','ports_extra.json']:
        for m,g in json.loads((base/file).read_text()).items():
            if g[0]+sum(v<0 for v in g[2])<=limit:
                assert rel(p,g)==int(m)
                out.update(p.act(int(m),a) for a in p.sym)
    return sorted(out)
def hit_table(R):
    rows=[sum(1<<i for i,m in enumerate(R) if m>>j&1) for j in range(31)]
    def test(G):
        touched=0
        for k in bits(G):touched|=rows[k]
        return sum(1<<k for k,row in enumerate(rows) if row&touched==row)
    return test
def orbits(p,max_k):
    # Canonical augmentation: every k-set is a (k-1)-set plus a singleton.
    frontier=[0]
    perm=[tuple(g[i] for g in p.sym) for i in range(31)]
    import numpy as np
    P=np.array(perm,dtype=np.int64)
    for k in range(1,max_k+1):
        more=set()
        for m in frontier:
            powers=P[list(bits(m))].sum(axis=0) if m else np.zeros(len(p.sym),dtype=np.int64)
            for j in bits(ALL^m):
                more.add(int((powers|P[j]).min()))
        frontier=sorted(more)
        yield frontier

def run(n=8):
    p=Pole(6)
    masks=[sum(1<<i for i,w in enumerate(p.words) if len(set(w))==j) for j in (1,2,3)]
    tests={}
    for l in [6,8,10,12]:
        R=models(p,l)
        tests[l]=hit_table(R)
        print('limit',l,'models',len(R))
    surv={str(l):[] for l in tests}
    for frontier in orbits(p,n):
        print('size',frontier[0].bit_count(),'orbits',len(frontier),flush=True)
        stats={l:[0,0,0] for l in tests}
        for g in frontier:
            inner=None
            for l,test in tests.items():
                outer=core(p,test(g))
                if not outer&~g:break
                if inner is None:inner=core(p,ALL^g)
                shared=outer&inner
                if not shared:break
                for j,m in enumerate(masks):stats[l][j]+=int(bool(shared&m))
                surv[str(l)].append([g,outer,inner])
        print(stats,flush=True)
    assert {k:len(v) for k,v in surv.items()}=={'6':11,'8':4,'10':3,'12':3}
    return surv

def check(surv):
    from ports_count import system
    p=Pole(6)
    weights=json.loads((base/'ports_hits_weights.json').read_text())
    assert len(weights)==11
    for g,o,i in surv['6']:
        q=weights[str(g)]
        assert all(type(v)==int and v>=0 for v in q)
        assert all(len(r)==len(q) and sum(a*b for a,b in zip(r,q))>=rhs
                   for r,rhs in system(p,i))
    for key in ['8','10','12']:
        for g,o,i in surv[key]:
            assert g.bit_count()==8
            assert core(p,o)==o and all(not core(p,o^(1<<j)) for j in bits(o))
            eq=[(u,v) for u,v in combinations(range(6),2) if all(p.words[j][u]==p.words[j][v] for j in bits(o))]
            assert eq and o.bit_count() in (5,6) and p.canonical(o) in (0x1c3,0x366)
            print(key,hex(g),hex(o),hex(o&i),eq)
    assert [g for g,o,i in surv['6'] if g.bit_count()<8]==[0x7808101]
    assert [g for g,o,i in surv['8']]==[0x43b18,0xc6642,0xce640,0x108659]
    assert surv['10']==surv['12']==surv['8'][:3]
    print('PASS, all small good sets, forced pairs, eleven feasible inner multiplicity vectors')
if __name__=='__main__':
    data=run()
    assert data==json.loads((base/'ports_hits_data.json').read_text())
    check(data)
~~~


## ports_hits.py

~~~python
"""Necessary conditions for a minimal rooted obstruction. 0-based state ids."""
from ports_hits_core import Pole,bits,core,models
from pysat.solvers import Solver
from pysat.card import CardEnc

def clauses(p,R,i,bound,ext=True,ins=True):
    # index 1..31 external good, 32..62 exterior ordinary E, 63..93 internal S
    n=31
    c=[[32+i],[63+i]]
    for j in range(n):
        c.append([-1-j,-63-j])
    l=93
    for offset,on in [(32,ext),(63,ins)]:
        if not on:continue
        for j,req in enumerate(p.req):
            for r in req:
                a=[-offset-j]
                for m in r:
                    l+=1
                    a.append(l)
                    for k in bits(m):c.append([-l,offset+k])
                c.append(a)
    for m in sorted(R):
        l+=1
        c.append([-l]+[j+1 for j in bits(m)])
        for j in bits(m):c.append([l,-32-j])
    c+=CardEnc.atmost(list(range(1,32)),bound=bound,top_id=l).clauses
    return c

def run(p,R,i,ext=True,ins=True,upto=16):
    for b in range(1,upto+1):
        c=clauses(p,R,i,b,ext,ins)
        with Solver(name='g4',bootstrap_with=c) as s:
            if not s.solve():continue
            x=s.get_model()
            G,E,S=(sum(1<<j for j in range(31) if x[k+j]>0) for k in (0,31,62))
            assert (E&S)>>i&1 and not S&G and all(not (m&E) or m&G for m in R)
            assert (not ext or core(p,E)==E) and (not ins or core(p,S)==S)
            print(i,b,*(hex(y) for y in (G,E,S)),flush=True)
            return b,G,E,S
    print(i,'>',upto,flush=True)
if __name__=='__main__':
    p=Pole(6)
    for limit in [6,12]:
        R=models(p,limit)
        print(limit,len(R),flush=True)
        for i in [0,1,8]:run(p,R,i)
~~~


## ports_closure.py

~~~python
"""Kempe consistency with labelled ports and states modulo all colour permutations."""
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache

def norm(w):
    names = {}
    return tuple(names.setdefault(a, len(names)) for a in w)

def bits(m):
    while m:
        a = m & -m
        yield a.bit_length() - 1
        m -= a

def matchings(pts):
    if not pts:
        yield ()
    else:
        for i in range(1, len(pts)):
            for rest in matchings(pts[1:i]+pts[i+1:]):
                yield ((pts[0],pts[i]),) + rest

class Pole:
    def __init__(self, n):
        self.n = n
        self.words = w = [s for s in product(range(3), repeat=n) if norm(s)==s
                          and all((s.count(i)-n)%2==0 for i in range(3))]
        self.ind = {s:i for i,s in enumerate(w)}
        self.sym = [tuple(1 << self.index(s[i] for i in p) for s in w)
                    for p in permutations(range(n))]
        self.req = [self.demands(s) for s in w]

    def index(self, w):
        return self.ind[norm(w)]

    def demands(self,s):
        out=set()
        for a,b in combinations(range(3),2):
            opts=set()
            for mat in matchings(tuple(i for i,c in enumerate(s) if c in (a,b))):
                m=0
                for sub in range(1<<len(mat)):
                    t=list(s)
                    for j in bits(sub):
                        for i in mat[j]:
                            t[i]=a+b-t[i]
                    m |= 1<<self.index(t)
                opts.add(m)
            if 1<<self.index(s) not in opts:
                out.add(tuple(sorted(opts)))
        return sorted(out)

    def minimal(self,i):
        # Every consistent superset must contain one of the next branches.
        done=set()
        sols=set()
        def visit(m):
            if m in done or any(x&m==x for x in sols): return
            done.add(m)
            opts=None
            for k in bits(m):
                for req in self.req[k]:
                    if any(x&m==x for x in req): continue
                    candidates={x|m for x in req}
                    if opts is None or len(candidates)<len(opts):
                        opts=candidates
            if opts is None:
                sols.difference_update([x for x in sols if x&m==m])
                sols.add(m)
                return
            for v in sorted(opts,key=lambda a:(a.bit_count(),a)):visit(v)
        visit(1<<i)
        return sols,len(done)

    @staticmethod
    def act(m,g):
        return sum(g[i] for i in bits(m))

    def canonical(self,m):
        return min(self.act(m,g) for g in self.sym)

    def shapes(self,verbose=False):
        types=set()
        for i,s in enumerate(self.words):
            if min(g[i] for g in self.sym) != 1<<i: continue
            sols,c=self.minimal(i)
            if verbose:print('anchor',''.join(map(str,s)),'nodes',c, 'minima',len(sols),sorted(Counter(m.bit_count() for m in sols).items()),flush=True)
            types.update(self.canonical(m) for m in sols)
        return sorted(types,key=lambda m:(m.bit_count(),m))

if __name__=='__main__':
    # For six ports use ports_audit.py or ports_min.py.
    for n in range(2,6):
        a=Pole(n)
        t=a.shapes(True)
        print(n,len(a.words),len(t),Counter(m.bit_count() for m in t))
~~~


## ports_count.py

~~~python
"""Necessary multiplicity tests for six ports. Rational Farkas witnesses checked separately."""
from ports_closure import Pole,bits,Counter
from itertools import combinations
import json
from pathlib import Path

def system(p,m):
    # Unknowns = weights of six-active switching cubes. For C words, free nonnegative counts.
    assert p.n==6
    A,B,C=[[i for i in bits(m) if len(set(p.words[i]))==j] for j in (1,2,3)]
    cubes=sorted({t for i in A+B for r in p.req[i] for t in r if t.bit_count()==4 and t&m==t})
    columns=cubes+[1<<i for i in C]
    rows=[]
    for i in bits(m):
        rows.append(([int((c>>i)&1) for c in columns],1))
    for e in combinations(range(6),2):
        present=[i for i in B+C if {j for j,col in enumerate(p.words[i]) if col==p.words[i][e[0]]}==set(e)]
        for i in present:
            rows.append(([sum(1 for k in present if (c>>k)&1)-2*((c>>i)&1) for c in columns],0))
    return rows

def screen(p,m):
    import numpy as np
    from scipy.optimize import linprog
    from fractions import Fraction
    from math import lcm
    rows=system(p,m)
    mat=np.array([r for r,b in rows])
    b=np.array([b for r,b in rows])
    res=linprog(np.ones(len(b)), A_ub=mat.T,b_ub=np.zeros(mat.shape[1]),A_eq=[b],b_eq=[1], method="highs")
    if res.status==2:return None
    assert res.success
    y=[Fraction(float(x)).limit_denominator(1000000) for x in res.x]
    d=lcm(*(t.denominator for t in y))
    w=[int(t*d) for t in y]
    verify(p,m,w)
    return w

def verify(p,m,w):
    rows=system(p,m)
    assert len(w)==len(rows) and all(isinstance(t,int) and t>=0 for t in w)
    assert sum(t*b for t,(r,b) in zip(w,rows))>0
    assert all(sum(t*k for t,k in zip(w,col))<=0 for col in zip(*(r for r,b in rows)))

if __name__=='__main__':
    src=Path(__file__).resolve().parent
    ms=json.loads((src/'ports_min.json').read_text())['6']
    p=Pole(6)
    bad={m:y for m in ms if (y:=screen(p,m)) is not None}
    print('excluded',len(bad),Counter(m.bit_count() for m in bad))
    print('other',len(ms)-len(bad),Counter(m.bit_count() for m in ms if m not in bad))
    (src/'ports_cert.json').write_text(json.dumps(bad))
~~~


## ports_gadgets.py

~~~python
"""Generate actual six-port witnesses. Read graph6 from nauty geng for optional expansion."""
from ports_closure import Pole, Counter, bits, permutations, product, norm
from functools import lru_cache
from pathlib import Path
import json
import sys

base=Path(__file__).resolve().parent
# A graph is [n, list of internal edge pairs, list of boundary endpoints].
# A negative boundary vertex stands for a free edge appearing twice.
def counts(p,g):
    n,edges,ports=g
    assert len(ports)==p.n
    assert all(0<=v<n and 0<=u<n and v!=u for u,v in edges)
    assert all(x<n for x in ports)
    assert all(c==2 for x,c in Counter(ports).items() if x<0)
    used=[0]*n
    deg=Counter(ports)
    for u,v in edges:deg.update((u,v))
    assert all(deg[v]==3 for v in range(n))
    out=[0]*len(p.words)
    for k,word in enumerate(p.words):
        fixed={}
        used[:]=[0]*n
        for v,c in zip(ports,word):
            if v<0:
                if fixed.setdefault(v,c)!=c: break
            else:
                if used[v]&(1<<c):break
                used[v]|=1<<c
        else:
            def visit(idx):
                if idx==len(edges):return 1
                key=None
                for j in range(idx,len(edges)):
                    u,v=edges[j]
                    d=7&~(used[u]|used[v])
                    if d==0:return 0
                    if key is None or d.bit_count()<key[0]:key=(d.bit_count(),j,d)
                    if key[0]==1:break
                _,j,d=key
                u,v=edges[j]
                edges[idx],edges[j]=edges[j],edges[idx]
                total=0
                for c in bits(d):
                    used[u]|=1<<c
                    used[v]|=1<<c
                    total+=visit(idx+1)
                    used[u]^=1<<c
                    used[v]^=1<<c
                edges[idx],edges[j]=edges[j],edges[idx]
                return total
            out[k]=visit(0)
    return out

def rel(p,g):
    return sum(1<<i for i,c in enumerate(counts(p,g)) if c)

def small(n):
    if n==2:yield [0,[],[-1,-1]]
    if n==3:yield [1,[],[0,0,0]]
    if n==4:
        yield [0,[],[-1,-1,-2,-2]]
        yield [2,[[0,1]],[0,0,1,1]]
    if n==5:
        yield [1,[],[0,0,0,-1,-1]]
        yield [3,[[0,1],[1,2]],[0,0,1,2,2]]
        yield [5,[[i,(i+1)%5] for i in range(5)],list(range(5))]
    if n==6:
        yield [0,[],[-1,-1,-2,-2,-3,-3]]
        yield [2,[[0,1]],[0,0,1,1,-1,-1]]
        yield [2,[],[0,0,0,1,1,1]]

def canonical(p,g):
    r=rel(p,g)
    m,j=min((p.act(r,a),j) for j,a in enumerate(p.sym))
    perm=list(permutations(range(p.n)))[j]
    return m,[g[0],g[1],[g[2][i] for i in perm]]

def readgraph(line):
    n=ord(line[0])-63
    assert n<=62
    pairs=[(i,j) for j in range(n) for i in range(j)]
    seq=''.join(format(ord(c)-63,'06b') for c in line[1:].strip())
    edges=[list(e) for e,b in zip(pairs,seq) if b=='1']
    deg=Counter(v for e in edges for v in e)
    return [n,edges,[i for i in range(n) for j in range(3-deg[i])]]

def generate():
    p=Pole(6)
    wanted=set(json.loads((base/'ports_min.json').read_text())['6'])
    reps={}
    for m in wanted:
        for i,a in enumerate(p.sym):
            reps.setdefault(p.act(m,a),(m,i))
    perms=list(permutations(range(6)))
    found={}
    def add(g):
        r=rel(p,g)
        if r not in reps:return
        m,j=reps[r]
        if m in found and found[m][0]<=g[0]:return
        perm=perms[j]
        gc=[g[0],g[1],[g[2][perm.index(i)] for i in range(6)]]
        assert rel(p,gc)==m
        found[m]=gc
        print('witness',len(found),hex(m),m.bit_count(),g[0],flush=True)
    for g in small(6):add(g)
    for line in sys.stdin:
        if line.strip():add(readgraph(line))
    (base/'ports_graphs.json').write_text(json.dumps(found))
if __name__=='__main__':generate()
~~~


## ports_hits_data.json

~~~text
{"6": [[125862145, 1835011, 2021621502], [277272, 1177, 2147206375], [812610, 451, 2146671037], [845376, 1892352, 2146638271], [1082969, 1596, 2146400678], [1089089, 451, 2146394558], [42074521, 1177, 2105409126], [42111553, 86021, 2105372094], [125862149, 1835011, 2021621498], [125862657, 1835011, 2021620990], [218170136, 100861440, 1929313511]], "8": [[277272, 1177, 2147206375], [812610, 451, 2146671037], [845376, 1892352, 2146638271], [1082969, 1596, 2146400678]], "10": [[277272, 1177, 2147206375], [812610, 451, 2146671037], [845376, 1892352, 2146638271]], "12": [[277272, 1177, 2147206375], [812610, 451, 2146671037], [845376, 1892352, 2146638271]]}
~~~


## ports_hits_weights.json

~~~text
{"125862145": [0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4], "277272": [0, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], "812610": [1, 1, 1, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], "845376": [0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], "1082969": [0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], "1089089": [0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], "42074521": [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], "42111553": [0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 1, 1, 0, 0, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], "125862149": [0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4], "125862657": [3, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 0, 3, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 2, 1, 0, 0, 0, 0, 1, 4, 0, 0, 0, 2, 0, 8, 8, 8, 8, 8, 8, 8, 8], "218170136": [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4]}
~~~


## ports_graphs.json

~~~text
{"451": [0, [], [-1, -1, -2, -2, -3, -3]], "870": [2, [[0, 1]], [-1, -1, 0, 1, 1, 0]], "100861440": [2, [], [0, 1, 1, 1, 0, 0]], "210929152": [4, [[0, 3], [1, 3], [2, 3]], [0, 1, 2, 2, 1, 0]], "111456": [4, [[0, 2], [0, 3], [1, 3]], [0, 2, 2, 1, 1, 3]], "34973224": [6, [[0, 3], [0, 4], [1, 4], [1, 5], [2, 5], [3, 5]], [0, 3, 2, 2, 1, 4]], "34233893": [6, [[0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 5]], [0, 5, 3, 4, 1, 2]], "35044902": [8, [[0, 4], [1, 5], [2, 5], [0, 6], [1, 6], [3, 6], [2, 7], [3, 7], [4, 7]], [5, 3, 2, 1, 0, 4]], "45026627": [8, [[0, 4], [1, 4], [0, 5], [2, 5], [1, 6], [3, 6], [2, 7], [3, 7], [4, 7]], [0, 1, 6, 3, 5, 2]], "34233020": [8, [[0, 3], [1, 4], [2, 5], [0, 6], [1, 6], [2, 6], [3, 7], [4, 7], [5, 7]], [0, 3, 4, 5, 1, 2]], "112113170": [10, [[0, 5], [1, 6], [2, 6], [0, 7], [1, 7], [3, 7], [2, 8], [4, 8], [5, 8], [3, 9], [4, 9], [6, 9]], [1, 0, 2, 4, 5, 3]], "210976604": [10, [[0, 5], [1, 6], [2, 6], [1, 7], [3, 7], [4, 7], [0, 8], [2, 8], [3, 8], [4, 9], [5, 9], [6, 9]], [5, 0, 2, 3, 1, 4]], "133803360": [10, [[0, 4], [1, 5], [0, 6], [2, 6], [1, 7], [3, 7], [1, 8], [2, 8], [4, 8], [0, 9], [3, 9], [5, 9]], [4, 2, 6, 5, 3, 7]], "35044220": [10, [[0, 4], [1, 5], [0, 6], [2, 6], [2, 7], [3, 7], [1, 8], [3, 8], [4, 8], [0, 9], [5, 9], [7, 9]], [5, 1, 4, 3, 2, 6]], "44981574": [10, [[0, 4], [0, 5], [1, 5], [1, 6], [2, 6], [2, 7], [3, 7], [3, 8], [4, 8], [0, 9], [3, 9], [6, 9]], [1, 2, 7, 4, 5, 8]]}
~~~


## ports_extra.json

~~~text
{"44981114": [12, [[0, 5], [1, 6], [0, 7], [2, 7], [2, 8], [3, 8], [1, 9], [3, 9], [4, 9], [4, 10], [5, 10], [6, 10], [0, 11], [4, 11], [8, 11]], [1, 6, 3, 7, 5, 2]]}
~~~


## ports_hits.log

~~~text
>>> ports_hits_core.py
limit 6 models 415
limit 8 models 975
limit 10 models 2295
limit 12 models 2475
size 1 orbits 3
{6: [0, 0, 0], 8: [0, 0, 0], 10: [0, 0, 0], 12: [0, 0, 0]}
size 2 orbits 8
{6: [0, 0, 0], 8: [0, 0, 0], 10: [0, 0, 0], 12: [0, 0, 0]}
size 3 orbits 30
{6: [0, 0, 0], 8: [0, 0, 0], 10: [0, 0, 0], 12: [0, 0, 0]}
size 4 orbits 114
{6: [0, 0, 0], 8: [0, 0, 0], 10: [0, 0, 0], 12: [0, 0, 0]}
size 5 orbits 416
{6: [0, 0, 0], 8: [0, 0, 0], 10: [0, 0, 0], 12: [0, 0, 0]}
size 6 orbits 1436
{6: [0, 0, 0], 8: [0, 0, 0], 10: [0, 0, 0], 12: [0, 0, 0]}
size 7 orbits 4512
{6: [0, 1, 1], 8: [0, 0, 0], 10: [0, 0, 0], 12: [0, 0, 0]}
size 8 orbits 12570
{6: [2, 7, 9], 8: [2, 3, 3], 10: [2, 2, 3], 12: [2, 2, 3]}
8 0x43b18 0x499 0x481 [(0, 1), (2, 5), (3, 4)]
8 0xc6642 0x1c3 0x181 [(0, 1), (2, 3), (4, 5)]
8 0xce640 0x1ce000 0x100000 [(4, 5)]
8 0x108659 0x63c 0x24 [(0, 1)]
10 0x43b18 0x499 0x481 [(0, 1), (2, 5), (3, 4)]
10 0xc6642 0x1c3 0x181 [(0, 1), (2, 3), (4, 5)]
10 0xce640 0x1ce000 0x100000 [(4, 5)]
12 0x43b18 0x499 0x481 [(0, 1), (2, 5), (3, 4)]
12 0xc6642 0x1c3 0x181 [(0, 1), (2, 3), (4, 5)]
12 0xce640 0x1ce000 0x100000 [(4, 5)]
PASS, all small good sets, forced pairs, eleven feasible inner multiplicity vectors

>>> ports_hits.py
6 415
0 8 0x8481c06 0x2081011 0x2b5e3f1
1 7 0x7808101 0x1c0003 0x785f161a
8 7 0x60108601 0x1c3 0x104171e6
12 2475
0 8 0x8481c06 0x2081011 0x6332e059
1 8 0x4c8914 0x1c0003 0x359262c3
8 8 0x31201882 0x20200982 0x405de365
~~~
