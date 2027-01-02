# 两端关系合成与真实反例

2027-01-02　接续 [Goel 两口核查](../../LECC_GITHUB_2026-12-31.md)、[双射块](../../LECC_RETHINK_GENERAL.md) 与 [真实口色](../../LECC_SW_REAL_PORTS.md)。手证和程序自查，无独立核验。

在线检查　所有副本按原来整套静态表换名，再选接线。
核定向检查　仅二部推论用 Galvin，普通见证只作普通换行。
DP 检查　每份副本按真名整体单射，拼接时相同表上的同一颜色直接合边。

## 一　隔离一半对角对的判据

沿用 Goel 的条件。有限无自环多重图，平行边有身份，两个叶边的四个端点不同，某份普通正常 $k$ 边染色令它们同行。每边恰给静态 $k$ 元表，端表为 $A,B$，$k\ge2$。$R$ 是在同一份列表解中实际能取的全部端色对。称 $c$ 隔离，若 $c\in A\cap B$ 且任何可行端对 $(x,y)$ 都满足 $x=c\iff y=c$。不要求 $(c,c)$ 实际存在。

**定理。** 若 $A\ne B$ 且至少 $\lceil k/2\rceil$ 个颜色隔离，则用有限份原片即可构造一个有普通 $k$ 边染色、却不能按静态 $k$ 元表染色的图。非隔离部分的可行关系可以是任意稠密的关系，甚至无须核对它。若原片二部且两基点异岸，这种情况无条件不可能。

**证明。** 记 $d=\lfloor k/2\rfloor$。选 $k-d$ 个隔离色组成 $C$，其余两端分别为 $S=A\setminus C,T=B\setminus C$，差集大小 $j=|S\setminus T|\ge1$。单份片将 $C$ 逐名原样传递，另将 $S$ 送入 $T$，均指任何存在的解。可依照任何一对差集大小为 $j$ 的 $d$ 元集换名，固定该次指定的 $C$。内部其余名字映入未用的不同新名。每一步的 $C$ 都与两组不交。

可以固定 $C$，把任意 $d$ 元组 $U$ 换成与之不交的全新 $d$ 元组 $V$，甚至任意另一个与 $C$ 不交的 $d$ 元组。先逐个换名，经相邻的 $d$ 元组实现，至多 $d$ 次。若相邻两组公共部分大小 $d-1$，取其中 $d-j$ 个名字再加 $j$ 个新名作中间组，即两次合法操作。相邻副本剪去相接的外叶，把两条端边换成连接两基点的一条实边，列表相同。因而整段任一列表解都把 $C$ 逐名传递，余组只能进余组。总共至多 $2d$ 份。普通解独立换行就能贯通。

现取两组 $X,Y$ 各 $d$ 色，若 $k$ 奇，另加单色 $z$。取临时新组 $W$。依次做
$$
 X\to W,\qquad Y\to X,\qquad W\to Y.
$$
每次固定其余在场的 $k-d$ 名。因此首尾表同为 $P$，$X$ 只能进 $Y$，$Y$ 只能进 $X$，奇数时 $z$ 只能进 $z$。全链至多 $6d$ 份。偶数时直接合并首尾端边，一条实边要求同一真色，矛盾。

奇数时将链的两个外叶作为新中心 $u,v$，另加 $k-2$ 条 $uv$ 平行边和两中心各一个新叶边，全部新表给 $P$。若左新叶边取 $z$，则链输入 $x\ne z$，平行边正好用遍 $P\setminus\{x,z\}$，链输出只能是 $x$ 或 $z$，均不可能。把 $k$ 份这样的件的左新叶端合为一点，右新叶端合为另一点。左汇点必用 $z$，矛盾。普通时每份链首尾同行，平行边用另 $k-2$ 行，两新叶同取剩下的一行，逐份普通置换令汇点各行只见一次。所有新边无自环，最高度不超过 $k$。若每份原片为异岸二部片，依次选择二分方向，首尾封闭及两中心接线始终保持二部，与 Galvin 定理矛盾。证毕。

[程序](check.py)用整组任意到整组的最大允许关系，逐输出记录全部来源，检查三步合成和奇数时左新叶取 $z$ 的局部矛盾。单进程命令 python -I audit/forty/relations/check.py 已过 $2\le k\le100$。任意 $k$ 由上面手证覆盖，程序没有搜索真实图。

## 二　稀疏推论及边界

若 $R$ 不含完美匹配，直接并联 $k$ 份原片到两个中心。普通染色逐份换行，表解必选出完美匹配，矛盾。以下假定含完美匹配。设 $|R|=k+t$，在该匹配外有 $t$ 对，则至少 $k-t$ 行和至少 $k-t$ 列各只有一个可行项。

当 $k\ge7$ 且 $t\le\lfloor k/4\rfloor$ 时，若假设 $T_k$，则由 [Goel v1 强制多数](https://github.com/david44hello/paper_rainbow_matchings_cyclic_packings/blob/d85b988d0a7bddc8821b21f5479934bd2af3f9e0/paper/rainbow_matchings_cyclic_packings_v1.tex#L480-L544) 每个这样的单值行、列都原色传递。确实 $r=k-t\ge5$ 且 $2r-k>2$，可从两端分别使用该结果。因此在完美匹配中至少 $k-2t\ge\lceil k/2\rceil$ 对同时为单值行列，必为隔离色。定理推出 $A=B$。在同表时每个缺失的对角都要求对应行和列各至少两项，故最多缺 $t$ 个对角。这里仅对异表给出超过 Goel 稀疏结论 $k+1$ 的项数范围，最早 $k=8$。没有证明同表全部对角。

原稿强制多数在偶置换边界还允许非恒等映射。本定理无法用于只有单向强制且未追踪输入能流入追踪组的情形。特别是交换两组时若另一组能漏入固定组，第一步就失去跟踪。三色同禁 $11,22,13$ 的抽象关系也不满足定理。先前考虑的 $t<\lfloor k/2\rfloor$ 一般阈值没有得到证明。只用 $k-t$ 个单值行不能按同一个数量计隔离色。余项超过一色时也不能直接把它当作单一固定名。

## 三　核查与停止点

已读 本轮通查记录、Palomar 两种拼写与 edge choosability、arXiv 题名、GitHub 仓库和议题、Tanaka 入口以及 Goel 两口源稿 §§端口与并联限制。另查 本轮专查，GitHub HEAD d85b988，Palomar 的 two-port relations 和 arXiv 的 port relations 与 colouring 组合没有命中。通查 DataCite 超时、另一份 supports 路径 404，检索不穷尽。Goel 作为预印本使用，未复审全文或复编外部工程。在线结果不作静态结论。[既有差商稿](../../LECC_POLE_DIVIDED.md)和[迭代替换](../../LECC_MONIC_POLES.md)已覆盖大量可压缩片。

没有找到满足第一节前提的真实片，无一般证明或反例。这里没有严格少边保证，反设最小坏图时不能以更大接线图调用归纳。


## 四　续查真实两口块

2027-01-02 02:11 北京时间后续查。Palomar 修订 4916 查询 list edge colouring 与 edge precolouring，arXiv API 两种拼写返回 200。GitHub 提交接口 403 限流，直接读取固定提交 d85b988 的原始 TeX，与本地缓存逐字节相同，SHA256 为 55d57bda097ce9c6db7f28a8e562ffb2588efb36a1d5de7aa257beb0731b0494。另读 [PySAT 求解接口源码](https://raw.githubusercontent.com/pysathq/pysat/master/pysat/solvers.py) 并实际用 Glucose 4。没有查到解决本题的直接证据。

在线检查　先选完整静态表，再检查整套合法延拓，允许重选。
核定向检查　只在二部余图上用 Galvin。
DP 检查　删邻边所用的真名，两端都依照同一名字扣除。

### 可直接排掉的一类尝试

保留第一节两口假设。任选一批内部边，给出其合表的正常部分染色。把它们删去，每条余边只扣除与它共端的已用真色，包括两条端边。若余图二部，两基点可选为异岸，最大度至多 $h\ge 2$，余表都至少 $h$ 项，两端余表又能截出不同的 $h$ 元表并同时保留 $\lceil h/2\rceil$ 个原来声称隔离的色，则原片不可能实现这些隔离。理由是删去两片叶后连接两基点仍二部，普通边染色可取 $h$ 行，重新切开得普通同行见证。截表后的片由第一节二部推论必有一份违反隔离的解，合回既定部分染色仍然违反隔离。

特别地，三色时两端表写为 $\{a,b,p\},\{a,b,q\}$，四名不同，声称隔离 $a,b$。若任一普通同行见证有一条非端口行上每条边都允许 $a$，整行染 $a$ 即排除。余图只剩两行，每条边最多扣一个真名，两端可用 $\{b,p\},\{b,q\}$。两基点可分居异岸，因为合并端边后仍有普通两行，故只含路和偶圈。交换 $a,b$ 同理。更一般地，只需一份支撑在 $a$ 上的匹配，覆盖所有三度点并使合口后剩余每圈为偶圈。给定任意这样的匹配，不要求来自事先指定的普通分解。这个检验允许内表有任意多真名。它没有解决每个普通非口行都缺所需颜色的情形。

### SAT 搜索及边界

固定四名 0,1,2,3，左端表 012，右端表 013，目标为隔离 0 和 1。允许的格只有 00、11、23，任意子集都算命中。外层变量为每条内边唯一漏项，内层逐边选一种实际色，限制每对相邻边异色并排除这三个目标格。每轮把漏项作为内层禁用假设。内层有解时，把该解全部内边色对应的漏项作析取加入外层，保证以后至少一边不再支持该解。故每条学习约束都只排除不合目标的配表。外层 UNSAT 可排除全部配表。内层 UNSAT 才给候选，仍需另审。达到停止限制则不判定。

第一类图把完全二部图 $K_{3,3}$ 的一个顶点换成三角形，三个外接点各接一条原边。原图按两岸编号之和模三正常染色，原顶点的三条边各异，三角形每条边取对顶外接色。第二类图是长度 $n$ 的偶圈加对径边，偶圈交替两色，对径边统一第三色。删除指定边并在两端接叶，给叶边原删除行，即为普通同行。代码中按零起算的边序删除，实际位置和端表顺序如下。顶点 0,1,2 是三角形。

|母图|删边|加入约束数|结论|
|---|---|---:|---|
|G8|01|657|排除|
|G8|03|608|排除|
|G8|63|670|排除|
|M8|01|642|排除|
|M8|04|704|排除|
|M12 与 M16|各删 01 或第一条对径边|每项 3000|未定|

首次长搜索在 M12 处人工终止。上表来自有界重跑，每次外层调用限 5000 冲突，每题限 3000 次迭代。单进程命令 python search.py。仅作者计算自查，未输出独立 UNSAT 证明。八点结果局限于给出的五个位置和四色域，不作新图类或阶数下界主张。十二、十六点有限搜索没有完备归约，未继续扩大。没有得到真实满足阈值的两口块，未证明一般否定。

## 附录　独立复算代码

### check.py

```python
def test(k):
    d=k//2
    s={x:{x} for x in range(k)}
    def move(a,b):
        assert len(a)==len(b)==d and a<=s.keys() and not b&s.keys()
        u=set.union(*(s.pop(x) for x in a))
        s.update({x:u for x in b})
    X=set(range(d))
    Y=set(range(d,2*d))
    T=set(range(k,k+d))
    move(X,T)
    move(Y,X)
    move(T,Y)
    assert s.keys()==set(range(k))
    assert all(s[i]==Y for i in X) and all(s[i]==X for i in Y)
    if k%2:
        z=k-1
        assert s[z]=={z}
        assert not any(x!=z and x in s[y] and y in (x,z) for x in s for y in s)
for k in range(2,101):test(k)
print('checked k=2..100')
```

### search.py

```python
from itertools import combinations,product
from pysat.solvers import Solver
def run(E,k,u,v,limit):
    # colours 0..k, omitted k on left, k-1 on right
    m=len(E)
    def x(i,c):return i*(k+1)+c+1
    def one(s,V):
        s.add_clause(V)
        for a,b in combinations(V,2):s.add_clause([-a,-b])
    with Solver(name='g4') as candidate,Solver(name='g4') as real:
        for i in range(m+2):
            one(real,[x(i,c) for c in range(k+1)])
            if i<m:one(candidate,[x(i,c) for c in range(k+1)])
        F=E+[(u,-1),(v,-2)]
        for i,j in combinations(range(m+2),2):
            if set(F[i])&set(F[j]):
                for c in range(k+1):real.add_clause([-x(i,c),-x(j,c)])
        real.add_clause([-x(m,k)])
        real.add_clause([-x(m+1,k-1)])
        for c in range(k-1):real.add_clause([-x(m,c),-x(m+1,c)])
        real.add_clause([-x(m,k-1),-x(m+1,k)])
        for n in range(limit):
            candidate.conf_budget(5000)
            ans=candidate.solve_limited()
            if ans is None:return 'open',n
            if not ans:return 'excluded',n
            forbidden=[a for a in candidate.get_model() if a>0]
            assert len(forbidden)==m
            if not real.solve([-a for a in forbidden]):return 'candidate',forbidden
            sol=[a for a in real.get_model() if 0<a<=m*(k+1)]
            assert len(sol)==m
            candidate.add_clause(sol)
        return 'open',limit
def examples():
    # K3,3 with one left vertex replaced by triangle
    H=[(0,1),(1,2),(2,0),(0,3),(1,4),(2,5)]+list(product((6,7),(3,4,5)))
    for i in (0,3,6):
        yield 'G8-'+str(i),H[:i]+H[i+1:],3,*H[i]
    # odd ladder with antipodal chords on 8-cycle
    for n in (8,12,16):
        H=[(i,(i+1)%n) for i in range(n)]+[(i,i+n//2) for i in range(n//2)]
        for i in (0,n):
            yield 'M'+str(n)+'-'+str(i),H[:i]+H[i+1:],3,*H[i]
if __name__=='__main__':
    for name,E,k,u,v in examples():
        print(name,run(E,k,u,v,3000),flush=True)
```

### bounded.txt

```text
G8-0 ('excluded', 657)
G8-3 ('excluded', 608)
G8-6 ('excluded', 670)
M8-0 ('excluded', 642)
M8-8 ('excluded', 704)
M12-0 ('open', 3000)
M12-12 ('open', 3000)
M16-0 ('open', 3000)
M16-16 ('open', 3000)
```
