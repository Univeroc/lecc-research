# 离线匹配博弈能给共同击中问题什么条件

2026-12-27 · [跨匹配反证原任务](LECC_KELSHI_OVERLAP.md)的补充 · 手证自查 V1

陈冯鹏宇提出用博弈论考察本题。下述博弈、计数和推导由 AI 给出。未作独立复核、Lean 验收或首创性判断。

**结论。** 在简单无三角形、普通三边可染、全局至多四色的三列表分支，任选五个危险结构，若各有至少五条候选边，则有一份匹配同时击中它们。§5 给出同一个随机策略，每项漏掉的概率至多 $25/126<1/5$。因此该分支假想的五项极小失败族中至少一项只有三或四条候选。未排除这样的族，也未解决一般 LECC。

**和同期稿的关系。** §3 的 $2(m-s)$ 界同[新凯尔希组 §2](LECC_KELSHI_TRIPLES.md)，不重复计作进展。这里给出一般度数、多重图及接近取等时的形式。§4 用带权最优反应推导逐项概率。§5 用[概率稿 §2](LECC_PROBABILITY_MATCHING.md)的首边递推，额外分析五条候选的邻接和补色。原概率稿的六条门槛适用范围更广。

**在线检查**　双方先看到全图和完整列表，对手只能挑选已经确定的障碍。  
**核定向检查**　只在匹配之间换边，不使用一般线图的核完美定向。  
**DP 检查**　所有预选边在两端共用全局真色 $a$。任意扭转对应没有这项保证。

## 1　检查一项和同时满足全部

设 $G$ 为有限无自环多重图，边有独立身份，$k\ge\Delta(G)$ 且 $k\ge1$，每条边的静态列表有 $k$ 色。固定一个真色 $a$，置

$$
A=\{e:a\in L(e)\},\qquad T(e)=L(e)\setminus\{a\}.
$$

令 $\mathcal K$ 为按边包含极小的 $T$ 不可染子图全体。对 $K\in\mathcal K$，记 $P_K=A\cap E(K)$，$p_K=|P_K|$。匹配 $M\subseteq A$ 击中 $K$ 指 $M\cap P_K\ne\varnothing$，以 $h_K(M)$ 记该事件的指示数。

原表可染当且仅当有一份匹配击中整个 $\mathcal K$。正向取实际的 $a$ 色类。反向把匹配染成 $a$，余图若不能按 $T$ 染就含一个漏掉的极小障碍。$\mathcal K$ 为空时取空匹配。只击中一个真子族一般不够。

对非空子族 $\mathcal F\subseteq\mathcal K$，$m=|\mathcal F|$。双方同时选择。染色方出一份 $A$ 匹配，检查方出一个 $K\in\mathcal F$，检查方收益为 $1-h_K(M)$。染色方最小化此收益，博弈值为

$$
v(\mathcal F)=\min_{\mu}\max_{K\in\mathcal F}\Pr_{M\sim\mu}[M\cap P_K=\varnothing].
$$

若有共同匹配，值为零。否则检查方均匀抽查就至少赢 $1/m$。若 $\mathcal F$ 还是按成员包含极小的失败族，则对每个 $K$ 都有只漏 $K$ 的匹配 $M_K$。染色方均匀随机选这 $m$ 份匹配，恰把漏掉每项的概率压到 $1/m$。所以

$$
\boxed{v(\mathcal F)=1/m\quad\text{对每个极小失败族成立。}}
$$

例如若真有五项的极小失败族，双方均衡时可使每项都有 $80\%$ 的击中率，每次实际出手却恰漏一项。这个例子是假设推论。对任意 $m$ 项，若能把最大漏项概率压到**严格小于** $1/m$，则期望漏项数小于一，必有一次全中。

## 2　一次换边能破坏一个已击中障碍的方式有多少

用 $N(y)$ 表示母图中与边 $y$ 相邻的其他边的集合。定义

$$
b_J=\max_{y\in P_J}|(N(y)\cap A)\setminus P_J|,
\qquad \max\varnothing=0.
$$

**局部界。** 若 $y=uv\in P_J$，则按 $T$ 染好 $J-y$ 后，$y$ 的 $k-1$ 种余色必须全被相邻边占用。故 $y$ 至少有 $k-1$ 条不同的邻边在 $J$ 内。记 $\mu_G(u,v)$ 为平行边条数，含 $y$。母图中不同邻边共有 $d_G(u)+d_G(v)-\mu_G(u,v)-1$ 条。属于 $A$ 却不属于 $P_J$ 的邻边都在 $J$ 外，因而

$$
|(N(y)\cap A)\setminus P_J|
\le d_G(u)+d_G(v)-\mu_G(u,v)-k
\le k-\mu_G(u,v)\le k-1.
\tag{1}
$$

**换边。** 给定 $M$ 及任一 $x\in A$，删去 $M$ 中邻接 $x$ 的边，再放入 $x$，得匹配 $M*x$。若 $M$ 击中 $J$ 而 $M*x$ 漏掉 $J$，则 $x\notin P_J$，且 $x$ 邻接 $M\cap P_J$ 中的每一条边。于是

$$
\{x\in A:h_J(M*x)=0\}
= (A\setminus P_J)\cap\bigcap_{y\in M\cap P_J}N(y)
\qquad(h_J(M)=1).
\tag{2}
$$

右侧至多 $b_J$ 条。即使不同障碍共用一条击中边，也能对每个障碍分别用式 (2)。若 $x$ 自己就在 $P_J$ 中，换掉旧代表后仍击中 $J$，这一点将三列表下的四条邻边压到了至多两种实际损失。

## 3　纯策略的补入判据与重叠上界

任选非空 $\mathcal S\subseteq\mathcal F$，写

$$
X_{\mathcal S}=\bigcap_{K\in\mathcal S}P_K,\qquad
B_{\mathcal S}=\sum_{J\in\mathcal F\setminus\mathcal S}b_J.
$$

若已有一份匹配 $M$ 击中 $\mathcal F\setminus\mathcal S$，且 $|X_{\mathcal S}|>B_{\mathcal S}$，则至少 $|X_{\mathcal S}|-B_{\mathcal S}$ 个 $x\in X_{\mathcal S}$ 能使 $M*x$ 击中全族。因为这些 $x$ 都会击中 $\mathcal S$，而据式 (2)，所有会破坏其他成员的选择合起来至多 $B_{\mathcal S}$ 个。由此也可先删去满足严格不等式的一组障碍，解完剩余族再逆序补入。

若 $\mathcal F$ 是极小失败族，任一真子族都有共同匹配。对上述补入判据取逆否，得到

$$
\boxed{\displaystyle
|X_{\mathcal S}|\le B_{\mathcal S}\le(k-1)(m-|\mathcal S|).}
\tag{3}
$$

三列表下 $m=5$ 时的必要上界如下。表中计数的是同时属于指定各项的边，允许也属于其他项。

| 指定障碍数 $s$ | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| 共同候选边数上界 | 8 | 6 | 4 | 2 | 0 |

在[前稿 §5.1](LECC_KELSHI_OVERLAP.md)的简单图、普通三边可染、全局至多四色且排除 $K_4$ 分量的条件下，第四列还能用该节的单独论证从二降到一。若有三个障碍共用至少五条候选边，只要另外两个已有共同匹配，就一定能补齐这五项。

**接近上界时能换到多少见证。** 固定一份击中补族的 $M$。极小失败假设下，每个 $x\in X_{\mathcal S}$ 至少使补族中一项失去击中。把每种换法的损失项数相加，按式 (2) 至多 $B_{\mathcal S}$。故至少

$$
\max(0,\,2|X_{\mathcal S}|-B_{\mathcal S})
\tag{4}
$$

种换法只漏一项。若 $|X_{\mathcal S}|=B_{\mathcal S}$，每种换法恰漏一项，且每个补族成员 $J$ 恰被 $b_J$ 种换法漏掉。特别地，五项中若一项有八条候选边，从任一只漏它的见证出发，换入这八条边会分别得到只漏其余四项的见证，每项恰好两次。若只有七条，也至少有六种只漏一项，覆盖至少三种不同漏项。这些约束对每份起始见证都成立。

## 4　用极小极大定理得到同一份随机策略

对任意非空有限障碍族，不必假设极小或失败，存在一个匹配分布 $\mu$，同时满足

$$
\boxed{\displaystyle\Pr_{M\sim\mu}[h_J(M)=1]\ge r_J:=\frac{p_J}{p_J+b_J}\quad(J\in\mathcal F).}
\tag{5}
$$

若 $p_J=0$，约定 $r_J=0$，此项本来就无法击中。

**证明。** 任给非负权 $w_J$，取最大化 $\sum_J w_J h_J(M)$ 的匹配 $M$。记已击中项为 $\mathcal H$，未击中项为 $\mathcal U$。对每个 $x\in\bigcup_{K\in\mathcal U}P_K$，改用 $M*x$ 会获得所有含 $x$ 的未击中项，所得权重至多等于失去的权重，否则违背最优性。把不等式对不同的真实边 $x$ 各加一次。每个未击中项被计 $p_K$ 次，每个已击中项按式 (2) 至多失去 $b_J$ 次。所以

$$
\sum_{K\in\mathcal U}p_Kw_K\le\sum_{J\in\mathcal H}b_Jw_J.
\tag{6}
$$

在另一个有限零和博弈中令检查方收益为 $r_J-h_J(M)$。对检查方任一分布 $\lambda$，取 $w_J=\lambda_J/(p_J+b_J)$，分母为零时取零。式 (6) 正好说 $\sum_J\lambda_J(r_J-h_J(M))\le0$。由有限零和博弈极小极大定理，存在同一份匹配分布对每个纯检查项都使该收益的期望不大于零。证毕。

若 $\sum_J(1-r_J)<1$，期望漏项数小于一，故有共同匹配。一般情况下不能从式 (5) 直接推出全中。例如在普通三边可染、全局至多四色的三列表分支，前稿 §2.2 给出 $p_J\ge3$，式 (1) 给出 $b_J\le2$，从而每项至少有 $3/5$ 的击中率。这一保证本身没有越过五项时所需的严格 $4/5$ 门槛。

## 5　五个障碍各有至少五条候选时的共同匹配

**定理。** $G$ 简单无三角形，有普通三边染色。每边三元表，所有真色合计至多四种。取任一真色 $a$，定义同 §1。给 $A$ 中的边均匀随机排列，依次接受与已选边不相邻的边。对每个 $p_K\ge5$ 的障碍，这一策略漏掉它的概率至多 $25/126$。因此任意指定的五个这样的障碍，以至少 $1-5\cdot25/126=1/126$ 的概率被同一份匹配全部击中。它们的候选集允许重叠。

**在线检查**　随机排列在读完真色 $a$ 的整个支持集后生成。  
**核定向检查**　普通三边染色只用于给非候选边赋色及局部双色交换。  
**DP 检查**　删掉 $a$ 后非候选全为同一三元表，候选为其中的二元子集。

### 5.1　把单项漏掉的概率压到五分之一以下

固定 $K$，记 $P=P_K$，对每个 $f\in A\setminus P$ 写 $H_f=N(f)\cap P$。漏掉 $K$ 要求每条候选之前都有更早的相邻外边。对 $S\subseteq P$，令 $q(S)$ 为这一要求在 $S$ 上成立的概率。只保留 $H_f$ 与 $S$ 交非空的外边，数目记作 $d$。这些外边和 $S$ 中最早的边若是候选就失败，若是外边 $f$ 则已满足 $S\cap H_f$，余下相对次序均匀。因此

$$
q(\varnothing)=1,\qquad
q(S)=\frac{\sum_{f:H_f\cap S\ne\varnothing}q(S\setminus H_f)}{|S|+d}
\quad(S\ne\varnothing).
\tag{7}
$$

已有[概率稿式 (1)](LECC_PROBABILITY_MATCHING.md)给出 $q(P)\le3^{-|P|/4}$。也可直接在式 (7) 归纳，因 $0\le h\le4$ 时 $3^{h/4}\le1+h/2$，且由式 (1) 每条候选至多邻接两条外边，故 $\sum_f |S\cap H_f|\le2|S|$。当 $|P|\ge6$，得 $q(P)\le1/(3\sqrt3)<25/126$。

以下令 $|P|=5$。设 $n=|S|$，把所有正的 $h_f=|S\cap H_f|$ 降序排成 $h_1,\ldots,h_d$。有

$$
h_1\le\min(n,4),\qquad \sum_i h_i\le2n,\qquad h_1+h_2\le n+2.
\tag{8}
$$

涉及的项不存在时略过该限制。最后一式来自两条不同外边至多有两条共同邻边。若外边相邻，只有公共端点处可能有一条，因为无三角形。若外边不相邻，连接二者端点的边组成匹配，否则形成三角形。

置 $u_0=1$。对 $1\le n\le4$，将式 (7) 中的各项换成上界 $u_{n-h_i}$，在式 (8) 的所有整数分拆上取最大值 $u_n$。第五行先把超过 $25/126$ 的分拆单列。§6 给出精确有理数代码。

| $n$ | 允许分拆数，含空分拆 | 上界 | 达到表中上界的分拆之一 |
|---|---:|---:|---|
| 1 | 3 | $2/3$ | $1,1$ |
| 2 | 9 | $1/2$ | $2,2$ |
| 3 | 22 | $13/36$ | $3,2,1$ |
| 4 | 50 | $2/7$ | $4,2,2$ |
| 5 | 90 中除以下三种 | $25/126$ | $3,3,3,1$ |

三种例外为 $(4,3,3)$、$(4,3,2,1)$、$(4,3,1,1,1)$，总和都是十。于是每条候选恰邻接两条外边。把前两条外边记作 $x,y$，五条候选简记为 $1,\ldots,5$。由式 (8) 可重标成 $H_x=1234,H_y=125$。尚缺的恰是 $3,4,5$ 各一次。将这些位置分给其余外边，除去 $3,4$ 互换，按式 (7) 得

| 其余 $H_f$ | $q(P)$ | 处理 |
|---|---:|---|
| $345$ | $5/24$ | §5.2 排除 |
| $34,5$ | $457/2268$ | §5.2 排除 |
| $35,4$ | $2213/11340$ | 小于 $25/126$ |
| $3,4,5$ 各自单独 | $461/2400$ | 小于 $25/126$ |

### 5.2　两个超标形状都不可能是极小障碍

这两型均有外边 $z$ 邻接 $3,4$。每条候选已有两条外邻边，又有至少两条 $K$ 内邻边，故恰有两条 $K$ 内邻边。

边 $x,y$ 有两条共同邻边 $1,2$，故 $x,y$ 不相邻，$1,2$ 在两对端点间组成完美匹配。同理 $3,4$ 在 $x,z$ 端点间组成完美匹配。若 $y,z$ 有公共端点，该点会有两条不同的边分别通向 $x$ 的端点，和简单无三角形矛盾。因此 $x,y,z$ 的六个端点互异。前四条候选组成两条不交的二边路，都从 $y$ 的一个端点经 $x$ 的一个端点通向 $z$ 的一个端点。

- $H_z=345$ 时，候选 $5$ 连接 $y,z$ 的端点。不能连同一路的两端，否则有三角形。因此五条候选组成一条五边路。
- $H_z=34$ 时，候选 $5$ 邻接 $y$ 而不邻接 $x,z$。简单性使它的另一端在六点以外。因此五条候选组成不交的二边路和三边路。

这些路的内点在 $K$ 中度二，因为都已经接了一条外边。每条路的端边在 $K$ 内恰有两条邻边，其中一条是接在内点的路边，故路端点在 $K$ 中也为二度。每个路端都有唯一一条非候选接边。

将三种剩余真色记为 $1,2,3$。先将 $K-P$ 按普通三边染色染好，其边全允许这三色。可以随意统一置换颜色。对一条二元表路，若一端接边的颜色不在对应端边的表中，从另一端贪心就能补好。因此一条五边路总能选一次置换补好。

现在有二边路和三边路。固定一端接边的颜色，在不检查另一端接边的情况下沿路贪心，至少有一种末边色可达，故至多一种另一端接边色会使之失败。反向也成立。若起点接边颜色不在首表，必成功。于是对两端接边颜色不同的路，六种统一置换中至多两种失败。

三边路即使两端接边同色，六种置换中也至多两种失败。若三张二元表相同，可以交替染使首末均避开该色。否则取第一处相邻异表。在此前同表段，两个可能迫使首边单选的起点色会导致两种不同的末色。至多一种末色属于下一张表，另一种会使下一边有两个选择。某一步有两种可达颜色后，后续各边的两种表色都可达。因此至多一个同色输入会失败，它对应两种置换。

若二边路两端接边异色，两条路总共至多排除四种置换，已经成功。否则记二边路两端接边色为 $u,u$，另两色为 $v,w$。把 $u$ 送到二边路首表之外，有两种置换都能补好二边路。若三边路恰有一个端色是 $u$，两种置换固定这一端、改变另一端，至少一种成功。若三边路两端同色且不同于 $u$，两种置换给出两个不同的同色输入，也至少一种成功。

故只剩下列两种分布。在 $K-P$ 内，四个路端都是叶，从其中一端出发的双色分量是一条路，至多经过另一端点。交换分量的两种颜色仍是合法的非候选染色。

- 三边路两端为 $u,u$。从二边路一个端点出发交换 $u,v$ 分量。若只碰一个二边路端，二边路两端已不同。若碰两个，二边路为 $v,v$ 且三边路仍为 $u,u$，属于两路分别同色但不同于对方的情形。
- 三边路两端为 $v,w$。从三边路的 $v$ 端出发交换 $u,v$ 分量。它不能到 $w$ 端。若到一个二边路端，二边路两端变为异色。否则三边路两端变成 $u,w$，恰有一端与二边路同色。

两种情况都可以重新选一次统一置换补好两路。这里允许一条非候选接边连接两个路端，双色分量可以只含这一条边。

两种超标形状都与 $K$ 的不可染性矛盾。式 (7) 因而给出所需的严格概率界。这里的概率针对固定障碍，所有障碍共用同一个随机排列。最后相加用了并集界，不假设独立。

特别地，若五项没有共同匹配，必有一项至多四条候选。它也至少有三条，因为普通三边染色有六种统一换名，每条候选只禁止两种，至多两条候选时必能有一次换名满足整个 $K$。因此要继续检查的是三或四条候选的成员。

## 6　复算 §5 中的有限算术

下列代码检验整数分拆、四个五元素关联模式和两路的置换及换色。路径检验用三色分别编号 $0,1,2$，每条二元表用缺色表示。五张表和四个接边色共有 $3^9=19683$ 份输入，其中 36 份不能只靠统一置换。对剩余两种端色分布核对所有可能的双色路另一端。邻接归约和双色分量的存在依赖手证。未枚举母图或原项目实例。

~~~python
from fractions import Fraction as Q
from functools import cache

def parts(n, top):
    if n == 0:
        yield ()
        return
    for j in range(min(top, n), 0, -1):
        for tail in parts(n-j, j):
            yield (j,) + tail

u = [Q(1)]
for n in range(1, 6):
    table = [(sum((u[n-h] for h in t), Q(0))/(n+len(t)), t)
             for total in range(2*n+1)
             for t in parts(total, min(n, 4))
             if len(t) < 2 or t[0]+t[1] <= n+2]
    assert len(table) == [3, 9, 22, 50, 90][n-1]
    if n < 5:
        u.append(max(table)[0])
    else:
        assert u == [1, Q(2,3), Q(1,2), Q(13,36), Q(2,7)]
        assert {t for v,t in table if v > Q(25,126)} == {
            (4,3,3), (4,3,2,1), (4,3,1,1,1)}
        assert max(v for v,t in table if v <= Q(25,126)) == Q(25,126)

@cache
def prob(S, hs):
    if S == 0:
        return Q(1)
    active = [h for h in hs if h & S]
    return sum((prob(S & ~h, hs) for h in active), Q(0))/(S.bit_count()+len(active))

def mask(s):
    return sum(1 << (int(c)-1) for c in s)

for rest, expected in [(('345',),Q(5,24)), (('34','5'),Q(457,2268)),
                       (('35','4'),Q(2213,11340)), (('3','4','5'),Q(461,2400))]:
    assert prob(31, tuple(map(mask, ('1234','125')+rest))) == expected
assert 1-5*Q(25,126) == Q(1,126)

from itertools import product, permutations
colors=range(3)
pairs=list(product(colors,repeat=2))
perms=list(permutations(colors))
def valid_path(drops, x, y):
    avail={x}
    for a in drops:
        avail={b for b in colors if b!=a and avail-{b}}
    return bool(avail-{y})
def bad(a,s):
    return {p for p in perms if not valid_path(a,p[s[0]],p[s[1]])}
for t in [2,3]:
    for a in product(colors,repeat=t):
        for s in pairs:
            assert len(bad(a,s)) <= (4 if t==2 and s[0]==s[1] else 2)
def residual(s):
    u,v,w,z=s
    return u==v and (u==w==z or len({u,w,z})==3)
count=surv=0
for a in product(colors,repeat=5):
    for s in product(colors, repeat=4):
        count+=1
        if len(bad(a[:2],s[:2])|bad(a[2:],s[2:]))==6:
            assert residual(s)
            surv+=1
for s in product(colors,repeat=4):
    if not residual(s): continue
    u=s[0]
    i=0 if s[2]==u else 2
    v=(u+1)%3 if i==0 else s[2]
    for j in [None]+[j for j in range(4) if j!=i and s[j] in (u,v)]:
        r=tuple(u+v-c if k in (i,j) else c for k,c in enumerate(s))
        assert not residual(r)
print('checked paired paths',count,'cases requiring swaps',surv)
assert (count,surv)==(19683,36)
print('OK')
~~~

## 7　边界和查新

尚未排除五项中含三或四候选的极小失败族，或五项以上的混合障碍。可继续检验同一族中按式 (4) 得到的多份只漏一项的见证能否同时满足[前稿 §1.4 的任意代表可达性](LECC_KELSHI_OVERLAP.md)。没有得到一般 LECC 的证明或反例，没有扩大母图枚举。

本轮检索了 [arXiv 两种拼写](https://arxiv.org/search/?query=%22list+edge+coloring%22+OR+%22list+edge+colouring%22&searchtype=all&order=-announced_date_first&size=50)、[math.CO 当月目录](https://arxiv.org/list/math.CO/2026-12?show=2000)、[Palomar](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring) 两种拼写、GitHub，兼查稳定匹配、零和博弈、带权独立横截及彩虹匹配。未找到覆盖一般猜想或本轮多重重叠问题的现成解。部分搜索入口限流，检索不穷尽。

- [Galvin 1995](https://doi.org/10.1006/jctb.1995.1011) 是已发表的二部多重图定理。对照 [Palomar v2](https://data.palomar-registry.org/entries/PALOMAR-2026-10-18-000029-v2.json) 与 [Gale–Shapley、Galvin 的形式化项目](https://github.com/jtraverso/galvin-dinitz)。稳定匹配给出了博弈论工具能用于本题的先例。
- [在线分离登记](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json)和 [G8 源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean) 陈述静态为三、在线为四。[一般题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean)仍有占位。未重编外部 Lean。
- [Jafari 预印本](https://arxiv.org/abs/2608.22895)限特定完全图族。[带权独立横截](https://arxiv.org/abs/1907.00033)和[彩虹匹配](https://arxiv.org/abs/2401.06029)的通常分块设定与这里一条边可同时击中多项有别。以上手证没有依赖其计算或预印本主张。
- §5 另查随机贪心匹配、无三角形图和 Kempe 交换。[随机贪心匹配项目](https://github.com/methuku-git-hub/random-greedy-matching-lean)研究未覆盖顶点数，[渐近列表边染色算法](https://arxiv.org/abs/1812.10309)处理渐近界。这里直接沿用项目概率稿的一次随机扫描。
