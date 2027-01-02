# 评估新插入的 X｜两端需要什么，插入后还差几条边

2026-12-27 · 双端概率树原任务 · 内部手证与可执行附录 V1

固定首尾再双向插入、用遗憾值评估插入项的设想来自陈冯鹏宇。下文是 AI 辅助推导。本文选择以**尚未确定的边里，最少有几条不能同时接好**作为距离单位。旧决定在整个计算中保持不动。没有为颜色编号规定数值距离。

~~~text
1 → A → C       [ X ]       D ← B ← 3
        左边已知的条件     右边已知的条件
~~~

**结果。** 可以用一张两端联合表扮演续值向量。把这次待插的边暂时断开，在两端分别试色，表里记下其余部分最少还差几条边。插入真色 $c$ 时读第 $(c,c)$ 格。读数为零当且仅当同一份真实染色可以接通。每个局部合法的插入至多在共同基线上新增两个缺口。已知基线后，只查基线与多一处缺口两层的联合表就能读出精确数值。§4 给出只查第一层必然分不清的例子。

**没有证明每张目标图都能找到零值。** 这里解决了给定插入项的判定和一种可核对的距离定义。若所有端色对都还差一条边，距离本身仍无法完成最后一步。

**在线检查**　先读完整静态表，再由左右两边向待插位置传回全部可行条件。在线来色时不能这样查看未来，所以下述算法不给 Catlin 八点图的在线三色策略。

**核定向检查**　只使用顶点处互异的真色、有限分支和非负计数，不依赖预算内的核完美定向。

**DP 检查**　要求每条边的两个端口使用同一真色。任意扭转对应会改变接通谓词。即使把计数方法改用于其他谓词，也不能由此得到偶圈一般的 2-DP 可染性。

## 1　两端的条件保持不动

设 $G$ 为有限无自环多重图，边按身份区分，普通 $k$ 边染色见证保证 $\deg(v)\le k$。每边有静态 $k$ 元表 $L$。固定左右各一条分支上已经决定的全部边及真色，合记为 $P$。若同一条边被指定成不同色、用了表外色或相邻固定边同色，立即排除这对分支。若左右各保留多条分支，应逐对保留共同条件或等价的完整边界状态，不混用两条不同历史。

本次要插入 $X=(e,c)$，其中 $e=uv$ 尚未决定，$c\in L(e)$。除了 $P$ 与 $e$，所有尚未确定的边合为 $U$。先不要求中间是一条路，也不要求抽走 $e$ 会把图分成两块。

暂时把每条未定边拆成两个端口，每端都从该边的原表选一个真色。每个顶点上各端口连同固定色两两不同。让 $e$ 在 $u$ 端提出 $a$，在 $v$ 端提出 $b$。对于这样的一份记录 $\omega$，记

$$
 Z(\omega)=\sum_{j=xy\in U}[\omega(x,j)\ne\omega(y,j)].
$$

只计尚未接好的其余边。$e$ 是待插位置，不在这个和里。定义两端联合表

$$
 M_{ab}(t)=\sum_{\omega:\,\omega(u,e)=a,\ \omega(v,e)=b}t^{Z(\omega)},\qquad
 W_{ab}=\min\{j:[t^j]M_{ab}>0\}.
$$

空格取 $W_{ab}=+\infty$。$M_{ab}$ 的各层保留记录数，$W_{ab}$ 只读最少缺口。$a\ne b$ 的格是断开边时的两端要求，不能直接当作一次实际插入。

**插入的判定。** 让新边两端都取 $c$，绝对遗憾定义为

$$
 \boxed{R_P(e,c)=W_{cc}.}
$$

格中记录为零条缺口时，$U$ 的每条边都能合并两端，$e$ 的两端也已经用同一个 $c$，各点又已互异，合并即得完整解。反之，对任一保留 $P$ 和 $e=c$ 的完整解，把未定边各复制到两个端口，恰好贡献一项常数。因此有精确计数恒等式

$$
 M_{cc}(0)=\#\{\text{完整正常列表解，保留 }P\text{ 并采用 }X\}.
$$

没有归一化分母为零的问题。若首尾只规定条件，还没选两侧具体分支，在所有允许的同一对左右分支上求最小值即可判存在。求计数时须确保分支互斥，不能把同一个完整解重计。

### 1.1　这个整数究竟量了什么

$W_{ab}$ 还等于在保留 $P$ 和两个端口要求后，**为了让其余边都能正常着色，$U$ 中至少要暂时空下的边数**。

一向，删去两端不同的边，其余两端同色的边构成正常部分染色。反向，给定部分染色，逐顶点给空着的端口补上局部颜色。轮到一个端口时，至多有 $k-1$ 个真色已被占用，表长为 $k$，因此可选。不同端点可独立选。新增的不同色端口对只可能出现在原本空着的边上。两向取最小即得等号。此处空边只用来给距离定单位，最终验收仍要求所有边都接上。

### 1.2　只看均值为什么会漏掉真解

在固定 $P,X$ 下，每个顶点可在其剩余合法局部赋值中均匀选择，逐顶点独立实施。得到的每一份端口记录等概率。若用非均匀方式，也只需每份合法记录都有正质量。设 $p_j=\Pr(Z=j)$，则

$$
 R_P(e,c)=\min\{j:p_j>0\},\qquad
 R_P(e,c)=0\ \Longleftrightarrow\ p_0>0 .
$$

若没有合法局部赋值，直接记为无穷。绝不在空集上取概率。由 $[Z\ge1]\le Z$ 得 $\mathbb E Z<1$ 足够成功，反向不成立。§3 的例子同时有 $\mathbb E Z=3/2$ 和 $p_0=1/4$。

[上轮修补稿 §5](LECC_TWO_ENDED_REPAIR.md)的树外分歧期望也有这个限制，但该稿的样本空间仅包括围绕一个指定色的重染。只把旧稿阈值改为“有零分支”，仍然只在那种重染规则内充要。这里让每条未定边从原表独立提出两端要求，覆盖所有保留既定条件的真实解。早期[概率稿](LECC_PROBABILITY_REGRET.md)的全支持成功率判据本来就是充要的，问题在于用均值替代了联合事件，或在过窄的样本空间内评估。

## 2　精确区分原有缺口和新插入的影响

定义 $\kappa=\min_{a,b}W_{ab}$。这正好是在暂时抽掉 $e$、保留 $P$ 时，$U$ 中最少必须空着的边数。理由是任意一份这样的部分染色，在 $u,v$ 两端各有至少一个表色可供 $e$ 的端口单独使用。这里两端不必同色。

令 $\ell_P(e,c)=W_{cc}-\kappa$，只对局部合法的 $c$ 定义，衡量新要求 $e=c$ 额外挤掉了几条其余边。**验收看 $R_P(e,c)=\kappa+\ell_P(e,c)$。** 若 $\kappa>0$，即使 $\ell=0$，原先的缺口仍然存在。

**引理 1。** 若 $a,b$ 分别不与 $u,v$ 已固定的真色冲突，则

$$
 \kappa\le W_{ab}\le\kappa+2.
$$

对任意两个局部合法的格子还有

$$
 |W_{ab}-W_{a'b'}|\le [a\ne a']+[b\ne b'].
$$

**证明。** 从抽掉 $e$ 后最少空边的部分染色开始。给 $u$ 端预留 $a$ 时，若它被用掉，至多有一条尚未固定的边使用它。把该边留空即可。给 $v$ 端预留 $b$ 同理。若是同一条平行边，仅算一次。由 §1.1 得上界。反过来忘掉端口要求就得到下界。从一个格子的最优部分染色出发，只为改变了要求的端口作上述预留，交换两格再作一次，得第二式。证毕。

**两层就够。** 对单条候选边，已知 $\kappa$ 后，只要两张 $k\times k$ 的零一表

$$
 A_{ab}=[[t^\kappa]M_{ab}>0],\qquad B_{ab}=[[t^{\kappa+1}]M_{ab}>0].
$$

外层方括号表示指示量。先排除与 $P$ 当场冲突的端口色，之后按下表读数。

| 目标格 | 插入新增的缺口 $\ell$ | 全部缺口 $R$ |
|---|---:|---:|
| $A_{cc}=1$ | 0 | $\kappa$ |
| $A_{cc}=0,\ B_{cc}=1$ | 1 | $\kappa+1$ |
| 两格都是 0 | 2 | $\kappa+2$ |

最后一行依赖引理 1。没有局部合法性时，无穷不能误报为二。**只为判定是否能完成，查常数项就够。** 增加第二层是为了区分失败的程度。这个小表是当前插入位置的读数，不能据此推断每一次移向其他位置都只需保存两个小表。

**引理 2。多个候选的共同限制。** 令 $C$ 为这次所有局部合法的真色。在抽掉 $e$ 的同一份最优部分染色 $Y$ 中，记 $B_c(Y)$ 为 $U$ 中与 $e$ 相邻且已取 $c$ 的边集。则

$$
 \sum_{c\in C}\ell_P(e,c)
 \le\sum_{c\in C}|B_c(Y)|
 \le |\{j\in U:j\text{ 已在 }Y\text{ 中着色且与 }e\text{ 相邻}\}|.
$$

因为对每个 $c$ 留空 $B_c(Y)$ 就能插入该色，而同一条已染边只取一个颜色。最后一项按边身份计。该式同时约束各个分支，不能由三次独立抽取的局部边缘推得同一份 $Y$。

**二度点旁的极限。** 在三列表、简单图、$d(u)=2,d(v)=3$ 且三色均局部合法时，上式右边至多为 3。因此若没有任何颜色能保持基线，三色新增量必恰好为 $(1,1,1)$。这时每份最优 $Y$ 都已把三条邻边染上三个不同的表内色。反过来，若每份最优 $Y$ 都如此，就不可能有任何色保持基线，三色新增量仍全为一。特别在 $\kappa=0$ 的原空边目标中，这精确说明了边界。无解时三个选择仍可全部同分，不能靠挑最小者凭空创造零值。

## 3　一棵树上实际读出 0、1、2

所有表都是 $123$。要插入边 $01$。左边 $02,03$ 分别接到 2、3，右边 $14$ 接到 4。左右已经确定的外边为

| 位置 | 两条固定边及真色 | 如果对应内边接好，它被迫使用 |
|---|---|---|
| 2 | $25=1,26=3$ | $02=2$ |
| 3 | $37=1,38=2$ | $03=3$ |
| 4 | $49=1,4A=2$ | $14=3$ |

$A$ 在边号中代表一个叶顶点。三色在 $01$ 处当前都合法，$\kappa=0$。逐端口计数为

| 插入项 | 两端都取该色的多项式 | 最少缺口 | 必要原因 |
|---|---|---:|---|
| $01=1$ | $1+t+t^2+t^3$ | 0 | $02=2,03=3,14=3$ 可以共存 |
| $01=2$ | $t+2t^2+t^3$ | 1 | $02$ 无法接好 |
| $01=3$ | $2t^2+2t^3$ | 2 | $03,14$ 各自无法接好 |

$01=1$ 时，左侧两个端口在 2、3 间有两种排列，造成 0 或 2 个缺口。右侧一个端口取 2 或 3，造成 1 或 0 个缺口。相乘得到表中第一行。四份记录有一份成功。若要求均值小于一才保留分支，就会丢掉这里唯一能接通的插入项。

## 4　为什么还要保留多一处缺口的那一层

以下两图都是有普通三边染色的简单次三度图，所有表都是 $123$，给定的旧色均固定。两图抽掉待插边后，都恰有一份全部接好的记录。该记录在两端都恰好允许 1 和 2。因而在同一个颜色次序下，两张联合表的常数项**逐格完全相同**，均为

$$
 M(0)=\begin{pmatrix}1&1&0\\1&1&0\\0&0&0\end{pmatrix}.
$$

**图甲。** 六圈 $0,1,2,3,4,5,0$，插入 $05$。固定叶边 $16=27=1$、$38=49=2$。边 $23$ 只能取 3，故路径 $01,12,23,34,45$ 的颜色依次为 $3,2,3,1,3$。插入 $05=3$ 时，左右都被挡。但只需让中间边 $23$ 暂时空着，其余四条依次用 $2,3,3,1$ 即可。$R(3)=1$。

**图乙。** 插入 $01$，其余内边只有 $02,13$，叶边固定 $24=36=1$、$25=37=2$。两条内边各自都只能取 3。插入 3 后这两条都接不上，$R(3)=2$。

图甲是偶圈加叶边，图乙是树，显然均有普通三色见证。这说明即便保留了所有完全接好时的左右联合计数，要准确量出失败相差几条边，仍不能把次一层信息抹去。它也说明直接数两端挡住目标色的次数可能高估距离。至于**有没有**能接通的插入项，第一层在这两图都已给出正确答案。

## 5　插入如何递推，如何避免走入死路

### 两侧向中间传递

先在每个顶点列出满足固定色和原表的局部互异选法。暂不需要任何完整解。按任意顺序处理顶点，先处理的部分向未处理部分传一张表。行标是跨切口各条边在已处理侧的端口颜色，另保留已经见过的待插端口要求。表项是按已闭合边缺口数分层的计数向量。

增加一个顶点时，与已有记录逐一组合。边的第二个端口出现时，若两个端口异色，把对应计数向量整体向高次平移一位。若同色，保持不动。已经闭合的边就可以忘掉。待插位置 $e$ 的两个要求单独记录，不在这里收费。相同新边界的计数逐项相加。给定完整边界记录后，以前历史对剩余部分的影响完全相同，因此能安全合并。

固定一侧的更新是线性的。若左右两块都已分别算好，记两边的完整交界取值为 $s,t$，各自已闭合边的计数向量为 $F_s,G_t$。把新增块 $X$ 的局部选择逐一列出。记 $K_X(s,t)$ 为新增块内部和连接两侧时产生的缺口计数多项式。对已指定的插入项及旧条件必须严格满足，不可用缺口来放宽。待插边取 $c$ 即要求两个指定端口同时为 $c$。只对仍属 $U$ 的边收费，每条恰收一次。于是

$$
 P_X(z)=\sum_{s,t} F_s(z)K_X(s,t;z)G_t(z).
$$

两侧取值分别代表同一份局部记录内的**全部**交界色。左右汇合为双线性，给定左右时对插入块线性，最后读最低非零层有非线性。所有系数非负。没有把两个单独的边缘概率相乘当作联合分布。按一个方向逐顶点计算和两侧分块合并，均只是把同一个有限和分组。附录实现前者，并用反向处理和直接枚举核对。

**连续插入。** 实际选定 $X$ 后，将它并入 $P$，只保留符合它的边界记录，再向中间推进。选下一项时仍须保留其余边界的联合信息，不能只凭上一张 $3\times3$ 读数表猜下一个位置。给定本次候选，若只想生成一份成功的后续路径，保留一个产生常数项的前驱记录即可。若插入块一次定 $r$ 条边，先抽掉这些边算共同基线。局部合法时逐端口留下阻挡边，至多增加 $2r$ 个缺口。充要判据仍是零缺口。

### 什么情况下可以保证不会选错

设 $N(P)$ 为保留当前两侧的完整解数。上述推导独立算出了每个子分支的数目。对下一条尚未确定的边 $e$ 有

$$
 N(P)=\sum_{c\in L(e)} M_{cc}(0).
$$

若有正项，可以任选正项。也可以按各项除以总数的比例抽取。每次都保留至少一份完整见证，而且未定边数严格减少，故至多再插入未定边数次，必然成功。若总数为零，就明确报告这对分支无路可通。此时即便三种读数里有最小者，也不能沿它当成主干继续。单独一格失败不排除其他端色或其他分支。

这套方法不把成功叶集当作输入，却可能花与解决整个相容性问题同等的计算量。若切口有 $w$ 条暴露的边，即使三列表也可有 $3^w$ 量级的状态上界。一般图没有获得图阶无关的小状态保证。

### 原任务还差什么

对已处理左右记录而言，插入项能否接通现在有必要且充分的判据。对所有图而言，还须从普通分解及原表结构证明至少一对起始条件能到达零缺口。条件化在一个已经正质量的父分支上，只能保证选子项时不丢解，不能证明根处本来就有解。用全部常数项算一次与在每步重算，本质上都在求解原约束。没有把这个等价改写当作一般证明。

## 6　来源、核验与复算

本轮检查 arXiv 的 list edge coloring / colouring、预染延拓、约束满足与半环递推，查询 [Palomar 美式拼写](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring)、[英式拼写](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)及遗憾关键词。核对[公开静态题面](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean)仍有占位和 [Catlin 图入口源码](https://raw.githubusercontent.com/truth-mines/online-list-edge-colouring-counterexample/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)的在线分离，未重编。部分三正则和转移矩阵查询超时。所查范围未发现一般静态结论或可直接保证本方法根处正性的证明，不主张检索穷尽或方法新颖。

- [Moustakas，v1，第 4 页式 (2.4)–(2.5)](https://hexagonmath.org/pdf/2612.02177v1#page=4) 用给定块对续值的映射并逐段复合。这里选用作用在联合边界表上的插入转移，未使用其退出博弈的独立性及均衡存在性。
- [Abo Khamis、Ngo、Rudra，FAQ](https://arxiv.org/abs/1504.04044) 的变量消去与[Kolman–Koutecký](https://arxiv.org/abs/1502.05361)的有界树宽约束表述是转移方法背景。本文直接证明计数和读回，无需图宽有界。
- [平面图预染延拓](https://arxiv.org/abs/1709.04027)与 [Jafari 的特定完全图族预印本](https://arxiv.org/abs/2608.22895)不提供本文所需任意静态输入的根处正性证明。

**内部核对。** 下列 Python 3.11 标准库代码可独立运行。按正反两种顶点次序计算整张表。另用允许留空的正常部分染色枚举逐格核对最少缺口，用直接完整染色枚举核对每个对角常数项。两种枚举与端口法共用图表输入。脚本还检查三列表的 $K_4$、同表及异表 $G_8$、平行边、三项同为一、有继承缺口和局部冲突的输入。未进行独立外审或 Lean 验收。执行时不加优化开关，最后应输出 OK。

~~~python
"""Python 3.11, standard library. All edges have separate indices."""
from collections import Counter
from itertools import product

def vertices(E):
    return sorted(set().union(*map(set,E)))

def ports(E,L,P,e,order):
    # Matrix of polynomials. Process vertices and keep exposed half-edge colours.
    assert e not in P and sorted(order)==vertices(E)
    assert all(a in L[j] for j,a in P.items())
    assert all(u!=v for u,v in E)
    F=Counter({((),None,None,0):1})
    for v in order:
        J=[i for i,f in enumerate(E) if v in f]
        local=[t for t in product(*[([P[i]] if i in P else L[i]) for i in J])
               if len(set(t))==len(t)]
        G=Counter()
        for (boundary,left,right,d),mass in F.items():
            for t in local:
                opened=dict(boundary)
                a,b,k=left,right,d
                for i,c in zip(J,t):
                    if i==e:
                        if v==E[i][0]:
                            a=c
                        else:
                            b=c
                    elif i not in P:
                        if i in opened:
                            k+=int(opened.pop(i)!=c)
                        else:
                            opened[i]=c
                G[tuple(sorted(opened.items())),a,b,k]+=mass
        F=G
    return Counter({(a,b,d):n for (s,a,b,d),n in F.items() if not s})

def missing(E,L,P,e,a=None,b=None):
    # Separate oracle. Colour each remaining edge normally or leave it out.
    # The tested edge contributes independent reservations at its two ends.
    used={v:set() for v in vertices(E)}
    for i,c in P.items():
        for v in E[i]:
            if c in used[v]:
                return None
            used[v].add(c)
    for v,c in zip(E[e],(a,b)):
        if c is not None:
            if c in used[v]:
                return None
            used[v].add(c)
    rem=[i for i in range(len(E)) if i not in P and i!=e]
    best=len(rem)
    def rec(k,loss):
        nonlocal best
        if loss>=best:
            return
        if k==len(rem):
            best=loss
            return
        j=rem[k]
        u,v=E[j]
        for c in L[j]:
            if c in used[u] or c in used[v]:
                continue
            used[u].add(c)
            used[v].add(c)
            rec(k+1,loss)
            used[u].remove(c)
            used[v].remove(c)
        rec(k+1,loss+1)
    rec(0,0)
    return best

def counts(E,L,P,e):
    # Independent proper full assignments, by target colour.
    used={v:set() for v in vertices(E)}
    out=Counter()
    def rec(j,c):
        if j==len(E):
            out[c]+=1
            return
        u,v=E[j]
        for y in ([P[j]] if j in P else L[j]):
            if y in used[u] or y in used[v]:
                continue
            used[u].add(y)
            used[v].add(y)
            rec(j+1,y if j==e else c)
            used[u].remove(y)
            used[v].remove(y)
    rec(0,None)
    return out

def check(name,E,L,P,e,verbose=False):
    V=vertices(E)
    assert all(sum(v in f for f in E)<=min(len(L[j]) for j in range(len(E)))
               for v in V)
    F=ports(E,L,P,e,V)
    assert F==ports(E,L,P,e,V[::-1])
    base=missing(E,L,P,e)
    assert base==min((d for a,b,d in F),default=None)
    solutions=counts(E,L,P,e)
    table={}
    for a,b in product(L[e],repeat=2):
        coeff={d:F[a,b,d] for d in range(len(E)) if F[a,b,d]}
        r=min(coeff,default=None)
        assert r==missing(E,L,P,e,a,b)
        table[a,b]=r
        if r is not None:
            assert base<=r<=base+2
        if a==b:
            assert F[a,a,0]==solutions[a]
            if verbose:
                print(name,a,coeff)
    for (a,b),i in table.items():
        for (x,y),j in table.items():
            if i is not None and j is not None:
                assert abs(i-j)<=int(a!=x)+int(b!=y)
    if base is not None:
        for a,b in product(L[e],repeat=2):
            if table[a,b] is not None:
                read = base if F[a,b,base] else base+1 if F[a,b,base+1] else base+2
                assert read == table[a,b]
        if all(table[c,c] is not None for c in L[e]):
            cap=sum(len(set(f)&set(E[e])) for j,f in enumerate(E)
                    if j not in P and j!=e)
            assert sum(table[c,c]-base for c in L[e])<=cap
    return [table[a,a] for a in L[e]],solutions

# Two fixed sides. Vertices are single characters, including A.
E='01 02 03 14 25 26 37 38 49 4A'.split()
P=dict(zip(range(4,10),'131212'))
r,t=check('tree',E,['123']*10,P,0,True)
assert r==[0,1,2] and t=={'1':1}
F=ports(E,['123']*10,P,0,vertices(E))
assert all(F['1','1',d]==1 for d in range(4))
# There is only one direct insertion. Its mean defect is still 3/2.
for name,E,L,i,e,wanted in [
    ('K4','01 02 03 12 13 23'.split(),['123']*6,0,5,[2,0,0]),
    ('G8','01 12 20 03 14 25 36 46 56 37 47 57'.split(),['123']*12,3,4,[0,2,2]),
    ('mixed','01 12 20 03 14 25 36 46 56 37 47 57'.split(),
     '123 134 234 123 124 234 124 234 134 123 134 124'.split(),3,4,None),
    ('parallel','01 01 12 23 23 30'.split(),['123']*6,0,3,None)]:
    r,t=check(name,E,L,{i:'1'},e)
    n=[t[c] for c in L[e]]
    print(name,'regret',r,'full',n)
    assert wanted is None or n==wanted
    if name=='mixed':
        assert t['2']==48
# Every insertion leaves exactly one gap although the graph without pins is colourable.
E='01 02 13 14 25 26 37 38 49 4A'.split()
P=dict(zip(range(4,10),'122313'))
r,t=check('blocked',E,['123']*10,P,0,True)
assert r==[1,1,1] and not t
print('blocked',r)
# Two incompatible earlier pins away from the tested edge. Even omitting e costs 1.
E='01 02 13 14 25 26 37 38 49 4A 5B BC CD DE DF'.split()
# Additional branch: BC and CD are both forced to colour 3 by pins at B and D.
# Use two pins at B, a third edge at B is provided by adding BG.
E.append('BG')
P.update({10:'2',13:'1',14:'2',15:'1'})
r,t=check('inherited',E,['123']*len(E),P,0,True)
assert missing(E,['123']*len(E),P,0)==1 and r==[2,2,2] and not t
print('inherited',r)
# One middle gap can release both blockers simultaneously.
E='05 01 12 23 34 45 16 27 38 49'.split()
P=dict(zip(range(6,10),'1122'))
r,t=check('cycle',E,['123']*10,P,0,True)
assert r==[0,0,1] and t=={'1':1,'2':1}
F=ports(E,['123']*10,P,0,vertices(E))
assert sum(n for (a,b,d),n in F.items() if d==0 and '3' in (a,b))==0
# Same zero-order matrix as the 6-cycle, but the endpoints are forced separately.
E='01 02 13 24 25 36 37'.split()
P=dict(zip(range(3,7),'1212'))
r,t=check('separate',E,['123']*7,P,0,True)
T=ports(E,['123']*7,P,0,vertices(E))
assert all(F[a,b,0]==T[a,b,0] for a,b in product('123',repeat=2))
assert r==[0,0,2]
# Local impossibility must not be misreported as distance 2.
r,t=check("local","01 02 13 14".split(),["123"]*4,{1:"1",2:"2",3:"3"},0)
assert r==[None,None,None]
print('OK')
~~~
