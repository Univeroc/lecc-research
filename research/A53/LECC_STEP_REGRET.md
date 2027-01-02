# 双端遗憾｜坚持这一步，会额外改动多少个旧决定？

2026-12-27 · 偏题记录，退出双端插入任务的成果清单。

> [任务理解纠正](../CORRECTIONS.md#step-insertion-dec27)。下文允许修改旧决定的比较是 AI 自行引入的另一个问题。用户要评估的是固定首尾后向中间新插入的项。保留原推导供追溯。

陈冯鹏宇提出要量出“这一步和应该的那一步差多远”。这里把“应该”定义为同一处境下，能使全局修正代价最小的所有选择，允许并列。把一条先前定过的边最终换色计作一次改动。未定边自由选择，左右锚点固定不动。代价按终值比较，暂不计实际操作顺序、连锁操作的轮数或成功概率。

**在线检查**　比较几种可能的当前选择时，两边看到完整的静态列表，先前暂定色还可撤回。不能推出 Catlin 八点图在线三可涂。

**核定向检查**　只用逐边赋色、最小代价和边界状态，不使用核完美定向。

**DP 检查**　旧决定是否改变以及两端是否重复，均按同一真色判断。计数方法可换冲突谓词，下面的三色强制、交替换色和存在性结论不推广到任意扭转对应。

## 1　把“这一步”单独拿出来比较

固定图和静态表。$A$ 是已锁死的端色等条件，$H$ 是两端此前暂定的若干条边和颜色，$e$ 是仍未决定的下一条边。三者涉及的边互不重复。每次比较只改 $e$ 的选择。设

$$
d_c=\min_{\substack{Y\text{ 是同一份完整正常列表解}\\ Y\text{ 满足 }A,\ Y(e)=c}}
\sum_{j\in\operatorname{dom} H}[Y(j)\ne H(j)],\qquad d_*=\min_{b\in L(e)}d_b.
$$

无解的那一格记为 $+\infty$。当 $d_*<\infty$ 时，定义

$$
\boxed{r(c)=d_c-d_* .}
$$

- $d_*$ 表示在这一步之前就已经无法避免的最少改动数。
- $r(c)$ 表示**坚持这一步**相较于最佳选择要多改多少个旧决定。两种条件下都允许其余边重新优化，不能拿一个糟糕的后续方案和另一个最优后续方案比较。
- $d_c=0$ 才表示两端和所有旧决定原样保留、坚持 $c$ 仍有同一份完整解。若 $d_*=0$，这等价于 $r(c)=0$。若 $d_*>0$，零遗憾只表示这一步没有加重此前的损失。
- 若所有 $d_c$ 都是无穷，说明固定端色下连放开全部暂定决定也无法完成。此时不做无穷相减。第 4 节给出仍可比较的有限量。

这相当于在每个当前选项上分别求带条件的最小代价，再减共同基线。优化文献常把前者称为 min-marginal。这里的“距离”是额外代价，无须满足几何距离的对称性。若左右两边都曾就同一条边作过不同提议，应先明确计价单位。本文 $H$ 每条边只记一次。

## 2　为什么要暂时坚持这一步

若把刚才的选择也当作可以付一单位改掉的普通暂定色，那么在仍有完整解时，新增最小代价只有

$$
\min_b\bigl(d_b+[b\ne c]\bigr)-d_*=\min\{r(c),1\}.
$$

当 $c$ 最优时保留即可。否则要么坚持它，多付 $r(c)$，要么撤回，付一次便可改选最优色。这个等式说明允许立刻撤销会把所有正整数遗憾压成同一个 1。若撤销价格改成 $\lambda\ge0$，右边变成 $\min\{r(c),\lambda\}$。改变撤销价格时，从何时开始宁愿坚持 $c$，也能读出 $r(c)$。

这里有两种不同的更新。在整轮内固定 $H$，把已做的新选择逐步锁进 $A$，则每一步都是同一个价值函数的差。在沿途最小代价有限时，逐步遗憾相加等于最后代价减开始代价。若每步都并入可撤回的 $H$，相加时应使用上面的截断增量。

## 3　同样眼下可选，后果为 0、1、2

图的主路是 $0,1,2,3,4,5,6$，另有两条边 $17,48$，全表均为 $123$。两条锚边固定取 1。三条旧决定为 $01=2,45=3,56=2$。现在给 $23$ 选色，$12,34$ 尚未决定。

~~~text
       7                     8
       |1                    |1
0--2---1---?---2--c--3---?---4---3---5---2---6
~~~

示意图以边号说明为准。左端 $17=1$，右端 $48=1$。当前 $23$ 的两个端点都没有已染邻边，所以三个颜色此刻都允许。

| 坚持 $23$ 的颜色 | 最少改动 | 一份达到下界的方案，未列的旧决定保持不变 |
|---|---:|---|
| 1 | 0 | $12=3,34=2$ |
| 3 | 1 | $01$ 改为 3，取 $12=2,34=2$ |
| 2 | 2 | $45$ 改为 2，$56$ 改为 3，取 $12=3,34=3$ |

若 $23=3$，则 $12$ 要避开 1 和 3，只能用 2，逼 $01$ 改色。若 $23=2$，则 $34$ 只能用 3，逼 $45$ 用 2，又逼 $56$ 离开 2。这给出所列下界。左右分支可以在 $23$ 处同时成立。

**完成方案数也分不出后两种选择。** 把旧决定允许修改后，两种选择各有两份完整解。按改动条数记幂次，它们对应的计数多项式分别为

$$
F_1(t)=1+2t+3t^2+2t^3,\qquad
F_3(t)=t+t^2,\qquad F_2(t)=2t^2.
$$

代 $t=1$，后两者相同。取最低非零次数，答案是 1 和 2。若把未定边和可修改的旧边从表中独立均匀重选，两种选择成功概率也相同。这个结论只针对该取样法。

### 3.1　差距可以任意大

把右侧 $45,56$ 换成以 $4$ 为起点、第一条旧边取 3 的有限树。自 4 向外共有 $q$ 层边，首层一条。对每条非末层边，在远端接两条子边，旧色恰为父边颜色以外的另外两色。左边 $01$ 可同样换成 $p$ 层，首层旧色 2。两棵树不相交。图仍是简单次三度树，所有表都是 123。

改变首层色至少引起每层一次改变。因为若父边改为另一色，在其两个子边里必有一条原取这个色，该子边也必须改。反向，从首层开始，沿新旧两色交替的那一条向下路径互换，正好每层改一次。故 $r(1)=0,r(3)=p,r(2)=q$，其中 $p,q$ 是任意正整数。设定任意有限观察半径，把两树的深度都取得更大，再只改变树的深度，半径内的图、列表和暂定色完全相同，代价却能不同。仅看固定半径内的阻挡无法恢复这种距离。

还有一个更强的对照。忽略旧决定的偏好，只保留两条固定为 1 的锚边。把一份完整解中的 2、3 全局互换，仍然遵表并保持锚色，且把 $23=2$ 与 $23=3$ 的完整解一一对应。故在其余非锚边独立均匀重选的试验中，这两个动作的成功概率相等。取 $p=1$，让 $q$ 任意增大，就能在同一实例内看到等成功概率而相差 $q-1$ 条旧决定的两种选择。这个换名只用来比较解数，评估改动时始终与原来同一份 $H$ 比较。

### 3.2　零遗憾要和基线一起看

$K_4$ 全表 123，固定 $01=23=1$，暂定 $02=2,13=3$。对边必须同色，所以旧决定至少改一条。给 $03$ 选 2 或 3 都可只改一条，两个选择的相对遗憾均为零，绝对代价却都是 1。若固定 $01=1,23=2$，连放开全部旧决定都不能接通。这个格子不能靠相对遗憾判断有解。

## 4　不预先知道任何主干，如何线性传递

给每条边从原表选色，允许暂时相邻同色。记

$$
 C(Y)=\sum_v\left(\deg(v)-|\{Y(j):j\ni v\}|\right),\quad
 D_H(Y)=\sum_{j\in\operatorname{dom}H}[Y(j)\ne H(j)],\quad
 B=|E|+1 .
$$

$C$ 是各顶点重复用色的总次数。$C=0$ 当且仅当完整赋色正常。令 $W(Y)=BC(Y)+D_H(Y)$，则最小化 $W$ 先比较重复数，再比较旧决定的改动数。只要求各固定色在本边表内，无需预知解就能定义有限的多项式

$$
 P_c(t)=\sum_{Y\text{ 逐边遵表且满足 }A,\ Y(e)=c}t^{W(Y)} .
$$

最低非零次数 $v_c$ 是最小代价，除以 $B$ 的商和余数分别是最少重复数和达到该数时最少旧改动数。次数小于 $B$ 的部分就是 §3 所用的 $F_c(t)$。若 $v_c<B$ 则 $d_c=v_c$，否则这一格无法正常完成。若 $v_*=\min v_c\ge B$，绝对缺陷尚在，$v_c-v_*$ 只是按约定罚价计算的相对分数。此时仍有某个零差值，绝不能读成完整解。

**双端插入。** 给边排序，指定的两个锚点可以放首尾。在切口记录每个跨界顶点已使用的真色集合。填一条边时，每端若已有此色就给次数加 $B$，若违背一项旧决定再加 1。按此次新增次数平移整条计数向量，再逐项相加。每个顶点第一次见某色不收费，之后每次重复恰收一次，故总价正好是 $W$。记录相同的历史有相同的后续条件和新增费用，可以合并。平行边按独立身份处理。

令 $T_{i,c}$ 为第 $i$ 条边只取 $c$ 的上述转移，$T_i$ 为允许颜色的转移之和，固定边只保留指定颜色。左右分别算到目标边之前与之后，右向量按每个可能的入口状态计算后续代价。对中间第 $i$ 条边有

$$
 P_c(t)=\underbrace{u^\top T_1\cdots T_{i-1}}_{\text{同一个左侧}}\,
 T_{i,c}\,
 \underbrace{T_{i+1}\cdots T_m u}_{\text{同一个右侧}},
$$

$u$ 指对应的空边界状态。各步固定转移对系数向量线性，左右汇合是双线性，取最低非零次数和取最小值有非线性。把计数统一除以自由选择的表长之积即可得到相应均匀独立抽样下的代价分布。求最小值只依赖正支撑。记录一个达到最低次数的前驱即可读回见证。未证明状态数小，亦未用终点已知有解作输入。

**与证明目标的关系。** 锚色固定时要求 $\min_c v_c<B$ 才能还原某份正常染色。还要求不改任何旧决定，则要 $\min_c v_c=0$。若能自由选两个端色，只须有一格满足相应条件。本定义精确刻画一步相对损失，不能自动排除所有端色都留有缺陷。不能从“总有最小值”推出 LECC。

## 5　查新与复核

本轮联网查 arXiv 的 list edge coloring / colouring、预染延拓、最近解与约束满足、Palomar 的两种拼写及遗憾关键词，核对[静态 Lean 题面](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean)仍有占位和 [G8 在线分离源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)。未重编。部分检索超时。所查范围未发现一般静态证明或本定义可直接推出成功的外部定理，不主张新颖性。

比较 [Moustakas，v1，页 4 式 (2.4)–(2.5)](https://hexagonmath.org/pdf/2612.02177v1#page=4) 的守约值与最优偏离值，本文比较同一处境下一个锁定动作与最优动作用相同规则继续的代价。[有界树宽 CSP 的线性表述](https://arxiv.org/abs/1502.05361)只作方法背景。[平面图预染延拓](https://arxiv.org/abs/1709.04027)使用额外的列表宽度等条件，不能直接保证这里的指定色。项目[早期概率稿](LECC_PROBABILITY_REGRET.md)的切口计数在此按代价分层。[外侧修补稿](LECC_OUTSIDE_REPAIR.md)的改动数针对固定区域外边。本文另比较每个动作和行动前的共同基线。没有假定只许围绕一种指定色重染。

Python 3.11 标准库复算。代码按正序、逆序做边界递推，并与全部遵表赋色直接计算顶点重复数的方式对照。只检验正文的固定小图，未独立审查或 Lean 验收。

~~~python
from collections import Counter
from itertools import product

# E is a list of endpoint pairs. Edges have indices. A and H map indices to colours.
# A is fixed and H is revisable. All costs use B = len(E)+1.
def spectrum(E, L, A, H, order):
    B = len(E)+1
    assert set(A).isdisjoint(H) and sorted(order)==list(range(len(E)))
    # (boundary vertex, set of colours already used), integer cost -> count
    F = Counter({((),0):1})
    for k,i in enumerate(order):
        remaining = {v for j in order[k+1:] for v in E[j]}
        T = Counter()
        for (state,d),count in F.items():
            for a in ([A[i]] if i in A else L[i]):
                assert a in L[i]
                seen = dict(state)
                cost = d + int(i in H and a != H[i])
                for v in E[i]:
                    old = seen.get(v,frozenset())
                    cost += B*int(a in old)
                    seen[v] = old | {a}
                new = tuple(sorted((v,S) for v,S in seen.items() if v in remaining))
                T[new,cost] += count
        F = T
    return Counter({d:n for (s,d),n in F.items() if not s})

def direct(E,L,A,H):
    B = len(E)+1
    stars = [[i for i,e in enumerate(E) if v in e] for v in set().union(*map(set,E))]
    f = Counter()
    for y in product(*[([A[i]] if i in A else L[i]) for i in range(len(E))]):
        c = sum(len(I)-len({y[i] for i in I}) for I in stars)
        f[B*c+sum(y[i]!=a for i,a in H.items())] += 1
    return f

def test(E,A,H,i):
    L = ['123']*len(E)
    B = len(E)+1
    seq = list(range(len(E)))
    def calc(K,J):
        f = spectrum(E,L,K,J,seq)
        assert f == spectrum(E,L,K,J,seq[::-1]) == direct(E,L,K,J)
        return f
    parent = calc(A,H)
    fs = [calc({**A,i:a},H) for a in L[i]]
    assert parent == sum(fs,Counter())
    base = min(parent)
    r = [min(f)-base for f in fs]
    soft = [min(calc(A,{**H,i:a}))-base for a in L[i]]
    assert soft == [min(d,1) for d in r]
    print('base (defect,changes)',divmod(base,B),'hard gaps',r,'soft gaps',soft)
    print('proper spectra',[{d:f[d] for d in sorted(f) if d<B} for f in fs])
    return base,r,soft,fs

# Path 01,12,23,34,45,56. The leaves 17 and 48 carry fixed colour 1.
# 01=2, 45=3, 56=2 are soft. Trying 23=2 forces 45 to change, then 56.
E = '01 12 23 34 45 56 17 48'.split()
A,H = {6:'1',7:'1'},{0:'2',4:'3',5:'2'}
base,r,soft,fs = test(E,A,H,2)
assert (base,r,soft)==(0,[0,2,1],[0,1,1])
assert [{d:f[d] for d in range(9) if f[d]} for f in fs] == [
    {0:1,1:2,2:3,3:2},{2:2},{1:1,2:1}]
# K4: a proper partial colouring with opposite edges 02 and 13 disagreeing.
base,r,soft,fs = test('01 02 03 12 13 23'.split(),{0:'1',5:'1'},{1:'2',4:'3'},2)
assert base==1 and r[1:]==[0,0]
# Pinned opposite edges of K4 forced to different colours. No proper extension.
base,r,soft,fs = test('01 02 03 12 13 23'.split(),{0:'1',5:'2'},{},1)
assert base>=7 and min(r)==0 and all(min(f)>=7 for f in fs)
print('OK')
~~~
