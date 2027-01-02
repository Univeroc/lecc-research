# 用随机顺序同时击中危险结构

2026-12-27 · 沿用[跨匹配问题](LECC_KELSHI_OVERLAP.md) · 陈冯鹏宇提出尝试概率论。以下具体判据、推导与小例核对由 AI 完成，属内部自查 V1，未独立复核或经 Lean 验收，不主张首创。

**已得到的条件结论。** 最大度至多三、每边恰有三种备选色时，任选五个危险结构，只要每个都有至少六条可用指定色的边，就能用同一份匹配击中这五个结构。可以共用候选边，真色总数不限，允许平行边。§3 给出结构数不限的局部判据。要推出原表可染，必须覆盖全部危险结构，或覆盖足以代表全族的子族。

**查新。** [Kahn 2000](https://doi.org/10.1002/1098-2418%28200009%2917%3A2%3C117%3A%3AAID-RSA3%3E3.0.CO%3B2-9) 的已发表定理用随机匹配证明多重图的列表边色数与分数边色数渐近相等。本轮通过书目与摘要核实，出版商全文未打开。[Iliopoulos–Sinclair](https://arxiv.org/abs/1812.10309) 研究相应算法。[Peng–Wu 预印本原稿](https://github.com/zxcipo753/power-saving-list-goldberg-seymour-multigraphs/blob/main/main.tex) 的一般界仍有正误差。[Palomar 的 Kahn 登记](https://data.palomar-registry.org/entries/PALOMAR-2026-12-21-000100-v1.json)和[证明仓库](https://github.com/jtraverso/kahn-list-edge-colouring)涉及简单图渐近界。[随机贪心匹配项目](https://github.com/methuku-git-hub/random-greedy-matching-lean)控制未覆盖顶点数。查了 arXiv 两种拼写、随机贪心匹配、独立横截、局部引理，另查 Palomar 近期记录与相关源码，未找到一般静态解或直接解决此共同击中问题的结果。未重放外部程序。下文用首边递推直接证明概率界。

**在线检查。** 构造危险结构前须预读固定列表，不向[在线模型](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)推广。
**核定向检查。** 边的次序只供贪心选匹配，不需要预设或推出核完美定向。
**DP 检查。** 构造依赖可在全图统一删去并同时放回的同名色，任意扭转的对应关系不具备该保证。

## 1　先把随机对象选对

设 $G$ 是有限无自环多重图，$\Delta(G)\le k$，每条边的静态列表恰有 $k\ge2$ 个颜色。固定真色 $a$，记 $A=\{e:a\in L(e)\}$ 和 $T(e)=L(e)\setminus\{a\}$。在删去颜色 $a$ 后，按边包含极小的 $T$ 不可染子图称为危险结构 $K$，候选集为 $P_K=E(K)\cap A$。

若有空候选集，则该结构本来就不能按原表染。下文只讨论非空候选集，空族直接成功。相同候选集只保留一份，还可删去包含其他候选集的真超集。固定任意待击中子族 $\mathcal F$。当它代表全部结构时，找到与每个 $P_K$ 都相交的 $A$ 匹配 $M$ 就够了。因为 $G-M$ 若仍不能按 $T$ 染，必包含一个未被击中的极小结构。反过来，每份完整染色的 $a$ 色类都击中全部结构。详见[原归约 §1](LECC_KELSHI_OVERLAP.md)。

可令 $U=\bigcup_{K\in\mathcal F}P_K$，或取任何介于该并集和 $A$ 之间的边集。给 $U$ 的每条边独立抽一个 $(0,1)$ 均匀数作为优先级，越小越早。按此顺序扫描，若两个端点都空闲就收入 $M$。全族使用**同一次**扫描。

固定 $K$，简记 $P=P_K$。对 $e\in P$，令 $D_e$ 为 $U\setminus P$ 中与 $e$ 共端点的边，$d_e=|D_e|$。这里数不同的边身份。由于 $U\subseteq A$，这些外边全在 $K$ 外。考虑事件

$$
B_K=\{\text{每条 }e\in P\text{ 都有某条 }f\in D_e\text{ 比它早}\}.
$$

**漏掉 $K$ 必然发生 $B_K$。** 如果某个候选比它的全部外部邻边都早，轮到它时，要么它能入选，要么已有同一候选集的边入选。反向一般不成立，早到的外边自己也可能落选。这个替代事件只取决于局部次序，避开它足以成功。

## 2　首边递推和统一上界

$\bigcup_{e\in P}D_e$ 中一条边最多邻接 $r$ 条候选，取任意正整数上界 $r$。有

$$
\Pr(B_K)\le b_K=
\prod_{e\in P}\left(\frac{d_e}{d_e+r}\right)^{1/r}
\le 3^{-|P|/(2k-2)} \quad\text{（末项取 }r=2k-2\text{）}.
\tag{1}
$$

使用较小的实际 $r$ 也可获得更细的第一项。只要某个 $d_e=0$，该结构必被击中。

**首个不等式。** 设所有 $d_e>0$。对 $S\subseteq P$，令 $p(S)$ 为 $S$ 中每条候选都有更早外边的概率。外边一直按原来的 $P$ 界定。写 $D(S)=\bigcup_{e\in S}D_e$，$H_f(S)=\{e\in S:f\in D_e\}$。$p(\varnothing)=1$。若 $S$ 非空，考察 $S\cup D(S)$ 中最早的一条。若它是候选，事件失败。若是外边 $f$，它一次满足 $H_f(S)$ 的所有要求，剩余相对顺序仍均匀。因此

$$
p(S)=\frac{\sum_{f\in D(S)}p(S\setminus H_f(S))}{|S|+|D(S)|}.
\tag{2}
$$

置 $q_e=(d_e/(d_e+r))^{1/r}$。对非空 $S$ 用归纳假设 $p(S\setminus H_f(S))\le\prod_{e\in S\setminus H_f(S)}q_e$。对 $H=H_f(S)$，将 $1+r/d_e$ 补上 $r-|H|$ 个 $1$，由算术几何平均不等式，

$$
\prod_{e\in H}q_e^{-1}
\le 1+\sum_{e\in H}\frac1{d_e}.
$$

对 $f$ 求和，右端正好为 $|D(S)|+|S|$，因为每个 $e$ 被计入 $d_e$ 次。代回式 (2) 得 $p(S)\le\prod_{e\in S}q_e$。整个推导允许同一外边挡住多个候选。

**图上的参数。** 由极小性，$K-e$ 有一份 $T$ 染色，又无法补 $e$，所以 $e$ 在 $K$ 内至少邻接 $k-1$ 条不同的边。全图至多邻接 $2k-2$ 条，故 $d_e\le k-1$，且可取 $r=2k-2$。平行边在两端重复出现只会减少不同邻边的上界。代入即得式 (1) 的统一界。

**五个结构。** 记 $b_K$ 为任选的有效上界，也可直接取式 (2) 的精确值。若 $\sum_{K\in\mathcal F} b_K<1$，由并集界，存在一份共同匹配。$k=3$、五个 $|P_K|\ge6$ 时，成功概率至少

$$
1-5\cdot 3^{-6/4}=1-\frac5{3\sqrt3}>0.
$$

等价地，若五个结构真无共同匹配，至少一个的候选数至多五。即便每条候选至多有两个外部邻边，也不能擅自把这些候选的受阻概率直接相乘。

**怎样实际选出匹配。** 若初始概率和小于一，可以逐条确定顺序。已排好的前缀若让某条候选早于全部外部邻边，该结构的坏事件概率归零。否则删掉已有更早外部邻边的候选，只对尚未满足的要求用式 (2)。对下一条边的所有选项取平均，新的条件概率之和的平均值等于旧值，所以至少有一个选项使总和不升。始终选这样的边，排完时总和是小于一的非负整数，故为零。递推可能需要指数多个子集，且先列出全体危险结构也可能很贵。

## 3　只需计算角色相反的依赖

令 $D_K=D(P_K)$。在不同结构之间连边，当且仅当

$$
P_K\cap D_J\ne\varnothing\quad\text{或}\quad P_J\cap D_K\ne\varnothing .
$$

记邻集为 $\Gamma(K)$。单纯共用候选或单纯共用外边不会产生上述相反角色。若有 $0\le x_K<1$ 使

$$
b_K\le x_K\prod_{J\in\Gamma(K)}(1-x_J),
\tag{3}
$$

则存在共同匹配。这个条件对结构数没有上限。

**条件概率。** 对 $B_K$ 使用的变量，调大候选的数值、调小外边的数值，都只可能使 $B_K$ 更易发生。任取一批不同于 $K$ 的非邻居，令 $C$ 为它们的坏事件全部未发生。因无相反角色，沿同样方向改变这些变量只会使 $C$ 更难发生。其余变量先固定，独立坐标上相反单调的函数协方差非正。单坐标可对两个独立副本写差的乘积取期望，多坐标依次条件化，取均值保持单调性。$B_K$ 不使用固定的其余变量，再对它们平均，便有 $\Pr(B_K\mid C)\le \Pr(B_K)$，条件是 $\Pr(C)>0$。

**局部引理。** 对条件集合大小归纳，给定任何其他一批坏事件都未发生，$B_K$ 的条件概率至多 $x_K$。空集由式 (3) 即得。归纳步中，先用较小集合的界逐项相乘，得当前规避条件有正概率。再将条件拆成非邻居与邻居。只给定非邻居时分子上界为 $b_K$，再规避条件中的邻居，分母由链式法则和较小集合的归纳假设至少为这些邻居的 $\prod(1-x_J)$。式 (3) 完成归纳。最后按任意顺序相乘，得全避开的概率至少为 $\prod_K(1-x_K)>0$。

例如 $k=3$ 时，若每个 $P_K$ 至少九条边且每个结构至多有三个相反角色邻居，取 $x_K=1/4$ 即可，因 $3^{-9/4}<27/256$。也可先固定一份预选匹配，去掉已击中的结构和被预选阻挡的候选，按剩余候选重新计算。外部邻边上界仍成立，因为被删候选已不在扫描集里。

## 4　有效范围与两次核对

- **五棱柱。** 全部边给表 $\{1,2,3\}$，删去 $3$。把顶层五圈的第 $i$ 条边绕到底层，改走两条竖边和相应的底边，得到一个七圈。五个七圈均为真的极小二色不可染结构，候选互有重叠且无一条共同边。对全图的边取随机顺序，式 (2) 给每个事件概率 $2449/27300$，总和 $2449/5460<1$。这只演示指定五个结构，图中还有别的危险结构。
- **四点完全图。** 同样给表并删色。任一点的三边星是危险结构。对全部 $720$ 种次序，固定一颗星的 $B_K$ 发生 $240$ 次，而贪心匹配实际一次也未漏掉它。因为第一条边选中后，对边也必选中。四颗星的替代事件概率之和已经大于一，故并集界无法普遍过关。

**剩余缺口。** 在[原稿 §2.2](LECC_KELSHI_OVERLAP.md)的普通三边可染、总色域至多四色分支，已知的通用下界是三条候选。这里未证明有某个真色、预选或化简能让全部剩余结构同时满足式 (1) 的并集条件或式 (3)。尤其是多个小候选集互相担任外部阻挡时，仍缺保证。一般静态 LECC 未解。

以下 Python 3 标准库代码只核对两个例子，不依赖随机模拟。

~~~python
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations
from math import prod

def stats(E, P):
    # Simple graph. Edge IDs are unordered pairs.
    P = frozenset(P)
    B = {f: frozenset(e for e in P if e & f) for f in E - P}
    r = max([1] + [len(t) for t in B.values()])
    d = [sum(e in t for t in B.values()) for e in P]
    @cache
    def fail(S):
        if not S:
            return Q(1)
        hits = [t & S for t in B.values() if t & S]
        return sum((fail(S - h) for h in hits), Q(0)) / (len(S) + len(hits))
    p = fail(P)
    assert p**r <= prod(Q(x, x + r) for x in d)
    assert max(d) <= 2 and r <= 4 and p**4 <= Q(1, 3)**len(P)
    return p

E = {frozenset(e) for e in combinations(range(4), 2)}
P = {e for e in E if 0 in e}
assert stats(E, P) == Q(1, 3)
bad = missed = 0
for order in permutations(E):
    M = set()
    for i, e in enumerate(order):
        if not any(f & e for f in M):
            M.add(e)
    bad += all(any(e & f and order.index(f) < order.index(e)
                   for f in E - P) for e in P)
    missed += not (M & P)
assert (bad, missed) == (240, 0)
print('K4', bad, missed)

T = [frozenset((i, (i+1)%5)) for i in range(5)]
D = [frozenset((i+5, (i+1)%5+5)) for i in range(5)]
V = [frozenset((i, i+5)) for i in range(5)]
E = set(T + D + V)
family = [(set(T) - {T[i]}) | {D[i], V[i], V[(i+1)%5]} for i in range(5)]
assert not set.intersection(*family)
probs = [stats(E, P) for P in family]
assert len(set(probs)) == 1 and sum(probs) < 1
print('prism', probs[0], sum(probs))
~~~
