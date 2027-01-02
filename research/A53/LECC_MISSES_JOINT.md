# LECC｜利用几个人同时失败

**一般静态列表边染色猜想的反证没有完成。** 本轮真正新增的是同一张图、同一份列表、同一个匹配交换中的联合漏项判据。它把三项同时漏掉的概率放进一个三阶局部化矩阵，并给出可直接从实际匹配分布计算的精确公式。只要该判据给出正的全中概率，就能从有限支持中读出一份真正击中全部障碍的匹配。尚未证明任意极值坏表都满足这个正性条件，因而没有替代一般反证的关键步骤。

本稿还给出一个同一图表上的障碍族。两种匹配分布的一阶、二阶真实漏项概率完全相同，三阶概率不同，全中率分别为正和零。这说明把重叠或二阶相同直接当成共同失败补偿并不成立，也说明三阶数据确实包含二阶估计没有的信息。该图表有普通列表边染色，因而只是方法边界的核验，不是 LECC 反例。

## 三行检查

- **在线**　研究固定一个真色后的静态列表和实际漏项，不产生在线策略。推导前检索了 list edge colouring、list edge coloring、arXiv、Palomar 和相关源码，未查到覆盖一般有限无自环多重图与任意固定 \(k\) 的正式通解。
- **核定向**　所有新边集都直接检查为实际匹配。没有使用线图核完美定向或隐含的方向选择。
- **DP**　删去指定真色后，所有障碍、候选和补回都沿用同一张图表中的真实颜色。没有把结论推广到扭转对应。

## 1　同一张表上的真实漏项

固定 \(k\ge3\)。设 \(G\) 是有限无自环多重图，平行边带有各自身份。每条边有恰含 \(k\) 个不同真色的静态列表 \(L(e)\)，并给定一份普通正常 \(k\) 边染色。

反设存在坏表。固定一个实际出现的真色 \(a\)，置
\[
 A=\{e:a\in L(e)\},\qquad T(e)=L(e)\setminus\{a\}.
\]
令 \(\mathcal K_a\) 是删去 \(a\) 后全部按边包含极小的 \(T\) 不可染子图。对 \(K\in\mathcal K_a\) 置
\[
 P_K=E(K)\cap A.
\]
删边极小性保证 \(P_K
earnothing\)。

对任意匹配 \(M\subseteq A\)，定义实际漏项集合和漏项数
\[
 \mathcal S(M)=\{K\in\mathcal K_a:M\cap P_K=arnothing\},
 \qquad X(M)=|\mathcal S(M)|.
\]

准确的量词是
\[
 \exists M\subseteq A	ext{ 为匹配且 }X(M)=0
 \quad\Longleftrightarrow\quad
 (G,L)	ext{ 有列表边染色}. 	ag{1}
\]
若某个给定的 \(M\) 满足 \(X(M)=0\)，则 \(G-M\) 没有 \(T\)-不可染极小子图，因而可按 \(T\) 染，给 \(M\) 的边染 \(a\) 即得原表解。反向取任一原表解的 \(a\) 色类即可。不能把固定的任意 \(M\) 与原表可染性写成双向等价。

## 2　同一个交换中的实际联合失败

从一个当前匹配 \(M\subseteq A\) 出发，取任意匹配 \(Q\subseteq A\setminus M\)。被 \(Q\) 挤走的旧边为
\[
 \Gamma_M(Q)=\{f\in M:	ext{存在 }e\in Q	ext{ 与 }f	ext{ 相邻}\},
\]
并置
\[
 M_Q=(M\setminus\Gamma_M(Q))\cup Q.
\]
它仍是匹配。

当前漏项中被救回的障碍和原来命中但被新交换弄漏的障碍分别为
\[
 \mathcal G_M(Q)=
 \{K\in\mathcal S(M):Q\cap P_K
earnothing\},
\]
\[
 \mathcal L_M(Q)=
 \{K
otin\mathcal S(M):
 Q\cap P_K=arnothing,\ 
 M\cap P_K\subseteq\Gamma_M(Q)\}.
\]
逐个障碍检查得到精确恒等式
\[
 \mathcal S(M_Q)=
 igl(\mathcal S(M)\setminus\mathcal G_M(Q)igr)
 \cup\mathcal L_M(Q), 	ag{2}
\]
从而
\[
 X(M_Q)-X(M)
 =|\mathcal L_M(Q)|-|\mathcal G_M(Q)|. 	ag{3}
\]
这两个集合来自同一个 \(M\) 和同一个 \(Q\)。没有使用旧的单漏见证重加权，也没有把不同颜色的删边抽样合并。

因此，只要对每个非全中状态 \(M\) 找到一个 \(Q\) 使
\[
 |\mathcal G_M(Q)|>|\mathcal L_M(Q)|, 	ag{4}
\]
就能反复严格降低非负整数 \(X\)，最终得到 \(X=0\)。式 (4) 是逐个实际漏项的充分条件，尚未由一般极值性质推出。

## 3　三阶联合漏项判据

令 \(\mu\) 是同一张图表上产生匹配 \(M\) 的任意有限分布，或令 \(\mu\) 已经包含先取 \(M\) 再取 \(Q\) 的完整分布。令
\[
 Z_i=\mathbf 1_{F_i},\qquad X=\sum_{i=1}^m Z_i,
\]
其中 \(F_i\) 是同一份最终匹配实际漏掉第 \(i\) 个障碍的事件。

对任意实向量 \(c\in\mathbb R^m\)，逐样本有
\[
 \mathbf 1_{\{X=0\}}
 \ge (1-X)(1-c^\mathsf TZ)^2. 	ag{5}
\]
原因是 \(X=0\) 时两边同为一，\(X=1\) 时右边为零，\(X\ge2\) 时右边非正。记
\[
 b_i=\mathbb E[(X-1)Z_i]
     =\sum_{j
e i}\Pr(F_i\cap F_j),
\]
以及
\[
 H_{ii}=b_i,
 \qquad
 H_{ij}=\mathbb E[(X-1)Z_iZ_j]
       =\Pr(F_i\cap F_j)
        +\sum_{\ell
e i,j}\Pr(F_i\cap F_j\cap F_\ell)
 \quad(i
e j).
\]
于是
\[
 \Pr(X=0)
 \ge
 1-\mathbb EX+2c^\mathsf Tb-c^\mathsf THc. 	ag{6}
\]
这里所有概率都来自同一个最终匹配分布。特别是没有把两两重叠乘成独立概率。

矩阵
\[
 H=\mathbb E[(X-1)ZZ^\mathsf T]
\]
半正定，因为 \(Z=0\) 时 \(X-1\) 的负号不产生贡献，\(X\ge1\) 时系数非负。并且 \(b\) 属于 \(H\) 的像。若 \(v\in\ker H\)，则
\[
 \mathbb E[(X-1)(v^\mathsf TZ)^2]=0,
\]
进而 \(\mathbb E[(X-1)v^\mathsf TZ]=0\)，所以 \(v^\mathsf Tb=0\)。

因此三阶判据的最佳线性补偿为
\[
 oxed{\Pr(X=0)\ge
 1-\mathbb EX+b^\mathsf TH^+b}, 	ag{7}
\]
其中 \(H^+\) 是 Moore–Penrose 伪逆，最优向量可取 \(c=H^+b\)。这只是使用到三项联合漏率的有限矩阵计算，不声称它是新方法。它是有限样本上的局部化矩阵应用。Lasserre 的局部化矩阵表述给出
\[
 g^\mathsf TM_d(fy)g=\int g^2f\,d\mu,
\]
这里取有限样本和 \(f=1-X\)。

取等条件也能逐样本读出。实际概率与式 (6) 右侧之差为
\[
 \mathbb E\!\left[
 (X-1)(1-c^\mathsf TZ)^2\mathbf1_{\{X\ge2\}}
 ight]. 	ag{8}
\]
所以等号当且仅当每个正概率多漏集合 \(S\) 都满足
\[
 \sum_{i\in S}c_i=1. 	ag{9}
\]
若多漏数恒为 \(r\)，取 \(c_i=1/r\) 就得到精确全中概率。

反设原表确实坏，且分布支持的每个匹配都至少漏一项，则 \(X\ge1\) 几乎处处成立，因而还有必要条件
\[
 egin{pmatrix}
 \mathbb EX-1&b^\mathsf T\
 b&H
 \end{pmatrix}\succeq0. 	ag{10}
\]
这条矩阵条件只能在假想坏表的全失败分布上使用。若分布已经含有全中样本，左上角不必非负。

## 4　任意阶的安全证书

若 \(p\) 是一个实多项式，满足
\[
 p(0)=1,\qquad p(r)\le0\quad(r=1,2,\ldots,m),
\]
则
\[
 \Pr(X=0)\ge\mathbb E[p(X)]. 	ag{11}
\]
三阶的一个整数证书是，对任意整数 \(r\ge1\)，
\[
 p_r(x)=rac{(1-x)(x-r)(x-r-1)}{r(r+1)}.
\]
它在 \(x=0\) 等于一，在 \(x=1,r,r+1\) 等于零，其余正整数处非正。若知道漏项数只落在相邻的两个正整数和零上，式 (11) 常比线性补偿更直接。

全阶恒等式为
\[
 \mathbf1_{\{X=0\}}
 =
 \prod_{j=1}^{m}\left(1-rac Xjight)
 \quad	ext{对 }X\in\{0,1,\ldots,m\}. 	ag{12}
\]
它说明任意项数原则上可以用同一份真实联合分布精确恢复全中概率，但需要直到 \(m\) 阶的联合数据。三阶判据没有解决高阶项数的统一结构问题。

## 5　怎样从同一图表直接计算联合概率

对固定 \(M\) 和给定的条件分布 \(
u_M\)，最终匹配为 \(M_Q\)。令 \(S\) 是要同时漏掉的障碍指标集合，
\[
 P_S=igcup_{i\in S}P_i,\qquad D_S=M\cap P_S.
\]
由 \(M_Q\cap P_i=arnothing\) 的定义，
\[
 \Prigl[S\subseteq\mathcal S(M_Q)\mid Migr]
 =
 \sum_{B\subseteq D_S}(-1)^{|B|}
 \Pr_{
u_M}\!\left[
 Q\capigl((P_S\setminus M)\cup N_G(B)igr)=arnothing
 ight]. 	ag{13}
\]
这里 \(N_G(B)\) 是与 \(B\) 中旧边相邻的新候选边集，最后的概率仍是同一个 \(Q\) 分布。式 (13) 是有限容斥，适用于一项、两项和三项，也适用于任意项数。

若 \(M\) 当前已经漏掉 \(S\)，则 \(D_S=arnothing\)，式 (13) 简化为
\[
 \Prigl[S\subseteq\mathcal S(M_Q)\mid Migr]
 =
 \Pr_{
u_M}igl[Q\cap(P_S\setminus M)=arnothingigr]. 	ag{14}
\]
当 \(
u_M\) 是均匀随机边序后取局部最早匹配时，一个无歧义的精确写法是
\[
 q_U(R)=rac1{|U|!}
 \sum_{\pi\in\mathfrak S(U)}
 \mathbf1\!\left[
 \operatorname{LM}(\pi)\cap R=arnothing
 ight], 	ag{15}
\]
其中 \(\operatorname{LM}(\pi)\) 是在同一排列中早于所有相邻边的候选边集。带不同指数速率时，只需把排列概率换成相应的指数次序概率。

本稿不再使用先前曾写过的无条件“局部最早递推”。它的首事件分解在一般候选冲突图中还需要闭包假设，不能仅凭 \(N[R]\) 写成递推。式 (15) 虽然可能指数级，却对同一图、同一表和同一份抽样严格正确。

## 6　从三阶正性到实际全中匹配

对有限分布，若式 (7) 的右侧严格大于零，则存在一个样本 \(M_Q\) 使
\[
 X(M_Q)=0.
\]
由式 (1) 读回原表的列表边染色。若三阶下界只等于零，则不能把“有重叠”解释为共同失败，也不能从期望漏项数小于或等于一推出全中。只有式 (7) 的严格正性，或更高阶式 (11) 的严格正性，才给出一份实际共同击中匹配。

因此，本轮能替代原概率反证中的步骤是下列条件命题。

> 对每个按边极小的坏表、固定真色 \(a\) 和每个非全中状态 \(M\)，由当前实际漏项产生一个同一份匹配分布，使式 (7) 或式 (11) 严格为正。

这个条件若成立，既不要求初始 \(\mathbb EX<1\)，也不要求多色共享删边抽样。当前尚未从极值坏表的连通性、专用色计数或删边极小性推出它。

## 7　一个同图同表的三阶障碍族

这个例子用于检验联合概率方法的分辨率。它不是坏表，不能作为 LECC 反例。

取
\[
 t=2^d-1,\qquad B=4k,\qquad n=Bt,
\]
其中 \(d\ge2\)。在二部图中取左点 \(L_j\) 和右点 \(R_j\)，指标模 \(n\)，边为
\[
 L_jR_{j+s},\qquad s=0,1,\ldots,k-1.
\]
这是一张连通简单 \(k\)-正则二部图。所有边的列表都取为
\[
 \{a,c_1,\ldots,c_{k-1}\}.
\]
删去 \(a\) 后剩余图的边色数等于最大度数。因而极小的 \(T\)-不可染子图恰为某个点的完整 \(k\) 边星。

以偏移零的完美匹配
\[
 I=\{L_jR_j:0\le j<n\}
\]
为起点。把 \(t\) 个模块分别标成 \(\mathbb F_2^d\setminus\{0\}\)。标为 \(v\) 的模块起点为 \(b_v=4ki\)。模块缺陷把三条边
\[
 L_{b_v}R_{b_v},\quad
 L_{b_v+1}R_{b_v+1},\quad
 L_{b_v+2}R_{b_v+2}
\]
换成
\[
 L_{b_v}R_{b_v+1},\quad
 L_{b_v+1}R_{b_v+2}.
\]
不同模块间距为 \(4k\)，所以这些替换互不冲突。每个缺陷模块恰留下
\[
 L_{b_v+2},\qquad R_{b_v}
\]
两个未覆盖点，且所有未覆盖左点与未覆盖右点之间没有图边。因此所得匹配是极大的。它漏掉的两个完整星恰对应这两个空点，其他星都被匹配边击中。记这两个漏项的指标为 \(Z_{v,L}\) 和 \(Z_{v,R}\)，它们在同一模块中总是同时发生。

取均匀 \(u\in\mathbb F_2^d\)。分布甲在模块 \(v\) 产生缺陷当且仅当
\[
 u\cdot v=1.
\]
分布乙在模块 \(v\) 产生缺陷当且仅当
\[
 u\cdot v=0.
\]
两种分布都使用同一图、同一份列表和同一批模块交换，只是缺陷位的仿射取值不同。

每个单项漏率都是 \(1/2\)。不同模块的两个线性函数独立，所以任意来自不同模块的两项同时漏率是 \(1/4\)。同模块的两项同时漏率是 \(1/2\)。因此两种分布的一阶和二阶真实联合漏率完全相同。

三项信息已经不同。若 \(v,w\) 非零且不同，取第三模块 \(v+w\)。甲分布要求三个点积都为一，这不可能，因为前两个之和给出第三个点积为零。乙分布要求三个点积都为零，概率为 \(1/4\)。

漏项总数 \(X\) 在甲分布中满足
\[
 X=0\quad(u=0),\qquad X=2^d\quad(u
e0),
\]
所以
\[
 \Pr_{m 甲}(X=0)=2^{-d},\qquad \mathbb EX=2^d-1.
\]
乙分布中 \(u=0\) 时所有 \(t\) 个模块缺陷，\(u
e0\) 时有 \(2^{d-1}-1\) 个缺陷。因此
\[
 \Pr_{m 乙}(X=0)=0,\qquad \mathbb EX=2^d-1.
\]
对甲取 \(c_i=2^{-d}\)，每个正概率样本都满足 \(c^\mathsf TZ=0\) 或 \(1\)，式 (6) 取等并给出 \(2^{-d}\)。乙分布没有全中样本。这个例子说明三阶数据能区分两个同一图表上的抽样，但它没有给出极值坏表中的正性。

## 8　本轮实际缺口

首条没有依据的断言是下面这句。

> 在任意极值坏表的每个非全中状态，当前真实漏项产生的某个同一份匹配分布必使式 (7) 严格为正。

已有的删边极小性只给出每个候选边的局部阻挡，最多真色性只给出冲突支持的连通和若干容量约束。它们没有控制三项联合漏率，也没有排除每个新候选恰好对应一个被挤掉旧障碍的配平。因而不能把式 (10) 的必要条件误写成矛盾。

本轮没有证明一般 \(T_k\)，没有构造静态反例，也没有独立复核或 Lean 验收。没有重跑旧证书，没有扩展母图枚举。有限程序只检查本节显式图族、实际匹配合法性、极大性、一二阶相同、三阶分离和式 (6) 的精确值。

## 9　联网查新记录

本轮推导前查了两种拼写以及相关概率工具。

- [arXiv list edge colouring](https://arxiv.org/search/?query=%22list+edge+colouring%22+OR+%22list+edge+coloring%22&searchtype=all&order=-announced_date_first&size=50) 实际返回相关结果，但接口有过 HTTP 429，不能据此宣称穷尽检索。
- [Palomar 英式查询](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring) 与 [美式查询](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring) 查到渐近列表边染色和在线列表边染色形式化线索，没有看到本题一般静态通解。
- 公开 Lean 题面的主定理仍有 sorry。其 [R3 归约](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/wpc-list-edge-colouring-conjecture.R3.lean) 以 H1、H2 为前提，不能代替 H1、H2 的证明。
- [Lasserre, arXiv:1009.0125](https://arxiv.org/abs/1009.0125) 的式 (2.3) 给出局部化矩阵。这里仅借用有限样本的积分恒等式。
- [Adler–Karp–Ross, arXiv:2505.12243](https://arxiv.org/abs/2505.12243) 讨论有限交概率和事件发生数的界。它不提供本题的图结构正性。
- [Yang–Alajaji–Takahara, arXiv:1710.07576](https://arxiv.org/abs/1710.07576) 综述部分并集概率界。本文没有把其一般界直接当作列表边染色证明。
- [Moser–Tardos, arXiv:0903.0544](https://arxiv.org/abs/0903.0544) 的局部引理需要独立基础变量和依赖条件。本轮未证明本抽样族满足相应乘积条件。

这些检索是范围核对，不是穷尽性综述，也没有把预印本主张或作者仓库 README 当成一般 LECC 的正式证明。

## 10　可复算代码

下面程序只构造本节图族中的模块交换。它没有枚举母图，也没有声称检查一般 LECC。

~~~python
from fractions import Fraction
from itertools import combinations, product
from collections import Counter

def dot(u, v):
    return sum(x*y for x, y in zip(u, v)) % 2

def check_family(k, d):
    B = 4*k
    vectors = [v for v in product((0, 1), repeat=d) if any(v)]
    t = len(vectors)
    n = B*t
    edges = {(j, (j+s) % n) for j in range(n) for s in range(k)}
    identity = {(j, j) for j in range(n)}
    assert len(edges) == n*k

    def make(u, complement):
        bits = [dot(u, v) == (0 if complement else 1)
                for v in vectors]
        M = set(identity)
        for i, bit in enumerate(bits):
            if bit:
                b = B*i
                M -= {(b, b), (b+1, b+1), (b+2, b+2)}
                M |= {(b, b+1), (b+1, b+2)}
        assert len(M) == len({x for x, y in M}) == len({y for x, y in M})
        L = set(range(n)) - {x for x, y in M}
        R = set(range(n)) - {y for x, y in M}
        assert len(L) == len(R) == sum(bits)
        assert all(not (x in L and y in R) for x, y in edges)
        Z = {2*i+r for i, bit in enumerate(bits) if bit for r in (0, 1)}
        assert len(Z) == 2*len(L)
        return Z

    def law(complement):
        rows = [make(u, complement) for u in product((0, 1), repeat=d)]
        count = Counter(I for Z in rows
                        for r in (1, 2, 3)
                        for I in combinations(sorted(Z), r))
        p = {I: Fraction(num, 2**d) for I, num in count.items()}
        p0 = Fraction(sum(not Z for Z in rows), 2**d)
        c = Fraction(1, 2**d)
        rhs = sum((1-len(Z))*(1-c*len(Z))**2
                  for Z in rows) / 2**d
        assert rhs <= p0
        if not complement:
            assert p0 == c == rhs
        else:
            assert p0 == 0
        return rows, p, p0, rhs

    alpha = law(False)
    beta = law(True)
    for I in set(alpha[1]) | set(beta[1]):
        if len(I) <= 2:
            assert alpha[1].get(I, 0) == beta[1].get(I, 0)
    assert alpha[1].get((0, 2, 4), 0) == 0
    assert beta[1][(0, 2, 4)] == Fraction(1, 4)
    print((k, d), "E X =", sum(map(len, alpha[0])) / 2**d,
          "P0 =", alpha[2], beta[2],
          "third-order bound =", alpha[3])

for k, d in ((3, 2), (3, 3), (4, 2)):
    check_family(k, d)
print("all checks passed")
~~~

本机输出为
~~~
(3, 2) E X = 3.0 P0 = 1/4 0 third-order bound = 1/4
(3, 3) E X = 7.0 P0 = 1/8 0 third-order bound = 1/8
(4, 2) E X = 3.0 P0 = 1/4 0 third-order bound = 1/4
all checks passed
~~~
