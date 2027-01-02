# 从指定单空解到三种各受一次阻挡的颜色

2026-12-31，主对话。接续[旧稿第 7 节](LECC_ROOT_SWITCHES.md#turn)和[监督组检索](LECC_GITHUB_2026-12-31.md)。区别在于把可达性、固定外侧、异表判别和三色反例的量词放在同一条 Lean 证明链上。未证明三正则图猜想或一般 LECC。

在线检查　先固定全部静态列表和删边解，可以撤回已经放置的颜色。  
核定向检查　每一步只检测相邻实边上的当前占色，未要求整图核完美定向。  
DP 检查　同名真色在两端通用，传递的色集需要这种一致性。不能任意扭转对应。

<a id="spec"></a>
## 1　可直接使用的结论

设有限无自环多重图已有普通正常 $k$ 边染色，各边各有 $k$ 项静态表，假设全图无列表解。单空解是对 $G-e$ 的完整列表解 $c$。令 $B(e,c,x)$ 为与 $e$ 相邻且已用颜色 $x$ 的**实边集**。列表 $L_e$ 中满足 $|B(e,c,x)|=1$ 的颜色组成 $M(e,c)$。若唯一的阻挡边为 $f$，给 $e$ 用 $x$，擦掉 $f$，记为一步。允许零步。

**[Instance.exitAt](LECC_HOLE_EXIT.lean)**　如果 $e$ 在某个端点没有与它同表的另一条边，那么从任意给定的 $G-e$ 解都能经有限步到达某个 $(i,d)$，满足 $|M(i,d)|\ge3$。此处不要求图极小，不要求所有删边解存在。

**[Instance.fork 与 Instance.notRigid](LECC_HOLE_FORK.lean)**　若 $k\le3$ 且每条边都可删后染完，则有一条固定的 $e$ 及其端点 $u$，$L_e$ 在 $u$ 只出现一次，$G-e$ 有解，且对它的每份解都能走到 $|M(i,d)|=3$。特别地，按边数最少的三列表坏例不可能满足所有单空解都只有两种移动。这里只用严格少边的全长表归纳。不存在三种移动的 $k\le2$ 也被这个论证涵盖。

之所以有这样的 $e$，若所有相邻边都同表，按各表固定的双射翻译普通行就得到全解。于是有不同表的两边共点。度至多三，这两表至少有一种只出现一次。任意 $k$ 时，若某个异表点度至多三，同样可以从该点得到结论。四度点可能是两张表各出现两次，不能照搬。

<a id="proof"></a>
## 2　从空位到二列表

1. [端点用色](LECC_HOLE_RIMS.lean)。任一端点的其他已染边至多 $k-1$ 条，所以有表色在该端缺失。它必在另一端出现且只在一条边上出现，否则能补边或与正常性冲突。两端各给一种不同的可移动色。若 $|M|\le2$，则恰为二，每端的色集恰为原表少一个颜色。写 $C=L_e\setminus M(e,c)$，有 $|C|=k-2$。一步移给空边的颜色在移动后可移回。在公共端点，色集没有变化，去掉本次移动色就是两状态的 $C$，所以只要前后都满足上界，$C$ 相同。
2. [整个可达集](LECC_HOLE_ORBIT.lean)。假设从指定解出发始终至多两种移动。归纳得到所有状态的 $C$ 不变，连同当前用 $C$ 中颜色的实边集也不变。令 $T$ 是曾空过的边集。每条 $i\in T$ 都可以取到一份空 $i$ 的状态。此时其相邻的非固定边恰可提供独占色，故均在 $T$ 中。这样 $T$ 内每条边至多有两条相邻边。触及 $T$ 的外边在初始解中全用 $C$ 中颜色。这没有拼接不同起点的可达集。
3. [固定外侧](LECC_HOLE_EXIT.lean)。对 $i\in T$ 令 $D_i=L_i\setminus C$，每张表恰有两项。若 $T$ 有这个余表的解，可与初始解的外侧直接合并，矛盾。另一方面，$T$ 删去任意一条边后都有余表解，取空到该边的状态即可。
4. [pinTwo](LECC_LOCKED_PAIR.lean)。若相邻两边 $i,j\in T$ 有 $x\in D_i\setminus D_j$，先用 $x$ 染 $i$ 并删去邻表中的 $x$。余图若不能染，取极小坏集 $U$，则各位置在 $U$ 中的邻数至少为删后表长。在 $U\cup\{i\}$ 中，$U$ 的每个位置邻数恰二，且 $j\notin U$。边 $i$ 至少接触一个 $U$ 中的位置，否则删 $i$ 的旧解可用。因还接触 $j$，它在 $U\cup\{i\}$ 中的邻数恰一。于是邻数之和为奇数，与握手引理矛盾。故相邻余表相同，补回 $C$ 即得原表相同。沿移动归纳，$T$ 上全部原表相同，且初始空边两端各有同表邻边。
5. 取逆否命题得到第 1 节。旧稿还将可达图识别为同表奇圈。这里 Lean 直接验证了所需的同表结论，不把未单独形式化的圈长识别算入。

<a id="sources"></a>
## 3　Goldbach 对照与核验范围

查新包括 arXiv 两种拼写、边染色重构、临界图、Palomar 修订 4680 两种拼写与近期条目、GitHub 仓库和提交、Goel 局部限制原稿、OMA 根归约、Clear1nsight 的 OFFLINE 和 ENTRY-COMPONENTS。没有找到已核实的一般证明。

[Goldbach 目录](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/4fefaa522a0f768ce96bd3cdd9468b0a76f076f6/lean/Conjectures/ListEdgeColouring)最近一次涉及该目录的提交为 [fdb79669](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/fdb79669a423ab300b49b647704829b2013b3eac)。已按 Git 对象核对本地取得的 106 个顶层 Lean 文件与两次目录响应，重点阅读如下。未重编外部工程，未逐行复核整个目录。

| 外部源码 | 本项目取用和限制 |
|---|---|
| [OfflineParentConnector](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4fefaa522a0f768ce96bd3cdd9468b0a76f076f6/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean#L267-L272) | 单阻挡色个数划分为所有状态等于二和存在状态至少三。原总定理需两种排除。这里三色时能直接排除前一支，未把本项目的类型等价适配到外部工程。 |
| [PuncturedEndpointPalettes](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4fefaa522a0f768ce96bd3cdd9468b0a76f076f6/lean/Conjectures/ListEdgeColouring/PuncturedEndpointPalettes.lean) 与 [ActiveSlideInvariants](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4fefaa522a0f768ce96bd3cdd9468b0a76f076f6/lean/Conjectures/ListEdgeColouring/ActiveSlideInvariants.lean) | 用端点缺色、可逆移动。第 2 节在本项目规格内直接证明局部版。无需极大化支持平方和。 |
| [CubicDoublingAndDigonReduction](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4fefaa522a0f768ce96bd3cdd9468b0a76f076f6/lean/Conjectures/ListEdgeColouring/CubicDoublingAndDigonReduction.lean#L351-L392) | 要求先解连通无桥三正则、已有普通三行且平行边同表的核心。不能省略箭头的左端。 |
| [LockedReceiverLoad](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4fefaa522a0f768ce96bd3cdd9468b0a76f076f6/lean/Conjectures/ListEdgeColouring/LockedReceiverLoad.lean) 与 [ForkObstructionProfile](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4fefaa522a0f768ce96bd3cdd9468b0a76f076f6/lean/Conjectures/ListEdgeColouring/ForkObstructionProfile.lean#L436-L506) | 每个表色都有至少一条不能单独换色的阻挡边。三色分叉给三条这样的实边。局部交换失败可能由于邻表不许，或另一端占色。两者仍须分别处理。 |

本机 Lean 4.35.0，按 GeneralListEdgeColoringSpec、LECC_STAR_PORTS、LECC_LOCKED_PAIR、LECC_HOLE_RIMS、LECC_HOLE_ORBIT、LECC_HOLE_EXIT、LECC_HOLE_FORK 顺序在独立构建目录以警告作错误编译通过。所列定理的公理打印只有 propext、Classical.choice、Quot.sound 或子集。原始一般规格见 [TargetWithWitness](GeneralListEdgeColoringSpec.lean)。本段未把另一组的[逐色筛查](LECC_ENTRY_SCREEN.md)当作无条件解，未据三种可移动色推断有一种可以立刻放下。
