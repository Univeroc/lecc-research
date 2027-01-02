# P0-D1 二端口问题的定向文献检查

**检索日期** 2026-12-22  
**对象** `A53/COMPUTE.md` 中四色、每条内部边任取三色表的二端口岸。D1 要问两种指定端口禁对能否同时出现。  
**结论** 本次定向检索没有发现直接解决 D1、该完整列表模型或其 126 个有限实例的公开定理。检索结果包含若干名称相近的预染色扩张结论，但它们的调色板、图类、距离或表大小假设不符。此结论仅是本次查询范围内未找到，不是一般性的不存在文献断言。

## 查询范围与方法

使用 arXiv 的英文题名、摘要和全文索引分别查询 *coloring* 与 *colouring* 拼写，搜索词包括：

- `list edge precoloring extension`、`list edge precolouring extension`
- `edge precoloring extension`、`edge precolouring extension`
- `"list edge coloring conjecture"`、`"list edge colouring conjecture"`
- `cubic multipoles edge colouring`、`"2-poles" cubic edge coloring`

打开了下列命中条目的 arXiv 摘要。另读取项目已有的 Palomar JSON 缓存，并尝试访问其登记 API；API 端点用 curl 有一次返回 HTTP 200，但 Python 客户端返回 403，随后请求受到连接限制。检查了缓存记录给出的 GitHub 提交链接和 `Challenge.lean` 中相关声明。没有做新的 Lean 编译，也没有独立重跑 Palomar 校验或图计算。

## 相关一手来源及适用边界

| 来源 | 论文所述结果 | 与 D1 的关系 |
|---|---|---|
| [List-edge-colouring planar graphs with precoloured edges，arXiv:1709.04027](https://arxiv.org/abs/1709.04027) | 对最大度为 Δ 的简单平面图，边表大小至少为 Δ+t，并对预染子图的最大度及 t 施加条件，证明可扩张。 | D1 图是简单三正则，但表大小为 3，且目标是任意独立三列表下的指定端口可扩张性。该定理的表大小至少为 Δ+t，且 t 为正，条件不成立。 |
| [Extension from Precoloured Sets of Edges，arXiv:1407.4339](https://arxiv.org/abs/1407.4339) | 讨论普通图及多重图的 proper edge-colouring 预染色扩张，尤其是预染匹配，并联系 Vizing 界和列表边染色猜想。 | 摘要中的问题是普通调色板边染色扩张。没有得到 D1 的任意三元素列表版本或该二禁对判据。 |
| [Precoloring extension of Vizing's Theorem for multigraphs，arXiv:2204.01074](https://arxiv.org/abs/2204.01074) | 研究使用大小 Δ+μ 的固定调色板，证明距离匹配预染色扩张的改进，摘要给出的多重边情形要求 μ≥2 且距离至少 3。 | D1 使用固定四色域但每边独立删去一色后的列表，母图是简单图（μ=1），端口也不满足该距离匹配设置。 |
| [A precolouring extension of Vizing's theorem，arXiv:1611.09002](https://arxiv.org/abs/1611.09002) | 对统一的 Δ+1 色板和距离至少 9 的预染边给出扩张；另有无五圈时的距离改进。 | 非列表结果，且其距离前提不覆盖相邻端口的两端岸。 |
| [Multipoles in cubic graphs: coloring, reducibility, and irreducibility，arXiv:1308.0480](https://arxiv.org/abs/1308.0480) | 将三正则图切边所得多极点的半边状态用于研究普通三边染色、色完备和色闭合。 | 半边状态文献提供普通三色的背景，未给出四色域独立三列表下的 D1 扩张定理。 |
| [The List Edge-Coloring Conjecture for New Infinite Families，arXiv:2608.22895](https://arxiv.org/abs/2608.22895) | 证明完全图新无限族的在线列表边染色猜想，并覆盖若干删去匹配的图。 | 适用于指定完全图族，不是任意三正则二端口岸，也不裁决当前禁对命题。 |
| [Orientations of 1-Factorizations and the List Chromatic Index of Small Graphs，arXiv:1705.00484](https://arxiv.org/abs/1705.00484) | 用符号与计算研究小图列表边染色猜想，摘要称尝试覆盖至 10 个顶点并留有例外需其他方法处理。 | 属于普通列表可染性的小图研究；摘要没有给出 D1 的端口禁对分类或本轮全部实例的结果。 |

列表 Kempe 交换的一般文献 [arXiv:2112.07439](https://arxiv.org/abs/2112.07439) 对连通 k-正则图的 k-表染色论证等价类，但其结果不等同于任意三正则删边岸上的端口扩张。Dvořák 的高阶离线列表约束 [arXiv:2301.06571](https://arxiv.org/abs/2301.06571) 也不能自动推出每条线图边仅有三个可选颜色时的端口结论。两个来源均只作为可能工具的边界检查，没有把其结果套用到 D1。

## Palomar 与 GitHub 核验

项目缓存的 [Palomar 登记 JSON](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json) 描述的是 G₈ 的**在线**列表边染色反例，摘要同时说明一般离线 LECC 仍开放。缓存中对应的仓库和提交为 [truth-mines/online-list-edge-colouring-counterexample](https://github.com/truth-mines/online-list-edge-colouring-counterexample)，提交 `4e1f19395224249d74e876b935672eb8b06d6edd`。在线读取到入口文件导入 `OnlineListEdgeColouring.ChallengeDefs` 与 `OnlineListEdgeColouring.Main`。这条在线反例与离线 D1 是不同命题。

本地缓存中的 `literature/Challenge.lean` 包含 `G8_separation` 声明，声明目标为三正则、普通染色数和列表染色指数均为 3、paintability index 为 4；该文件的证明体包含 `sorry`。因此不能仅凭这份 Challenge.lean 文本独立核实该声明的证明完成状态。缓存的 Palomar 摘要另列出主体模块和验证说明，但本轮没有完整下载和重跑那些模块，也没有把这一主张当作 D1 的解答。Palomar API 的读取受 403/连接限制，原始登记的当前可达性未能稳定复现。

## 对十点检验的影响

本次文献检查未改变原任务边界。按 `A53/COMPUTE.md` 对十点三边连通简单三正则 Class-1 母图的删边同构类进行四色直接 SAT 检验，仍是适用于当前子问题的具体下一步。任何 D1 的 SAT 反例只否定这一辅助充分条件，不能据此推出 LECC 失败。若 126 项均 UNSAT，也只是该范围内的计算证据，不能替代任意规模证明。

本轮没有执行新的图搜索、SAT 求解、Lean 编译或独立证明。
