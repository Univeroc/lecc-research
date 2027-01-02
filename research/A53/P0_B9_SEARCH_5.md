# P0 九项与五色的查新记录

2026-12-22 · 本轮只检索、核对适用条件，未重跑旧枚举。对照 [九项归约稿](P0_B9_PALETTE.md) 中的五色分支，未在本轮可访问资料中发现一般离线 LECC 的证明或反例，也没有找到直接排除该分支的公开定理。检索结果不能证明新颖性。

## 可用于补色的条件

在线屏障　必须同时看见所有静态列表，才能按颜色支撑分量改名或挑选固定匹配。  
核定向屏障　仅在剩余图已证二分时引用二分多重图的列表定理，不向一般三正则线图外推。  
DP 屏障　同名颜色的支撑和偶圈交替都要求相邻边共享色名，任意扭转对应不适用。

| 一手资料或定理出处 | 实际条件及本题适用范围 |
|---|---|
| [Edwards 等论文作者稿](https://arxiv.org/abs/1407.4339v3)，定理 8、9、17 | 定理 8 允许次三正则多重图上的任意预染匹配，但未染边都可使用整套四种颜色。定理 9 同样采用公共调色板。哪怕项目压到四色，每边也只有三种可用。不能靠补上缺色后取得的解来保证原表可解。|
| Borodin、Kostochka、Woodall，*List edge and list total colourings of multigraphs*，JCTB 71 (1997) 184–204。按上述定理 17 和 [Harrelson 等定理 6](https://arxiv.org/abs/1709.04027) 的陈述核对 | 设删掉已固定边后的图为 $R$，剩余表 $S(e)$ 已扣掉固定邻色和端点禁色。若 $R$ 是二分多重图，且对每条余边 $uv$ 都有 $|S(uv)|\ge\max(d_R(u),d_R(v))$，可直接补完。特别适合只固定部分匹配的试验，可逐分量检查。长度一的孤立边只需一色。路径端边另一端度二时不能仅凭一色通过本条件，须另做精确传播。|
| [Harrelson、McDonald、Puleo 作者稿](https://arxiv.org/abs/1709.04027)，定理 5、7 | 相关扩张要求每张表至少有 $\Delta+t$ 种可用色且 $t$ 为正，并有平面或二分等前提。把全图可见色名总数五代入列表下界会误用定理。|
| [Goedgebeur、Östergård 作者稿](https://arxiv.org/abs/2105.01363)，定理 1、5 和[期刊版](https://doi.org/10.1016/j.disc.2022.112963) | 普通三边染色给出偶二因子。定理 5 给出有多个交换类的二分三正则图族。自单个分解换圈并不能保证遍历所有分解。|
| [Cranston、Mahmoud 作者稿](https://arxiv.org/abs/2112.07439v3)及[期刊版](https://doi.org/10.1007/s00493-023-00063-2) | 列表合法的 Kempe 交换必须逐点检查换入色。正文结论针对连通 $k$ 正则图的 $k$ 列表，另有例外条件。根边删除后的线图可以有四度顶点，三列表不足以直接使用。|
| [Fiol、Vilaltella](https://arxiv.org/abs/1308.0480)；[Goddyn、Spencer](https://arxiv.org/abs/1210.7944) | 前者的多极点状态用于普通三边染色。后者对平面三正则图控制长列表数。两者均未提供任意五色调色板、每边三选一、另带指定端点避色的通用保证。|

本项目的颜色分量改名还要求每条边表的映射为单射，并使原来共端点同色的两个位置仍同名。若保留 $x,y$，对逃逸只需要从新表解向原表提升。未找到可直接替代这一步的文献结论，仍按项目内部引理引用。

## 新近主张、来源与覆盖

- [Jafari 的预印本](https://arxiv.org/abs/2608.22895)对奇素数 $p$ 对应的 $K_{p-1},K_{2p}$ 等特殊族提出在线加强。已读作者稿的对象和计数条件，未独立审核整篇证明。
- 已查 [Palomar 000053](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json) 与 [GitHub 固定提交 Main.lean](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)。源码中的 listChromaticIndex_G8 和 paintChromaticIndex_G8 分别给出 3 和 4。未在此轮重编。登记同时引用了 [Vítková 的学位论文](https://hdl.handle.net/20.500.11956/213325)，本轮学位库返回 429，未据此扩展结论。
- arXiv 按美英精确词组 [list edge coloring conjecture](https://arxiv.org/search/?query=%22list+edge+coloring+conjecture%22&searchtype=all) 和 [list edge colouring conjecture](https://arxiv.org/search/?query=%22list+edge+colouring+conjecture%22&searchtype=all) 分别返回 6、2 条。另检索 cubic Class-1、edge choosability、list chromatic index、palette、small pot、precoloring / precolouring extension、matching、list Kempe equivalence、颜色分量合并。用原文定理和参考文献核对了二分余图判据。
- 对照 [Bonamy 作者页](https://www.labri.fr/perso/mbonamy/)、[GitHub 仓库检索](https://github.com/search?q=list-edge-coloring&type=repositories)、Crossref 期刊、会议与学位记录以及参考文献、被引元数据。会议命中多为分布式染色，与当前量词相距较远。Google Scholar 返回 403，Semantic Scholar 返回 429，OpenAlex 查询未获取有效结果，未完整遍历被引网络。原始检索响应和已读作者稿保存在本机 <local-workspace>\setup\search5。
