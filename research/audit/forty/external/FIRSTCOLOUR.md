# 首色匹配与 Goel 预印本的接合

2027-01-02，北京时间。对照 [firstcolour 原稿](../firstcolour/REPORT.md) §§1、8、9 及 [混合稿](../firstcolour/MIXED.md) 末段。未找到从所检预印本直接推出其条件定理或四域三表全称解的依据。以下是条件接合，不能认作对原稿横截证明的独立核验。

## 1　原文核对

本次补查 [arXiv 两种拼写及调色板、匹配](https://export.arxiv.org/api/query?search_query=%28all%3A%22list+edge+colouring%22+OR+all%3A%22list+edge+coloring%22%29+AND+%28all%3A%22four%22+OR+all%3A%22palette%22+OR+all%3A%22matching%22%29&sortBy=lastUpdatedDate&max_results=25)、[Palomar](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring) 修订 4926、Zenodo 两拼法及 GitHub 仓库。记录在 queries.jsonl 的 fcgh、fcar、fczen、fcpal。未发现新增通解。六份 TeX 的固定提交和核对见 [本组报告](REPORT.md)，以下为作者主张。

* [Goel 局部稿 7075–7085](https://github.com/david44hello/paper_list_edge_colouring_local_restrictions/blob/9b92e191a4fe2de25604d84ff75965a989ef5b2b/paper/list_edge_colouring_local_restrictions_v1.tex#L7075-L7085) 的四域推论需要每个标记接触分量的公共表交删指定缺名后非空，且每个余圈接触的未标记匹配边至多两种表。[7275–7288](https://github.com/david44hello/paper_list_edge_colouring_local_restrictions/blob/9b92e191a4fe2de25604d84ff75965a989ef5b2b/paper/list_edge_colouring_local_restrictions_v1.tex#L7275-L7288) 的 Four names 也有共同标记表和接触边条件。首色成员按删色后的极小坏子图定义，未提供这种普通行及定向。
* [重复三表稿 63–104](https://github.com/david44hello/paper_list_edge_colouring_repeated_triples/blob/9a9be5ae4dc5179470ca2bf37b1c48e6d788e30b/paper/list_edge_colouring_repeated_triples_v1.tex#L63-L104) 的三元表在每点恰两种，每个同表分量至多两种标签。四域本身允许全同星及三种不同表共点。两公共色稿的 Four colours 指 k=4 的表长分支，三表仍要相邻不同表。交叉与圈稿要求标记交叉团、可通行圈等附加限制。彩虹排列稿端口结论以 LECC 为前提。
* [支撑 v2 第 1871–1915 行](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/f4807c8dbe90a0e3296a6a9f659bbf83551acdbf/paper/list_edge_colouring_colour_supports_v2.tex#L1871-L1915) 允许初始秩和至多表长加一。其 [1429–1459 行](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/f4807c8dbe90a0e3296a6a9f659bbf83551acdbf/paper/list_edge_colouring_colour_supports_v2.tex#L1429-L1459) 的维数要求可在每一批局部检查。

在线检查　先知道全族和每张表再决定批次。  
核定向检查　只在单色二部支撑上用稳定匹配。  
DP 检查　首色全图同名，读出和删掉均依赖此点。

## 2　分批提取首色，允许已选匹配挡住一部分候选

给定有限无自环多重图，普通三边可染，三元表取自 a、1、2、3。逐表删 a 得 T。指定任意按边极小的 T 不可染子图族。每项 K 的候选为其中列 a 的边。可先删除候选集包含另一项的冗余项，同集留一。

先在一部分项上用 firstcolour 原稿或混合稿的假设取得共同命中匹配 M，限取这些项的候选。空族允许。删已被命中的项。取一批剩余项，令 H 是这批项的全部边的并，保留母图顶点认同和平行边身份。H 上只有属于这批的候选且不邻 M 的边保留 a，其余一律用 T，得短表 S。可再自主删除一些 a。

**局部充分条件。** H 每点关联边赋互异正整数秩，每边两端和不超过其 S 表长加一。若以下之一成立，就可给 M 补一份匹配命中本批。

1. S 的各颜色支撑至多一种非二部。
2. 对每个非二部支撑连通分量 i 取带固定边向的有理环流空间 $V_i$，扩零至 H。任意至少两项的索引集 J 满足 $\sum_{i\in J}\dim V_i-\dim(\sum_{i\in J}V_i)\le |J|-2$。这条用 Goel v2 的一般秩版本，依赖外稿。
3. 若没有候选被挡住，S 保留原表，则可换用上述任一能在 H 上直接给原表解的预印本条件，此时也不检查秩。

第一条的自足证明为逐二部色作稳定匹配，偏爱小秩。一岸未配点依次提议，另一岸只暂留最佳。落选边至少一端有更优配边，否则必有未被拒绝的提议。将匹配染此色，删边、删该色、按序压紧各点剩余秩。每条丢一色的边秩和至少下降一，不变量保持。最后空边秩和至少二，故至少一色可用，若只剩一种色则空边两端秩全为一，能同时染。第二条直接按上述原文从秩起步。

从 H 的一份解中取全部 a 边 N。每个 K 必有其中一条，否则限制到 K 就是 T 解。N 匹配且不接 M，因此替换 M 为其与 N 的并。**其余颜色的局部选择全部丢弃**。重复直到命中所有项。若是全族，母图删 M 后可按 T 染，否则余图的一个极小坏子图未命中，矛盾。于是全图可染。各批之间可共用非候选边，甚至可共有未选的候选。这里确实要在已有 M 下通过下一批的检查，不保证任取 M 都能继续。

**无须试选 M 的静态版本。** 预先分批，在每批中直接从 S 删去所有与此前任一可能候选相邻或相同的边上的 a。如此各批独立验收即可。两项之间若候选相同或相邻就连边，则其连通分量可分别采用 firstcolour、Goel 各条件或上面的方法。选第一批之后再动态删已命中项有时能保留更多候选。

## 3　为什么这还没有给出全称解

三正则 H 每点秩和至少六，故总和至少四倍边数。三表边秩和至多四，短一项时至多三。所以三正则并图有一条缩表边即无法通过此秩条件。一般 H 若有 s 条二表边，同一计数强制

$$
s\le 4|E(H)|-\sum_v d_H(v)(d_H(v)+1)/2=\#\{v:d_H(v)=1\text{ 或 }2\}.
$$

更强地每个子图均有该限制。故局部短表检查要靠边界缺度。

若在所有普通三边可染四域三表输入中按边数取极小坏图，固定任意 a，删冗余后再取按成员数极小的命中失败子族，则其并图必须覆盖**每条母边**。若漏一条，严格小图的原表解读出 a 匹配已命中全族。其候选冲突图亦连通，否则各分量分别可命中并可直接合并。因此分连通分量本身不能解决此极小情形。该推理只针对全类最少边坏例，不可移到固定母图的任意失败子族。

最后，一个直接的范围分离是将一个无候选分量并到任意可处理输入上。例如 K4 的边全给 123，不列 a，普通三行保证其无 T 坏块，不改变 firstcolour 条件。但三个非二部支撑共享整张 K4，AQ 原判据失效，邻表互异和每点恰两表也失效。这只说明整图上这些特定前提不是自动给出的。不能据此排除预先拆分或其他推导。

本稿只在外部来源组追加。未独立复核 firstcolour 的拓扑横截证明，未验收 Goel 全稿，无 Lean 验收。没有建立任意失败族的可分批性。
