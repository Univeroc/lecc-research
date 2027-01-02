# P0 同表区域与偏离表项｜宽度至多三的链段压缩精确证书（K = 22）

> **核心结论**：在本文严格界定的宽度至多 3 的静态三边染色链段类（原子内部顶点数 $n \in \{0,1,2,3,4\}$、左右有序端口 $p,q \in \{0,1,2,3\}$、允许平行内边与跨侧直通线、禁止自环与同侧零点线）中，按**完整带名颜色关系 + 内部连通分拆 + 直通线标记 +** $(p,q)$ 分类，全部可达状态共 **3,605** 个 $S_p \times S_q$ 规范状态（对应 **86,933** 个未商状态），其中最终计入 $K$ 的状态（无直通线、$n \ge 1$、每分量接端口、关系非空）共 **3,587** 个规范状态（**86,784** 个未商状态）。**精确最小内部顶点数的最大值为** $K = 22$（由 3 个规范状态、共 72 个未商 $(3,3)$ 连通状态达到），且已通过全表闭合、三角不等式、全未商 86,933 态独立 Dijkstra 交叉核对及独立 Python 逐边三染色核验器 100% 证实。本常数 $K = 22$ 仅针对上述链段类内的最小实现，不宣称为任意六极点三正则多重图的全局最小值。

## 一、联网检索、一手资料核对与工具选择

本轮在计算前主动检索了与本题直接相关的最新文献、形式化记录与理论方法（涵盖 `list edge coloring` / `list edge colouring` 两种拼写）：

1. **Palomar 000053 与在线 LECC 反例（Lean 4）**：检索确认条目 `PALOMAR-2026-12-06-000053` v1（Toru Tanaka，2026 年 12 月 6 日注册，标题 *Counterexample to Schauz's On-line List Edge Coloring Conjecture*，对应 `isitsolved.com/claims/3767`），给出推翻 Uwe Schauz 在线列表边染色猜想（*European J. Oper. Res.* 254 (2016) 746–754；arXiv:1509.00488）的独立 Lean 4.35.0 形式化。**访问受限说明**：`palomar-registry.org` 与 `isitsolved.com` 页面在本次静态网页抓取工具中返回访问受限提示（无法直接拉取页面正文与外链），且搜索引擎索引片段中未收录对应的公开 GitHub 仓库 URL，因此无法在本次复核其 Lean 源码原文，已在此如实写明。

2. **一般 LECC 近期 arXiv 进展**：核对两种拼写下的一手 arXiv 论文：

   * Amir Jafari（arXiv:2608.22895，2026 年 8 月，*The List Edge-Coloring Conjecture for New Infinite Families*）通过 Alon–Tarsi 多项式方法证明了两类新完全图族 $K_{p-1}$ 与 $K_{2p}$（$p$ 为奇素数）满足 LECC 乃至在线版本；

   * Luke Postle（arXiv:2007.14944，2023 年更新，*Edge-colouring graphs with local list sizes*）在局部列表规模条件下推广了 Kahn（1996）的渐近 LECC 定理；

   * 动态综述 arXiv:2606.31702（2026 年 6 月，*List-Coloring and Chromatic-Choosability - A Dynamic Survey*）梳理了 Alon–Tarsi 定向与选择性理论边界。

   * **适用性核对**：上述结果面向一般图族或大度数渐近体制，不适用于本题“不假设一般 LECC、仅用静态三边染色做极小障碍约化”的口径。

3. **三正则多极点（Cubic Multipoles）与色集（Colour Sets）**：核对 arXiv:2610.31263（2026 年 10 月，*Kempe Reachability with* $k \ge 3$ *Colors Is PSPACE-Complete*）对 Máčajová 与 Škoviera 三正则多极点框架的引用，确认端口奇偶引理（Parity Lemma）：对任意静态三边染色 $c: E \to \{0,1,2\}$，每色在端口上的出现次数 $d_0, d_1, d_2$ 均与内部顶点数 $n$ 同奇偶（$d_h \equiv n \pmod 2$）。

4. **分支分解、有限指标与突起替换（Protrusion Replacement / Finite Index）**：核对 Bodlaender, Fomin, Lokshtanov, Penninkx, Saurabh, Thilikos（arXiv:1207.0835）及 Fomin 等（arXiv:1302.6863）的突起替换与有限整数指标（FII）理论：固定边界宽度（本题截面端口数 $\le 3$）时，边界行为等价类有限，因而任意长同表链段均可用有限代表库中的最小点数真顶点代表替换，同时保持外部连通性、普通三分解、列表解与偏离表项总数 $B$。

5. **有限半群最短代表（Finite Semigroup Shortest Representatives）**：核对 Neunhoeffer（2011）及 Sampson 等（*EJPAM* 2025，*Semigroup Codes for Diagnostic Sequences*）关于有限变换半群右 Cayley 有向图求最短词代表的方法：将链段右乘相容原子建模为带权有限小范畴（对象为端口数 $0,1,2,3$，态射为链段状态），在右乘 Cayley 图上运行多源 Dijkstra 即可求出每个等价类的精确最小权（内部顶点数）代表，并以闭合性加三角不等式构成可独立检验的有限终止证书。

6. **工具选择与实际运行环境**：本地无既有 `A53/` 目录，按要求独立完成。选用 C++20（`g++ -O3`，单线程，峰值内存仅 36.78 MB）完成原子全枚举、$S_p \times S_q$ 规范多源 Dijkstra、全未商 86,933 态独立 Dijkstra 交叉检验及全 3,605 态显式多重图见证构造；选用独立编写的 Python 3 脚本完成全部 126 个右规范原子、全部 15 个分组极值见证（含全部 3 个 $K=22$ 极值图）的逐边三染色核验，以及全部 336,523 条规范转移的独立闭合与三角不等式审计。

## 二、证明前的三个屏障交代

在线 Catlin 八点图屏障：Schauz 在线列表边染色猜想已被 Lean 4.35.0 形式化反例推翻（`PALOMAR-2026-12-06-000053`），且 8 点 4 端口奇偶网络表明在线画色/选择性在静态可三边染色的三正则图上仍会失效，故不能借在线博弈路线绕过静态列表障碍。 核完美定向屏障：Bondy–Boppana–Siegel 与 Galvin 定理要求线图 $L(G)$ 存在出度 $\le \Delta-1$ 的核完美定向，但对非二部三正则图（甚至 $K_4$ 及无 $K_4$ 三正则图，见 arXiv:1508.01820），顶点星的传递定向与奇圈必然诱导出无核的有向奇圈，导致 $\Delta^+(L(G)) \le 2$ 的核完美定向不存在。 DP 扭转屏障：Bernshteyn 与 Kostochka（2017）证明任意 $d \ge 2$ 正则图满足边 DP 色数 $\chi'_{DP}(G) \ge d+1$（三正则图恒有 $\chi'_{DP}(G) \ge 4$），在单边对应匹配上施加扭转即可破坏普通三边染色的端点缺色守恒 $f_u = f_v$，因此不能把本题静态三列表问题提升为 DP 边染色来处理。

## 三、严格模型定义与关键命题证明

### 3.1 状态空间、奇偶引理与 $S_3$ 无损编码

设链段具有左有序端口 $L_0,\dots,L_{p-1}$ 与右有序端口 $R_0,\dots,R_{q-1}$（$p,q \in \{0,1,2,3\}$，$k = p+q \le 6$）。一个完整状态定义为五元组 

$$
s = (p,\, q,\, R,\, \Pi,\, W),
$$

 其中：

* $R \subseteq \{0,1,2\}^k$ 为所有可延拓为链段合法三边染色的**带名**端口色串集合（左口在前、右口在后）；

* $\Pi$ 为端口集合 $\{L_0,\dots,L_{p-1}, R_0,\dots,R_{q-1}\}$ 按内部连通分量（含直通线两端同类）诱导的等价关系，用首次出现规范串表示；

* $W \subseteq \{0,\dots,p-1\} \times \{0,\dots,q-1\}$ 为跨侧直通线的左右口配对集合（严格部分双射）。

**命题 1（**$S_3$ **轨道无损压缩与全带名合成）**：任意链段的静态三边染色关系 $R \subseteq \{0,1,2\}^k$ 满足：(1) 在颜色置换群 $S_3$ 下不变；(2) 每个元组 $c \in R$ 满足奇偶引理 $d_0(c) \equiv d_1(c) \equiv d_2(c) \equiv n \pmod 2$。因此 $R$ 与 $k$ 端口奇偶合法 $S_3$-轨道的子集一一对应：

| 总端口数 $k=p+q$ | 奇偶合法色型 | 合法带名元组数 | 合法 $S_3$-轨道数 | 
| ----- | ----- | ----- | ----- | 
| 0 | $(0,0,0)$ | 1 | 1 | 
| 1 | 无（桥不可三边染色） | 0 | 0 | 
| 2 | $(2,0,0)$ | 3 | 1 | 
| 3 | $(1,1,1)$ | 6 | 1 | 
| 4 | $(4,0,0),\,(2,2,0)$ | 21 | 4 | 
| 5 | $(3,1,1)$ | 60 | 10 | 
| 6 | $(6,0,0),\,(4,2,0),\,(2,2,2)$ | 183 | 31 | 

因此任意 $p+q \le 6$ 的完整 729 位关系 $R$ 可无损编码为至多 31 位的 `uint32_t` 位集。**关键实现约束**：在进行粘接合成 $A \circ B$（接口宽度 $r = q_A = p_B$）时，程序每次都将 $R_A$ 与 $R_B$ **完全展开回未商的带名布尔矩阵** $M_A \in \{0,1\}^{3^p \times 3^r}$ 与 $M_B \in \{0,1\}^{3^r \times 3^q}$，执行精确的布尔矩阵乘法（中间色串存在量化）后再重新映射回轨道位集并断言所有输出元组均奇偶合法。这严格避免了“直接合成色名商而丢失相对色名对应”的错误。

### 3.2 原子枚举完备性证明

对于 $n = 0$，无内部顶点且禁止同侧零点线，故仅存在 $p = q \in \{0,1,2,3\}$ 的全部 $p!$ 个直通双射（共 $1+1+2+6 = 10$ 个原子，含恒等直通线与全部端口置换）。

对于 $n \in \{1,2,3,4\}$：

1. 枚举内部顶点上的端口度数非增序列 $d_0 \ge d_1 \ge \dots \ge d_{n-1} \in \{0,1,2,3\}$，满足 $k = \sum d_v \in \{1,\dots,6\}$ 且 $3n - k$ 为偶数（允许同一点上挂 2 或 3 个端口）。因内部顶点无标号，任意合法多重图均可通过重排内部顶点使 $d$ 非增。

2. 在固定 $d$ 下，剩余内部度数 $r_v = 3 - d_v$。程序枚举所有无自环对称非负整数邻接矩阵 $A_{u,v} \in \{0,1,2,3\}$（$u < v$，允许 2 重、3 重平行内边）满足 $\sum_{v \ne u} A_{u,v} = r_u$。

3. 剔除含无端口连通分量（违反口径 1）或含单端口连通分量（桥分量，由奇偶引理恒无三边染色）的骨架；对其余骨架直接回溯枚举全部合法内部边与端口槽三边染色，跳过空关系图。

4. 枚举长度为 $k$ 的顶点序列 `vseq` 的全部相异全排列（同一顶点上的多个槽在多重图中完全对称），再枚举全部合法左右拆分 $(p', q')$（$p'+q'=k,\; p',q' \le 3$）、直通线数 $w \le \min(3-p', 3-q')$、左右直通口子集与全部 $w!$ 个直通双射。由此覆盖多重边、同点多端口、非连通构件、直通线及全部端口排列。

### 3.3 粘接丢弃规则的安全性证明

**命题 2（无自环与丢弃无端口分量/空关系不影响目标类）**：

1. **无自环**：原子中禁止自环且禁止同侧零点线。粘接 $A \circ B$ 时，所有新形成的内部边均连接 $V(A)$ 中的顶点与 $V(B)$ 中的顶点（不交副本），或将直通线延拓至另一侧的内部顶点/外部端口，因此**绝不会产生自环**，也绝不会产生同侧零点线。

2. **无端口分量的精确判别与可删性**：在 $L_A \cup M \cup R_B$ 上对 $\Pi_A \cup \Pi_B$ 取传递闭包。因直通线必连接异侧端口，不可能完全留在中间接口 $M$ 内；故传递闭包中存在完全含于 $M$ 的非空等价类，**当且仅当** $A \circ B$ 产生了含至少一个内部顶点的无端口连通分量 $H$。若某原子序列 $A_1 \circ \dots \circ A_m$ 生成的图 $G$ 含无端口分量 $H$，则 $H$ 与 $G \setminus H$ 无任何公共边；将 $H$ 的所有顶点、内部边及所占接口半边从每个 $A_i$ 中整体删除后，余下的每个 $A'_i$ 仍满足 $p'_i, q'_i \le 3$、$n'_i \le n_i \le 4$、无自环、无同侧零点线且每分量至少接一端口（因 $A_i$ 中每个分量要么全在 $H$ 内被整块删除，要么与 $H$ 完全不交）。新链段 $G' = A'_1 \circ \dots \circ A'_m$ 仍在同一链段类内，具有完全相同的边界状态 $(p, q, R, \Pi, W)$，且内部顶点数严格更小（$\vert{}V(G')\vert{} = \vert{}V(G)\vert{} - \vert{}V(H)\vert{} < \vert{}V(G)\vert{}$）。因此丢弃含无端口分量的中间态绝不丢失任何最终可达状态，也不影响最小内部顶点数。

3. **空关系**：若 $R_{A \circ B} = \emptyset$，则任意后续右乘均为空关系，丢弃不影响非空目标类。

### 3.4 左右重标号商（$S_p \times S_q$）的精确性证明

因 $n = 0$ 原子包含任意接口宽度 $p \in \{0,1,2,3\}$ 的全部 $p!$ 个零权端口置换 $P_\pi$，对任意状态 $s$ 与 $(\pi_L, \pi_R) \in S_p \times S_q$，有 $(\pi_L, \pi_R) \cdot s = P_{\pi_L} \circ s \circ P_{\pi_R}$，故同轨道状态具有完全相同的最小内部顶点数，且最终态条件（无直通线、$n \ge 1$）在 $S_p \times S_q$ 下不变。进一步，对于任意规范态 $u = \operatorname{canon}(s)$ 与任意精确原子 $b$，存在 $b$ 的左端口置换 $b'$（仍为同权精确原子）使 $\operatorname{canon}(s \circ b) = \operatorname{canon}(u \circ b')$；而对 $b'$ 再做右端口 $S_q$-规范化得到的 $a = \operatorname{canon}_R(b')$ 满足 $\operatorname{canon}(u \circ a) = \operatorname{canon}(u \circ b')$。因此仅保留**右-**$S_q$**-规范原子库**（126 个，完整保留全部左口相对排列）对规范状态做右乘，即可无损等价于全未商状态空间的全部右乘。**实验双重印证**：本文同时运行了完全不带任何 $S_p \times S_q$ 约简的全未商多源 Dijkstra（86,933 个状态、375 个精确原子），与规范表逐一比对得到 **0 差异**。

## 四、计算结果、分组统计与极值见证

### 4.1 原子计数与运行资源

| 统计项 | 数值 | 说明 | 
| ----- | ----- | ----- | 
| 原始合法原子实例总数（$n=0..4$） | **3,848** | $n=0$: 10；$n=1$: 16；$n=2$: 154；$n=3$: 244；$n=4$: 3,424 | 
| 去重后精确原子状态数（取最小 $n$） | **375** | 用于全未商 Dijkstra 独立交叉检验 | 
| 右-$S_q$-规范原子状态数（保留全部左口排列） | **126** | 按左口数：$r=0$: 3；$r=1$: 7；$r=2$: 21；$r=3$: 95 | 
| 初始规范种子状态数（$S_p \times S_q$ 商后） | **60** | 所有原子映射到规范态后的种子数 | 
| 全部可达规范状态数 / 未商状态数 | **3,605 / 86,933** | 含 18 个规范（149 个未商）带直通线或 $n=0$ 中间态 | 
| 最终计入 $K$ 的规范状态数 / 未商状态数 | **3,587 / 86,784** | 无直通线、$n \ge 1$、每分量接端口、非空关系 | 
| 最终状态最小内部顶点数最大值 $K$ | **22** | 在 $(p,q)=(3,3)$ 中由 3 个规范态（72 个未商态）达到 | 
| 规范闭合转移核验（C++ & Python 独立双检） | **335,674 合法 / 336,523 总计** | 闭合违例 0，三角不等式违例 0 | 
| 运行耗时与峰值内存 | **1.92 s（规范）/ 8.30 s（全未商）/ 36.78 MB** | Intel Xeon 2 vCPU（实际单线程）；独立 Python 全检 37.67 s | 

### 4.2 按 $(p, q)$ 分组状态数与最大最小内部顶点数

| $p$ | $q$ | 规范总态数 | 未商总态数 | 规范最终态数 | 未商最终态数 | 分组最大值 $\max d_{\text{final}}$ | 备注 | 
| ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- | 
| 0 | 0 | 1 | 1 | 0 | 0 | — | 仅空图（$n=0$），不计入 $K$ | 
| 0 | 2 | 1 | 1 | 1 | 1 | **2** | 2 点重边偶极子（$d=2$） | 
| 0 | 3 | 1 | 1 | 1 | 1 | **1** | 单三价顶点（$d=1$） | 
| 1 | 1 | 2 | 2 | 1 | 1 | **2** | 另含 1 个直通线态（$n=0$） | 
| 1 | 2 | 1 | 1 | 1 | 1 | **1** | 单三价顶点（$d=1$） | 
| 1 | 3 | 6 | 14 | 5 | 11 | **8** | 极值态为全 4 轨道连通态 `0x0f` | 
| 2 | 0 | 1 | 1 | 1 | 1 | **2** | 与 $(0,2)$ 对称 | 
| 2 | 1 | 1 | 1 | 1 | 1 | **1** | 与 $(1,2)$ 对称 | 
| 2 | 2 | 11 | 19 | 9 | 13 | **8** | 极值态为全 4 轨道连通态 `0x0f` | 
| 2 | 3 | 53 | 310 | 52 | 304 | **13** | 极值态为全 10 轨道连通态 `0x3ff` | 
| 3 | 0 | 1 | 1 | 1 | 1 | **1** | 与 $(0,3)$ 对称 | 
| 3 | 1 | 6 | 14 | 5 | 11 | **8** | 与 $(1,3)$ 对称 | 
| 3 | 2 | 53 | 310 | 52 | 304 | **13** | 与 $(2,3)$ 对称 | 
| 3 | 3 | 3,467 | 86,257 | 3,457 | 86,134 | **22** | 极值态为 3 个 29 轨道连通态（全 31 轨道态 `0x7fffffff` 仅需 $d=18$） | 
| **合计** | — | **3,605** | **86,933** | **3,587** | **86,784** | $K = 22$ | 所有 $(p,q)$ 与 $(q,p)$ 统计严格对称 | 

*(注：*$p+q=1$ *即* $(0,1),(1,0)$ *因奇偶引理无合法三边染色，状态数为 0。)*

### 4.3 最终状态按最小内部顶点数 $n$ 的分布

| 最小内部顶点数 $n$ | 规范最终态数 | 未商最终态数 | 说明 | 
| ----- | ----- | ----- | ----- | 
| 1 | 4 | 4 | $p+q=3$ 全部最终态 | 
| 2 | 9 | 22 | $p+q \in \{2,4,6\}$ | 
| 3 | 12 | 50 | $p+q=5$ | 
| 4 | 19 | 168 | 偶端口和 | 
| 5 | 14 | 84 | $p+q=5$ | 
| 6 | 35 | 522 | 偶端口和 | 
| 7 | 24 | 150 | $p+q=5$ | 
| 8 | 79 | 1,372 | $p+q=4$ 达峰值 8 | 
| 9 | 34 | 230 | $p+q=5$ | 
| 10 | 173 | 3,653 | $(3,3)$ | 
| 11 | 18 | 92 | $p+q=5$ | 
| 12 | 365 | 8,965 | $(3,3)$ | 
| 13 | 2 | 2 | $p+q=5$ 达峰值 13（$(2,3)$ 与 $(3,2)$ 各 1 态） | 
| 14 | 817 | 21,708 | $(3,3)$ | 
| 16 | 1,231 | 31,998 | $(3,3)$ 众数峰值 | 
| 18 | 665 | 15,778 | $(3,3)$（含全 31 轨道态 `state_id=3060`） | 
| 20 | 83 | 1,914 | $(3,3)$ | 
| **22** | **3** | **72** | **全局最大值** $K=22$**（3 个规范态，轨道大小** $36+18+18=72$**）** | 

### 4.4 达到 $K = 22$ 的三个规范极值见证分析

全部 3 个 $K = 22$ 极值状态均属于 $(p,q) = (3,3)$、单连通分量（`part = 000000`）、无直通线，其最短见证均为 22 点 30 条内部边（无平行边、无自环）的简单三正则六极点，且各自恰好允许 31 个奇偶合法 $S_3$-轨道中的 **29** 个（仅禁 2 个轨道）：

* **State 3596**（`rel = 0x7effdfff`，轨道大小 36）：仅禁 `010100`（`4+2+0` 型）与 `011220`（`2+2+2` 型）；

* **State 3597**（`rel = 0x7efeffff`，轨道大小 18）：仅禁 `010212`（`2+2+2` 型）与 `011220`（`2+2+2` 型）；

* **State 3598**（`rel = 0x7fbfdfff`，轨道大小 18）：仅禁 `010100`（`4+2+0` 型）与 `011110`（`4+2+0` 型）。

### 4.5 核心原始数据：`key_witnesses.tsv`（全部 15 个分组极值与 $K=22$ 显式见证）

```
tag	state_id	p	q	dist	rel_mask_hex	part	wires	orbit_size	int_edges	left_attach	right_attach	chain
PQ_MAX_0_3	4	0	3	1	1	000	-	1	-	-	0,0,0	ra4(n=1,pL=0,pR=0)
PQ_MAX_1_2	5	1	2	1	1	000	-	1	-	0	0,0	ra5(n=1,pL=0,pR=0)
PQ_MAX_2_1	6	2	1	1	1	000	-	1	-	0,0	0	ra6(n=1,pL=0,pR=0)
PQ_MAX_3_0	8	3	0	1	1	000	-	1	-	0,0,0	-	ra9(n=1,pL=0,pR=0)
PQ_MAX_0_2	10	0	2	2	1	00	-	1	0-1;0-1	-	0,1	ra13(n=2,pL=0,pR=0)
PQ_MAX_1_1	11	1	1	2	1	00	-	1	0-1;0-1	0	1	ra14(n=2,pL=0,pR=0)
PQ_MAX_2_0	14	2	0	2	1	00	-	1	0-1;0-1	0,1	-	ra17(n=2,pL=0,pR=0)
PQ_MAX_1_3	119	1	3	8	f	0000	-	1	0-2;0-3;1-2;1-3;2-4;3-6;4-6;4-7;5-6;5-7	0	7,5,1	ra66(n=4,pL=0,pR=0) -> ra93(n=4,pL=0,pR=0)
PQ_MAX_2_2	120	2	2	8	f	0000	-	1	0-2;0-3;1-2;1-3;1-5;3-4;4-6;4-7;5-6;5-7	0,2	6,7	ra69(n=4,pL=0,pR=0) -> ra70(n=4,pL=0,pR=0)
PQ_MAX_3_1	127	3	1	8	f	0000	-	1	0-2;0-3;1-2;1-3;1-5;3-4;4-6;4-7;5-6;5-7	0,2,6	7	ra93(n=4,pL=0,pR=0) -> ra76(n=4,pL=0,pR=0)
PQ_MAX_2_3	773	2	3	13	3ff	00000	-	1	0-3;0-6;1-3;1-4;2-3;2-4;2-9;4-5;5-7;5-8;6-7;6-8;7-10;9-11;9-12;10-11;10-12	1,0	11,12,8	ra7(n=1,pL=0,pR=0) -> ra93(n=4,pL=0,pR=0) -> ra117(n=4,pL=0,pR=0) -> ra110(n=4,pL=0,pR=0)
PQ_MAX_3_2	774	3	2	13	3ff	00000	-	1	0-1;0-2;1-6;2-4;2-5;3-4;3-5;4-6;5-7;6-8;7-8;7-10;8-9;9-11;9-12;10-11;10-12	0,1,3	11,12	ra31(n=2,pL=0,pR=0) -> ra108(n=4,pL=0,pR=0) -> ra59(n=3,pL=0,pR=0) -> ra70(n=4,pL=0,pR=0)
MAX_K22	3596	3	3	22	7effdfff	000000	-	36	0-1;0-2;1-6;2-4;2-5;3-4;3-5;4-7;5-9;6-7;6-10;7-8;8-11;8-12;9-11;9-13;10-11;10-15;12-13;12-16;13-14;14-17;14-18;15-17;16-17;16-20;18-20;18-21;19-20;19-21	1,0,3	19,15,21	ra31(n=2,pL=0,pR=0) -> ra108(n=4,pL=0,pR=0) -> ra31(n=2,pL=0,pR=1) -> ra114(n=4,pL=3,pR=5) -> ra31(n=2,pL=2,pR=1) -> ra114(n=4,pL=5,pR=4) -> ra93(n=4,pL=2,pR=3)
MAX_K22	3597	3	3	22	7efeffff	000000	-	18	0-1;0-2;1-6;2-4;2-5;3-4;3-5;4-7;5-9;6-7;6-10;7-8;8-11;8-12;9-11;9-13;10-11;10-15;12-13;12-16;13-14;14-17;14-18;15-17;15-20;16-17;18-20;18-21;19-20;19-21	0,1,3	16,21,19	ra31(n=2,pL=0,pR=0) -> ra108(n=4,pL=0,pR=0) -> ra31(n=2,pL=0,pR=1) -> ra114(n=4,pL=3,pR=5) -> ra31(n=2,pL=2,pR=1) -> ra114(n=4,pL=5,pR=4) -> ra96(n=4,pL=0,pR=2)
MAX_K22	3598	3	3	22	7fbfdfff	000000	-	18	0-1;0-2;1-6;2-4;2-5;3-4;3-5;4-7;5-9;6-7;6-10;7-8;8-11;8-12;9-11;9-13;10-11;10-15;12-13;12-16;13-14;14-17;14-18;15-17;15-20;16-17;16-19;18-21;19-20;20-21	0,1,3	21,19,18	ra31(n=2,pL=0,pR=0) -> ra108(n=4,pL=0,pR=0) -> ra31(n=2,pL=0,pR=1) -> ra114(n=4,pL=3,pR=5) -> ra31(n=2,pL=2,pR=1) -> ra114(n=4,pL=5,pR=4) -> ra103(n=4,pL=0,pR=1)

```

## 五、证书文件清单、校验和与一键重建命令

伴随压缩包 `P0_ports_b_strip_bundle.zip` 包含完整 126 行右规范原子表、完整 3,605 行规范状态与最短前驱表、15 行关键见证表以及两份源码，SHA-256 校验和如下：

| 文件 | 行数 | SHA-256 | 
| ----- | ----- | ----- | 
| `ports_b_strip/build_certificate.cpp` | — | `188c4dbc0027771aa22918624eaaf35004121546087b6a04f5c6d4bc0ba44bca` | 
| `ports_b_strip/verify_certificate.py` | — | `681719e3dbeb125d81f98f99172073e1d9d0f035a8d26c930b1d7e0e0dfd189f` | 
| `ports_b_strip/rcanon_atoms.tsv` | 127 | `b6de91ddf95a2a8a9e97de44b5622e6c680e8f047a2cf218238aa05f69ea9bb7` | 
| `ports_b_strip/states.tsv` | 3,606 | `2c327accde2ed4d527cd2d90493881db022eb2e42c12d7e5c461f518500b5499` | 
| `ports_b_strip/key_witnesses.tsv` | 16 | `820c7701cb138b2671ffae8c4d4a7a544e958170ce3428fa987fa7e6c9a5db4b` | 
| `P0_ports_b_strip_bundle.zip` | — | `312cc6f61c5b909c71c57fd9d1a3e857e8c9fa626d79e68d1c0f40689cc9fd46` | 

### 一键重建与独立核验命令

```
# 1. 创建证书输出目录（若直接从本文抽取两份源码，先将路径中的输出目录对齐为 ./cert）
mkdir -p artifacts/file_generation/ttl=63d/intermediate/cert

# 2. 编译并运行 C++ 生成器与全未商 Dijkstra 交叉检验（约 10 秒，峰值内存 < 40 MB）
g++ -O3 -std=c++20 build_certificate.cpp -o build_certificate
./build_certificate

# 3. 运行独立 Python 核验器（逐边三染色校验全部 126 原子、15 极值见证，并独立复核全部 336,523 条闭合与三角不等式）
python3 verify_certificate.py

```

### 实际核验输出实录

```
Atom instances by n: n=0:10 n=1:16 n=2:154 n=3:244 n=4:3424 total=3848
Canonical Dijkstra: 3605 states in 1.92364s
Canonical closure & triangle inequality VERIFIED: 335674 valid / 336523 total transitions, 0 violations.
Full UNREDUCED Dijkstra: 86933 states in 8.30069s
Unreduced vs Canonical cross-check: 0 mismatches out of 86933 states!
All 3605 canonical witnesses reconstructed (acyclic, exact vertex count)!
Peak RSS memory: 36.7812 MB

[PASS 1/4] All 126 right-S_q-canonical atoms verified edge-by-edge (0.15s).
[PASS 2/4] All 3605 canonical witness chains acyclic with exact vertex counts (0.40s).
[PASS 3/4] All 15 key witnesses (all K=22 & all (p,q) maxima) verified edge-by-edge (0.28s).
[PASS 4/4] Independent Python closure & triangle inequality VERIFIED: 335674 valid / 336523 total transitions, 0 violations (36.84s).

```

## 六、完整内嵌源码

### 6.1 生成器与全未商交叉校验源码：`build_certificate.cpp`

```
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <sys/resource.h>
#include <tuple>
#include <unordered_map>
#include <vector>

using namespace std;

static int pow3[7] = {1, 3, 9, 27, 81, 243, 729};

struct OrbitTable {
    int num_orbits;
    vector<int> tuple_to_orbit;
    vector<vector<int>> orbit_tuples;
    vector<string> orbit_canon_str;
};

static OrbitTable orbit_tables[7];

void init_orbit_tables() {
    for (int k = 0; k <= 6; ++k) {
        OrbitTable &ot = orbit_tables[k];
        ot.tuple_to_orbit.assign(pow3[k], -1);
        map<vector<int>, int> canon_to_id;
        for (int idx = 0; idx < pow3[k]; ++idx) {
            int tmp = idx;
            int cnt[3] = {0, 0, 0};
            vector<int> dig(k);
            for (int i = k - 1; i >= 0; --i) {
                dig[i] = tmp % 3;
                cnt[dig[i]]++;
                tmp /= 3;
            }
            if ((cnt[0] & 1) != (cnt[1] & 1) || (cnt[1] & 1) != (cnt[2] & 1)) {
                continue;
            }
            int mp[3] = {-1, -1, -1};
            int nxt = 0;
            vector<int> c(k);
            for (int i = 0; i < k; ++i) {
                if (mp[dig[i]] == -1) mp[dig[i]] = nxt++;
                c[i] = mp[dig[i]];
            }
            int oid;
            auto it = canon_to_id.find(c);
            if (it == canon_to_id.end()) {
                oid = (int)ot.orbit_tuples.size();
                canon_to_id[c] = oid;
                ot.orbit_tuples.push_back({});
                string s;
                for (int x : c) s.push_back('0' + x);
                ot.orbit_canon_str.push_back(s);
            } else {
                oid = it->second;
            }
            ot.tuple_to_orbit[idx] = oid;
            ot.orbit_tuples[oid].push_back(idx);
        }
        ot.num_orbits = (int)ot.orbit_tuples.size();
    }
}

struct State {
    uint8_t p, q;
    uint32_t rel_mask;
    uint32_t part_code;
    uint16_t wire_code;

    bool operator==(const State &o) const {
        return p == o.p && q == o.q && rel_mask == o.rel_mask &&
               part_code == o.part_code && wire_code == o.wire_code;
    }
    bool operator<(const State &o) const {
        if (p != o.p) return p < o.p;
        if (q != o.q) return q < o.q;
        if (rel_mask != o.rel_mask) return rel_mask < o.rel_mask;
        if (part_code != o.part_code) return part_code < o.part_code;
        return wire_code < o.wire_code;
    }
};

struct StateHash {
    size_t operator()(const State &s) const {
        uint64_t h = ((uint64_t)s.p << 60) | ((uint64_t)s.q << 56) |
                     ((uint64_t)s.wire_code << 48) | ((uint64_t)s.part_code << 31) ^
                     (uint64_t)s.rel_mask;
        h ^= h >> 33;
        h *= 0xff51afd7ed558ccdULL;
        h ^= h >> 33;
        h *= 0xc4ceb9fe1a85ec53ULL;
        h ^= h >> 33;
        return (size_t)h;
    }
};

uint32_t canonical_part(const int *raw, int k) {
    int mp[16];
    for (int i = 0; i < 16; ++i) mp[i] = -1;
    int nxt = 0;
    uint32_t code = 0;
    for (int i = 0; i < k; ++i) {
        int r = raw[i];
        if (mp[r] == -1) mp[r] = nxt++;
        code |= ((uint32_t)mp[r] << (3 * i));
    }
    return code;
}

static const int perms[4][6][3] = {
    {{0, 0, 0}},
    {{0, 0, 0}},
    {{0, 1, 0}, {1, 0, 0}},
    {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}}
};
static const int fact[4] = {1, 1, 2, 6};

State permute_state(const State &s, const int *permL, const int *permR) {
    int p = s.p, q = s.q, k = p + q;
    State res;
    res.p = s.p;
    res.q = s.q;

    int new_to_old[6];
    for (int i = 0; i < p; ++i) new_to_old[i] = permL[i];
    for (int j = 0; j < q; ++j) new_to_old[p + j] = p + permR[j];

    int invR[3] = {0, 0, 0};
    for (int j = 0; j < q; ++j) invR[permR[j]] = j;

    uint16_t wcode = 0;
    for (int i = 0; i < p; ++i) {
        int old_l = permL[i];
        int old_r = (s.wire_code >> (2 * old_l)) & 3;
        int new_r = (old_r == 3) ? 3 : invR[old_r];
        wcode |= (uint16_t)(new_r << (2 * i));
    }
    res.wire_code = wcode;

    int raw_part[6];
    for (int i = 0; i < k; ++i) {
        raw_part[i] = (s.part_code >> (3 * new_to_old[i])) & 7;
    }
    res.part_code = canonical_part(raw_part, k);

    const OrbitTable &ot = orbit_tables[k];
    uint32_t new_rel = 0;
    uint32_t mask = s.rel_mask;
    while (mask) {
        int oid = __builtin_ctz(mask);
        mask &= mask - 1;
        int tup = ot.orbit_tuples[oid][0];
        int dig[6];
        for (int i = k - 1; i >= 0; --i) {
            dig[i] = tup % 3;
            tup /= 3;
        }
        int ntup = 0;
        for (int i = 0; i < k; ++i) ntup = ntup * 3 + dig[new_to_old[i]];
        int noid = ot.tuple_to_orbit[ntup];
        new_rel |= (1u << noid);
    }
    res.rel_mask = new_rel;
    return res;
}

struct CanonResult {
    State st;
    int il, ir;
};

CanonResult canonicalize_LR_with_perm(const State &s) {
    CanonResult best{s, 0, 0};
    for (int il = 0; il < fact[s.p]; ++il) {
        for (int ir = 0; ir < fact[s.q]; ++ir) {
            if (il == 0 && ir == 0) continue;
            State cand = permute_state(s, perms[s.p][il], perms[s.q][ir]);
            if (cand < best.st) {
                best.st = cand;
                best.il = il;
                best.ir = ir;
            }
        }
    }
    return best;
}

CanonResult canonicalize_R_with_perm(const State &s) {
    CanonResult best{s, 0, 0};
    for (int ir = 1; ir < fact[s.q]; ++ir) {
        State cand = permute_state(s, perms[s.p][0], perms[s.q][ir]);
        if (cand < best.st) {
            best.st = cand;
            best.ir = ir;
        }
    }
    return best;
}

struct BoolMat {
    uint32_t row[27];
};

BoolMat state_to_mat(const State &s) {
    BoolMat m;
    memset(&m, 0, sizeof(m));
    int p = s.p, q = s.q, k = p + q;
    int pq = pow3[q];
    const OrbitTable &ot = orbit_tables[k];
    uint32_t mask = s.rel_mask;
    while (mask) {
        int oid = __builtin_ctz(mask);
        mask &= mask - 1;
        for (int tup : ot.orbit_tuples[oid]) {
            int cL = tup / pq;
            int cR = tup % pq;
            m.row[cL] |= (1u << cR);
        }
    }
    return m;
}

bool compose_states(const State &A, const BoolMat &mA,
                    const State &B, const BoolMat &mB, State &out) {
    int p = A.p, r = A.q, q = B.q;
    int total = p + r + q;
    int parent[9];
    for (int i = 0; i < total; ++i) parent[i] = i;
    auto find_root = [&](int x) {
        while (parent[x] != x) {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        return x;
    };
    auto unite = [&](int a, int b) {
        a = find_root(a);
        b = find_root(b);
        if (a != b) parent[a] = b;
    };

    int first_in_block[8];
    for (int i = 0; i < 8; ++i) first_in_block[i] = -1;
    for (int i = 0; i < p + r; ++i) {
        int blk = (A.part_code >> (3 * i)) & 7;
        if (first_in_block[blk] == -1) first_in_block[blk] = i;
        else unite(first_in_block[blk], i);
    }

    for (int i = 0; i < 8; ++i) first_in_block[i] = -1;
    for (int i = 0; i < r + q; ++i) {
        int blk = (B.part_code >> (3 * i)) & 7;
        if (first_in_block[blk] == -1) first_in_block[blk] = p + i;
        else unite(first_in_block[blk], p + i);
    }

    bool has_ext[9] = {false};
    for (int i = 0; i < p; ++i) has_ext[find_root(i)] = true;
    for (int j = 0; j < q; ++j) has_ext[find_root(p + r + j)] = true;
    for (int m = 0; m < r; ++m) {
        if (!has_ext[find_root(p + m)]) return false;
    }

    int np = pow3[p], nq = pow3[q];
    uint32_t prod[27];
    bool any = false;
    for (int cL = 0; cL < np; ++cL) {
        uint32_t acc = 0;
        uint32_t rowA = mA.row[cL];
        while (rowA) {
            int cM = __builtin_ctz(rowA);
            rowA &= rowA - 1;
            acc |= mB.row[cM];
        }
        prod[cL] = acc;
        if (acc) any = true;
    }
    if (!any) return false;

    int k = p + q;
    const OrbitTable &ot = orbit_tables[k];
    uint32_t rel_mask = 0;
    for (int cL = 0; cL < np; ++cL) {
        uint32_t mask = prod[cL];
        while (mask) {
            int cR = __builtin_ctz(mask);
            mask &= mask - 1;
            int tup = cL * nq + cR;
            int oid = ot.tuple_to_orbit[tup];
            if (oid < 0) {
                cerr << "ERROR: non-parity tuple!\n";
                exit(1);
            }
            rel_mask |= (1u << oid);
        }
    }

    int raw_part[6];
    for (int i = 0; i < p; ++i) raw_part[i] = find_root(i);
    for (int j = 0; j < q; ++j) raw_part[p + j] = find_root(p + r + j);

    uint16_t wcode = 0;
    for (int i = 0; i < p; ++i) {
        int m = (A.wire_code >> (2 * i)) & 3;
        int rb = 3;
        if (m < 3) rb = (B.wire_code >> (2 * m)) & 3;
        wcode |= (uint16_t)(rb << (2 * i));
    }

    out.p = (uint8_t)p;
    out.q = (uint8_t)q;
    out.rel_mask = rel_mask;
    out.part_code = canonical_part(raw_part, k);
    out.wire_code = wcode;
    return true;
}

struct StripGraph {
    int n;
    int p, q;
    vector<pair<int, int>> int_edges;
    vector<int> left_attach;
    vector<int> right_attach;
    vector<pair<int, int>> wires;
    State state;
};

StripGraph permute_graph(const StripGraph &g, const int *permL, const int *permR) {
    StripGraph res;
    res.n = g.n;
    res.p = g.p;
    res.q = g.q;
    res.int_edges = g.int_edges;
    res.left_attach.resize(g.p);
    res.right_attach.resize(g.q);
    for (int i = 0; i < g.p; ++i) res.left_attach[i] = g.left_attach[permL[i]];
    for (int j = 0; j < g.q; ++j) res.right_attach[j] = g.right_attach[permR[j]];

    int invL[3] = {0, 0, 0}, invR[3] = {0, 0, 0};
    for (int i = 0; i < g.p; ++i) invL[permL[i]] = i;
    for (int j = 0; j < g.q; ++j) invR[permR[j]] = j;
    for (auto [l, r] : g.wires) {
        res.wires.push_back({invL[l], invR[r]});
    }
    sort(res.wires.begin(), res.wires.end());
    res.state = permute_state(g.state, permL, permR);
    return res;
}

StripGraph glue_graphs(const StripGraph &A, const StripGraph &B) {
    StripGraph res;
    int offset = A.n;
    res.n = A.n + B.n;
    res.p = A.p;
    res.q = B.q;
    res.int_edges = A.int_edges;
    for (auto [u, v] : B.int_edges) {
        res.int_edges.push_back({u + offset, v + offset});
    }
    res.left_attach = A.left_attach;
    res.right_attach.resize(B.q);
    for (int j = 0; j < B.q; ++j) {
        res.right_attach[j] = (B.right_attach[j] == -1) ? -1 : (B.right_attach[j] + offset);
    }

    int a_l_to_r[3] = {-1, -1, -1}, a_r_to_l[3] = {-1, -1, -1};
    for (auto [l, r] : A.wires) { a_l_to_r[l] = r; a_r_to_l[r] = l; }
    int b_l_to_r[3] = {-1, -1, -1}, b_r_to_l[3] = {-1, -1, -1};
    for (auto [l, r] : B.wires) { b_l_to_r[l] = r; b_r_to_l[r] = l; }

    int r = A.q;
    for (int m = 0; m < r; ++m) {
        int va = A.right_attach[m];
        int vb = (B.left_attach[m] == -1) ? -1 : (B.left_attach[m] + offset);
        if (va != -1 && vb != -1) {
            res.int_edges.push_back({min(va, vb), max(va, vb)});
        } else if (va == -1 && vb != -1) {
            int lp = a_r_to_l[m];
            res.left_attach[lp] = vb;
        } else if (va != -1 && vb == -1) {
            int rp = b_l_to_r[m];
            res.right_attach[rp] = va;
        } else {
            int lp = a_r_to_l[m];
            int rp = b_l_to_r[m];
            res.wires.push_back({lp, rp});
        }
    }
    sort(res.wires.begin(), res.wires.end());
    sort(res.int_edges.begin(), res.int_edges.end());
    res.state = {(uint8_t)res.p, (uint8_t)res.q, 0, 0, 0};
    return res;
}

void generate_atoms(vector<StripGraph> &all_atoms, array<int, 5> &count_by_n) {
    count_by_n = {0, 0, 0, 0, 0};
    for (int p = 0; p <= 3; ++p) {
        for (int ip = 0; ip < fact[p]; ++ip) {
            StripGraph ag;
            ag.n = 0; ag.p = p; ag.q = p;
            ag.left_attach.assign(p, -1);
            ag.right_attach.assign(p, -1);
            uint16_t wcode = 0;
            int raw_part[6];
            for (int i = 0; i < p; ++i) {
                int j = perms[p][ip][i];
                ag.wires.push_back({i, j});
                wcode |= (uint16_t)(j << (2 * i));
                raw_part[i] = i;
                raw_part[p + j] = i;
            }
            int k = 2 * p;
            const OrbitTable &ot = orbit_tables[k];
            uint32_t rel_mask = 0;
            int ncomb = pow3[p];
            for (int c = 0; c < ncomb; ++c) {
                int dig[6] = {0};
                int tmp = c;
                for (int i = p - 1; i >= 0; --i) {
                    int col = tmp % 3; tmp /= 3;
                    dig[i] = col;
                    dig[p + perms[p][ip][i]] = col;
                }
                int tup = 0;
                for (int i = 0; i < k; ++i) tup = tup * 3 + dig[i];
                rel_mask |= (1u << ot.tuple_to_orbit[tup]);
            }
            ag.state = {(uint8_t)p, (uint8_t)p, rel_mask, canonical_part(raw_part, k), wcode};
            all_atoms.push_back(std::move(ag));
            count_by_n[0]++;
        }
    }

    for (int n = 1; n <= 4; ++n) {
        int d[4] = {0};
        auto enum_d = [&](auto &self, int idx, int max_d, int sum_d) -> void {
            if (idx == n) {
                int k = sum_d;
                if (k == 0 || k > 6 || ((3 * n - k) & 1)) return;
                int rdeg[4];
                for (int v = 0; v < n; ++v) rdeg[v] = 3 - d[v];

                int pairs[6][2];
                int npairs = 0;
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        pairs[npairs][0] = u; pairs[npairs][1] = v; npairs++;
                    }
                int A[6] = {0}, cur_deg[4] = {0};

                auto enum_adj = [&](auto &selfA, int pidx) -> void {
                    if (pidx == npairs) {
                        for (int v = 0; v < n; ++v)
                            if (cur_deg[v] != rdeg[v]) return;

                        int comp[4];
                        for (int v = 0; v < n; ++v) comp[v] = v;
                        auto froot = [&](int x) { while (comp[x] != x) x = comp[x]; return x; };
                        vector<pair<int, int>> edges;
                        for (int e = 0; e < npairs; ++e) {
                            for (int c = 0; c < A[e]; ++c) edges.push_back({pairs[e][0], pairs[e][1]});
                            if (A[e] > 0) {
                                int ru = froot(pairs[e][0]), rv = froot(pairs[e][1]);
                                if (ru != rv) comp[ru] = rv;
                            }
                        }
                        int comp_ports[4] = {0};
                        for (int v = 0; v < n; ++v) comp_ports[froot(v)] += d[v];
                        for (int v = 0; v < n; ++v) {
                            if (comp_ports[froot(v)] == 0) return;
                            if (comp_ports[froot(v)] == 1) return;
                        }

                        int slot_v[6], si = 0;
                        for (int v = 0; v < n; ++v)
                            for (int c = 0; c < d[v]; ++c) slot_v[si++] = v;

                        int m = (int)edges.size();
                        int used_mask[4] = {0}, slot_col[6] = {0};
                        vector<array<int, 6>> colorings;

                        auto bt_edges = [&](auto &selfE, int ei) -> void {
                            if (ei == m) {
                                auto bt_slots = [&](auto &selfS, int sj) -> void {
                                    if (sj == k) {
                                        array<int, 6> arr = {0, 0, 0, 0, 0, 0};
                                        for (int t = 0; t < k; ++t) arr[t] = slot_col[t];
                                        colorings.push_back(arr);
                                        return;
                                    }
                                    int v = slot_v[sj];
                                    for (int col = 0; col < 3; ++col) {
                                        if (!(used_mask[v] & (1 << col))) {
                                            used_mask[v] |= (1 << col);
                                            slot_col[sj] = col;
                                            selfS(selfS, sj + 1);
                                            used_mask[v] ^= (1 << col);
                                        }
                                    }
                                };
                                bt_slots(bt_slots, 0);
                                return;
                            }
                            int u = edges[ei].first, v = edges[ei].second;
                            for (int col = 0; col < 3; ++col) {
                                if (!(used_mask[u] & (1 << col)) && !(used_mask[v] & (1 << col))) {
                                    used_mask[u] |= (1 << col); used_mask[v] |= (1 << col);
                                    selfE(selfE, ei + 1);
                                    used_mask[u] ^= (1 << col); used_mask[v] ^= (1 << col);
                                }
                            }
                        };
                        bt_edges(bt_edges, 0);
                        if (colorings.empty()) return;

                        vector<int> vseq(slot_v, slot_v + k);
                        sort(vseq.begin(), vseq.end());
                        do {
                            int pos_to_slot[6], v_occ[4] = {0}, v_first_slot[4] = {0};
                            int cur = 0;
                            for (int v = 0; v < n; ++v) { v_first_slot[v] = cur; cur += d[v]; }
                            for (int t = 0; t < k; ++t) {
                                int v = vseq[t];
                                pos_to_slot[t] = v_first_slot[v] + v_occ[v]++;
                            }
                            for (int p_int = max(0, k - 3); p_int <= min(3, k); ++p_int) {
                                int q_int = k - p_int;
                                int max_w = min(3 - p_int, 3 - q_int);
                                for (int w = 0; w <= max_w; ++w) {
                                    int p = p_int + w, q = q_int + w;
                                    for (int lmask = 0; lmask < (1 << p); ++lmask) {
                                        if (__builtin_popcount(lmask) != w) continue;
                                        for (int rmask = 0; rmask < (1 << q); ++rmask) {
                                            if (__builtin_popcount(rmask) != w) continue;
                                            int lw[3], rw[3], li[3], ri[3];
                                            int lwc = 0, rwc = 0, lic = 0, ric = 0;
                                            for (int i = 0; i < p; ++i) {
                                                if (lmask & (1 << i)) lw[lwc++] = i; else li[lic++] = i;
                                            }
                                            for (int j = 0; j < q; ++j) {
                                                if (rmask & (1 << j)) rw[rwc++] = j; else ri[ric++] = j;
                                            }
                                            for (int iw = 0; iw < fact[w]; ++iw) {
                                                StripGraph ag;
                                                ag.n = n; ag.p = p; ag.q = q;
                                                ag.int_edges = edges;
                                                ag.left_attach.assign(p, -1);
                                                ag.right_attach.assign(q, -1);
                                                uint16_t wcode = 0;
                                                for (int i = 0; i < p; ++i) wcode |= (3u << (2 * i));
                                                int raw_part[6];
                                                for (int a = 0; a < p_int; ++a) {
                                                    int lp = li[a], v = vseq[a];
                                                    ag.left_attach[lp] = v;
                                                    raw_part[lp] = froot(v);
                                                }
                                                for (int b = 0; b < q_int; ++b) {
                                                    int rp = ri[b], v = vseq[p_int + b];
                                                    ag.right_attach[rp] = v;
                                                    raw_part[p + rp] = froot(v);
                                                }
                                                for (int a = 0; a < w; ++a) {
                                                    int lp = lw[a], rp = rw[perms[w][iw][a]];
                                                    ag.wires.push_back({lp, rp});
                                                    wcode &= ~(3u << (2 * lp));
                                                    wcode |= (uint16_t)(rp << (2 * lp));
                                                    raw_part[lp] = 4 + a;
                                                    raw_part[p + rp] = 4 + a;
                                                }
                                                int tot_k = p + q;
                                                const OrbitTable &ot = orbit_tables[tot_k];
                                                uint32_t rel_mask = 0;
                                                int nwc = pow3[w];
                                                for (const auto &col : colorings) {
                                                    int dig[6];
                                                    for (int a = 0; a < p_int; ++a) dig[li[a]] = col[pos_to_slot[a]];
                                                    for (int b = 0; b < q_int; ++b) dig[p + ri[b]] = col[pos_to_slot[p_int + b]];
                                                    for (int wc = 0; wc < nwc; ++wc) {
                                                        int tmp = wc;
                                                        for (int a = 0; a < w; ++a) {
                                                            int cval = tmp % 3; tmp /= 3;
                                                            dig[lw[a]] = cval;
                                                            dig[p + rw[perms[w][iw][a]]] = cval;
                                                        }
                                                        int tup = 0;
                                                        for (int t = 0; t < tot_k; ++t) tup = tup * 3 + dig[t];
                                                        rel_mask |= (1u << ot.tuple_to_orbit[tup]);
                                                    }
                                                }
                                                ag.state = {(uint8_t)p, (uint8_t)q, rel_mask, canonical_part(raw_part, tot_k), wcode};
                                                all_atoms.push_back(std::move(ag));
                                                count_by_n[n]++;
                                            }
                                        }
                                    }
                                }
                            }
                        } while (next_permutation(vseq.begin(), vseq.end()));
                        return;
                    }
                    int u = pairs[pidx][0], v = pairs[pidx][1];
                    int max_add = min(rdeg[u] - cur_deg[u], rdeg[v] - cur_deg[v]);
                    for (int add = 0; add <= max_add; ++add) {
                        A[pidx] = add; cur_deg[u] += add; cur_deg[v] += add;
                        selfA(selfA, pidx + 1);
                        cur_deg[u] -= add; cur_deg[v] -= add;
                    }
                };
                enum_adj(enum_adj, 0);
                return;
            }
            for (int dv = max_d; dv >= 0; --dv) {
                d[idx] = dv;
                self(self, idx + 1, dv, sum_d + dv);
            }
        };
        enum_d(enum_d, 0, 3, 0);
    }
}

bool has_any_wire(const State &s) {
    for (int i = 0; i < s.p; ++i)
        if (((s.wire_code >> (2 * i)) & 3) < 3) return true;
    return false;
}

int orbit_size_LR(const State &s) {
    set<State> orb;
    for (int il = 0; il < fact[s.p]; ++il)
        for (int ir = 0; ir < fact[s.q]; ++ir)
            orb.insert(permute_state(s, perms[s.p][il], perms[s.q][ir]));
    return (int)orb.size();
}

string part_str(const State &s) {
    string res;
    for (int i = 0; i < s.p + s.q; ++i) {
        res.push_back('0' + ((s.part_code >> (3 * i)) & 7));
    }
    return res;
}

string wire_str(const State &s) {
    string res;
    for (int i = 0; i < s.p; ++i) {
        int r = (s.wire_code >> (2 * i)) & 3;
        if (r < 3) {
            if (!res.empty()) res += ",";
            res += "L" + to_string(i) + "-R" + to_string(r);
        }
    }
    return res.empty() ? "-" : res;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    init_orbit_tables();

    vector<StripGraph> all_atoms;
    array<int, 5> count_by_n;
    generate_atoms(all_atoms, count_by_n);
    auto t1 = chrono::steady_clock::now();

    cout << "Atom instances by n: ";
    for (int n = 0; n <= 4; ++n) cout << "n=" << n << ":" << count_by_n[n] << " ";
    cout << "total=" << all_atoms.size() << "\n";

    unordered_map<State, int, StateHash> exact_atom_idx;
    for (int i = 0; i < (int)all_atoms.size(); ++i) {
        const State &st = all_atoms[i].state;
        auto it = exact_atom_idx.find(st);
        if (it == exact_atom_idx.end() || all_atoms[i].n < all_atoms[it->second].n) {
            exact_atom_idx[st] = i;
        }
    }

    unordered_map<State, StripGraph, StateHash> rcanon_atoms_map;
    for (auto &[st, idx] : exact_atom_idx) {
        const StripGraph &ag = all_atoms[idx];
        CanonResult cr = canonicalize_R_with_perm(st);
        auto it = rcanon_atoms_map.find(cr.st);
        if (it == rcanon_atoms_map.end() || ag.n < it->second.n) {
            rcanon_atoms_map[cr.st] = permute_graph(ag, perms[ag.p][0], perms[ag.q][cr.ir]);
        }
    }

    vector<StripGraph> rcanon_atoms;
    for (auto &[st, sg] : rcanon_atoms_map) rcanon_atoms.push_back(sg);
    sort(rcanon_atoms.begin(), rcanon_atoms.end(), [](const StripGraph &a, const StripGraph &b) {
        if (a.n != b.n) return a.n < b.n;
        return a.state < b.state;
    });

    struct RightAtom {
        int id;
        State st;
        BoolMat mat;
        int n;
    };
    vector<RightAtom> right_atoms_by_r[4];
    for (int i = 0; i < (int)rcanon_atoms.size(); ++i) {
        RightAtom ra{i, rcanon_atoms[i].state, state_to_mat(rcanon_atoms[i].state), rcanon_atoms[i].n};
        right_atoms_by_r[ra.st.p].push_back(ra);
    }

    unordered_map<State, int, StateHash> state_to_id;
    vector<State> id_to_state;
    vector<int> dist;
    vector<int> prev_state;
    vector<int> prev_ra;
    vector<int> prev_il, prev_ir;

    using PQItem = pair<int, int>;
    priority_queue<PQItem, vector<PQItem>, greater<PQItem>> pq;

    for (int i = 0; i < (int)rcanon_atoms.size(); ++i) {
        const StripGraph &ag = rcanon_atoms[i];
        CanonResult cr = canonicalize_LR_with_perm(ag.state);
        auto it = state_to_id.find(cr.st);
        if (it == state_to_id.end()) {
            int id = (int)id_to_state.size();
            state_to_id[cr.st] = id;
            id_to_state.push_back(cr.st);
            dist.push_back(ag.n);
            prev_state.push_back(-1);
            prev_ra.push_back(i);
            prev_il.push_back(cr.il);
            prev_ir.push_back(cr.ir);
            pq.push({ag.n, id});
        } else if (ag.n < dist[it->second]) {
            int id = it->second;
            dist[id] = ag.n;
            prev_state[id] = -1;
            prev_ra[id] = i;
            prev_il[id] = cr.il;
            prev_ir[id] = cr.ir;
            pq.push({ag.n, id});
        }
    }

    while (!pq.empty()) {
        auto [d, uid] = pq.top();
        pq.pop();
        if (d != dist[uid]) continue;
        State u = id_to_state[uid];
        BoolMat mU = state_to_mat(u);
        for (const auto &ra : right_atoms_by_r[u.q]) {
            State nxt;
            if (!compose_states(u, mU, ra.st, ra.mat, nxt)) continue;
            CanonResult cr = canonicalize_LR_with_perm(nxt);
            int nd = d + ra.n;
            auto it = state_to_id.find(cr.st);
            if (it == state_to_id.end()) {
                int vid = (int)id_to_state.size();
                state_to_id[cr.st] = vid;
                id_to_state.push_back(cr.st);
                dist.push_back(nd);
                prev_state.push_back(uid);
                prev_ra.push_back(ra.id);
                prev_il.push_back(cr.il);
                prev_ir.push_back(cr.ir);
                pq.push({nd, vid});
            } else if (nd < dist[it->second]) {
                int vid = it->second;
                dist[vid] = nd;
                prev_state[vid] = uid;
                prev_ra[vid] = ra.id;
                prev_il[vid] = cr.il;
                prev_ir[vid] = cr.ir;
                pq.push({nd, vid});
            }
        }
    }
    auto t2 = chrono::steady_clock::now();
    cout << "Canonical Dijkstra: " << id_to_state.size() << " states in "
         << chrono::duration<double>(t2 - t1).count() << "s\n";

    size_t valid_trans = 0, total_trans = 0;
    for (int uid = 0; uid < (int)id_to_state.size(); ++uid) {
        State u = id_to_state[uid];
        BoolMat mU = state_to_mat(u);
        for (const auto &ra : right_atoms_by_r[u.q]) {
            total_trans++;
            State nxt;
            if (!compose_states(u, mU, ra.st, ra.mat, nxt)) continue;
            valid_trans++;
            CanonResult cr = canonicalize_LR_with_perm(nxt);
            auto it = state_to_id.find(cr.st);
            if (it == state_to_id.end()) {
                cerr << "CLOSURE FAILURE!\n";
                return 1;
            }
            if (dist[it->second] > dist[uid] + ra.n) {
                cerr << "TRIANGLE INEQUALITY FAILURE!\n";
                return 1;
            }
        }
    }
    cout << "Canonical closure & triangle inequality VERIFIED: " << valid_trans
         << " valid / " << total_trans << " total transitions, 0 violations.\n";

    auto t3 = chrono::steady_clock::now();
    struct ExactAtom {
        State st;
        BoolMat mat;
        int n;
    };
    vector<ExactAtom> exact_atoms_by_r[4];
    for (auto &[st, idx] : exact_atom_idx) {
        exact_atoms_by_r[st.p].push_back({st, state_to_mat(st), all_atoms[idx].n});
    }
    unordered_map<State, int, StateHash> u_state_to_id;
    vector<State> u_id_to_state;
    vector<int> u_dist;
    priority_queue<PQItem, vector<PQItem>, greater<PQItem>> upq;
    for (auto &[st, idx] : exact_atom_idx) {
        int id = (int)u_id_to_state.size();
        u_state_to_id[st] = id;
        u_id_to_state.push_back(st);
        u_dist.push_back(all_atoms[idx].n);
        upq.push({all_atoms[idx].n, id});
    }
    while (!upq.empty()) {
        auto [d, uid] = upq.top();
        upq.pop();
        if (d != u_dist[uid]) continue;
        State u = u_id_to_state[uid];
        BoolMat mU = state_to_mat(u);
        for (const auto &ea : exact_atoms_by_r[u.q]) {
            State nxt;
            if (!compose_states(u, mU, ea.st, ea.mat, nxt)) continue;
            int nd = d + ea.n;
            auto it = u_state_to_id.find(nxt);
            if (it == u_state_to_id.end()) {
                int vid = (int)u_id_to_state.size();
                u_state_to_id[nxt] = vid;
                u_id_to_state.push_back(nxt);
                u_dist.push_back(nd);
                upq.push({nd, vid});
            } else if (nd < u_dist[it->second]) {
                u_dist[it->second] = nd;
                upq.push({nd, it->second});
            }
        }
    }
    auto t4 = chrono::steady_clock::now();
    cout << "Full UNREDUCED Dijkstra: " << u_id_to_state.size() << " states in "
         << chrono::duration<double>(t4 - t3).count() << "s\n";

    int mismatch = 0;
    for (int i = 0; i < (int)u_id_to_state.size(); ++i) {
        CanonResult cr = canonicalize_LR_with_perm(u_id_to_state[i]);
        auto it = state_to_id.find(cr.st);
        if (it == state_to_id.end() || dist[it->second] != u_dist[i]) {
            mismatch++;
        }
    }
    cout << "Unreduced vs Canonical cross-check: " << mismatch << " mismatches out of "
         << u_id_to_state.size() << " states!\n";
    if (mismatch > 0) return 1;

    vector<StripGraph> witnesses(id_to_state.size());
    vector<bool> built(id_to_state.size(), false);
    auto build_witness = [&](auto &self, int id, int depth) -> const StripGraph & {
        if (depth > 50) { cerr << "CYCLE IN PREDECESSORS!\n"; exit(1); }
        if (built[id]) return witnesses[id];
        if (prev_state[id] == -1) {
            const StripGraph &ag = rcanon_atoms[prev_ra[id]];
            witnesses[id] = permute_graph(ag, perms[ag.p][prev_il[id]], perms[ag.q][prev_ir[id]]);
        } else {
            const StripGraph &ug = self(self, prev_state[id], depth + 1);
            const StripGraph &ag = rcanon_atoms[prev_ra[id]];
            StripGraph g = glue_graphs(ug, ag);
            witnesses[id] = permute_graph(g, perms[g.p][prev_il[id]], perms[g.q][prev_ir[id]]);
        }
        if (witnesses[id].n != dist[id]) {
            cerr << "WITNESS VERTEX COUNT MISMATCH for state " << id << "\n";
            exit(1);
        }
        built[id] = true;
        return witnesses[id];
    };
    for (int id = 0; id < (int)id_to_state.size(); ++id) {
        build_witness(build_witness, id, 0);
    }
    cout << "All " << id_to_state.size() << " canonical witnesses reconstructed (acyclic, exact vertex count)!\n";

    string outdir = "artifacts/file_generation/ttl=63d/intermediate/cert";
    {
        ofstream f(outdir + "/rcanon_atoms.tsv");
        f << "ra_id\tn\tp\tq\trel_mask_hex\tpart\twires\tint_edges\tleft_attach\tright_attach\n";
        for (int i = 0; i < (int)rcanon_atoms.size(); ++i) {
            const auto &ag = rcanon_atoms[i];
            f << i << "\t" << ag.n << "\t" << ag.p << "\t" << ag.q << "\t"
              << hex << ag.state.rel_mask << dec << "\t"
              << part_str(ag.state) << "\t" << wire_str(ag.state) << "\t";
            for (size_t e = 0; e < ag.int_edges.size(); ++e) {
                if (e) f << ";";
                f << ag.int_edges[e].first << "-" << ag.int_edges[e].second;
            }
            if (ag.int_edges.empty()) f << "-";
            f << "\t";
            for (int l = 0; l < ag.p; ++l) { if (l) f << ","; f << ag.left_attach[l]; }
            if (ag.p == 0) f << "-";
            f << "\t";
            for (int r = 0; r < ag.q; ++r) { if (r) f << ","; f << ag.right_attach[r]; }
            if (ag.q == 0) f << "-";
            f << "\n";
        }
    }
    {
        ofstream f(outdir + "/states.tsv");
        f << "state_id\tp\tq\trel_mask_hex\tpart\twires\tdist\tprev_state\tprev_ra\tprev_il\tprev_ir\torbit_size\tis_final\n";
        for (int id = 0; id < (int)id_to_state.size(); ++id) {
            const State &s = id_to_state[id];
            bool fin = (!has_any_wire(s) && dist[id] >= 1);
            f << id << "\t" << (int)s.p << "\t" << (int)s.q << "\t"
              << hex << s.rel_mask << dec << "\t"
              << part_str(s) << "\t" << wire_str(s) << "\t"
              << dist[id] << "\t" << prev_state[id] << "\t" << prev_ra[id] << "\t"
              << prev_il[id] << "\t" << prev_ir[id] << "\t"
              << orbit_size_LR(s) << "\t" << (fin ? 1 : 0) << "\n";
        }
    }
    {
        ofstream f(outdir + "/key_witnesses.tsv");
        f << "tag\tstate_id\tp\tq\tdist\trel_mask_hex\tpart\twires\torbit_size\tint_edges\tleft_attach\tright_attach\tchain\n";
        map<pair<int,int>, int> pq_max;
        for (int id = 0; id < (int)id_to_state.size(); ++id) {
            const State &s = id_to_state[id];
            if (!has_any_wire(s) && dist[id] >= 1) {
                pq_max[{s.p, s.q}] = max(pq_max[{s.p, s.q}], dist[id]);
            }
        }
        set<pair<int,int>> emitted_pq;
        for (int id = 0; id < (int)id_to_state.size(); ++id) {
            const State &s = id_to_state[id];
            if (has_any_wire(s) || dist[id] < 1) continue;
            bool is_max22 = (dist[id] == 22);
            bool is_pq_max = (dist[id] == pq_max[{s.p, s.q}] && !emitted_pq.count({s.p, s.q}));
            if (!is_max22 && !is_pq_max) continue;
            if (is_pq_max) emitted_pq.insert({s.p, s.q});
            string tag = is_max22 ? "MAX_K22" : ("PQ_MAX_" + to_string(s.p) + "_" + to_string(s.q));
            const auto &wg = witnesses[id];
            vector<string> steps;
            int cur = id;
            while (cur != -1) {
                steps.push_back("ra" + to_string(prev_ra[cur]) + "(n=" + to_string(rcanon_atoms[prev_ra[cur]].n) +
                                ",pL=" + to_string(prev_il[cur]) + ",pR=" + to_string(prev_ir[cur]) + ")");
                cur = prev_state[cur];
            }
            reverse(steps.begin(), steps.end());
            string chain;
            for (size_t k = 0; k < steps.size(); ++k) { if (k) chain += " -> "; chain += steps[k]; }

            f << tag << "\t" << id << "\t" << (int)s.p << "\t" << (int)s.q << "\t" << dist[id] << "\t"
              << hex << s.rel_mask << dec << "\t" << part_str(s) << "\t" << wire_str(s) << "\t"
              << orbit_size_LR(s) << "\t";
            for (size_t e = 0; e < wg.int_edges.size(); ++e) {
                if (e) f << ";";
                f << wg.int_edges[e].first << "-" << wg.int_edges[e].second;
            }
            if (wg.int_edges.empty()) f << "-";
            f << "\t";
            for (int l = 0; l < wg.p; ++l) { if (l) f << ","; f << wg.left_attach[l]; }
            if (wg.p == 0) f << "-";
            f << "\t";
            for (int r = 0; r < wg.q; ++r) { if (r) f << ","; f << wg.right_attach[r]; }
            if (wg.q == 0) f << "-";
            f << "\t" << chain << "\n";
        }
    }

    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    cout << "Peak RSS memory: " << (ru.ru_maxrss / 1024.0) << " MB\n";
    return 0;
}

```

### 6.2 独立 Python 核验器源码：`verify_certificate.py`

```
#!/usr/bin/env python3
"""
Independent short checker for the P0 width-<=3 strip compression certificate.
1. Verifies all 126 right-S_q-canonical atoms directly by edge-by-edge 3-edge-coloring.
2. Verifies witness acyclicity & exact distance sum for all 3,605 canonical states.
3. Directly edge-by-edge 3-edge-colors all K=22 maximum witnesses and all (p,q) group-max witnesses,
   checking degree-3, looplessness, zero wires, port partition, and exact full named 3-coloring relation.
4. Independently verifies closure & distance triangle inequality across all 336,523 canonical transitions.
"""
import itertools
import time
from pathlib import Path

CERT_DIR = Path("artifacts/file_generation/ttl=63d/intermediate/cert")

PERMS = {
    0: [()],
    1: [(0,)],
    2: [(0, 1), (1, 0)],
    3: [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)],
}
POW3 = [1, 3, 9, 27, 81, 243, 729]

def build_orbit_tables():
    tables = {}
    for k in range(7):
        t2o = {}
        idx2o = [-1] * POW3[k]
        o2idx = []
        o_canon = []
        c2o = {}
        for idx, tup in enumerate(itertools.product((0, 1, 2), repeat=k)):
            c0, c1, c2 = tup.count(0), tup.count(1), tup.count(2)
            if (c0 & 1) != (c1 & 1) or (c1 & 1) != (c2 & 1):
                continue
            mp = {}
            nxt = 0
            canon = []
            for x in tup:
                if x not in mp:
                    mp[x] = nxt
                    nxt += 1
                canon.append(mp[x])
            canon = tuple(canon)
            if canon not in c2o:
                c2o[canon] = len(o2idx)
                o2idx.append([])
                o_canon.append("".join(str(x) for x in canon))
            oid = c2o[canon]
            t2o[tup] = oid
            idx2o[idx] = oid
            o2idx[oid].append(idx)
        tables[k] = (t2o, idx2o, o2idx, o_canon)
    return tables

ORBITS = build_orbit_tables()

def parse_edges(s):
    if s == "-":
        return []
    return [(int(u), int(v)) for u, v in (tok.split("-") for tok in s.split(";"))]

def parse_attach(s):
    return [] if s == "-" else [int(x) for x in s.split(",")]

def parse_wires(s):
    if s == "-":
        return ()
    out = []
    for tok in s.split(","):
        l, r = tok.split("-")
        out.append((int(l[1:]), int(r[1:])))
    return tuple(sorted(out))

def direct_color_and_check_graph(n, p, q, int_edges, left_att, right_att, wires):
    assert len(left_att) == p and len(right_att) == q
    deg = [0] * n
    for u, v in int_edges:
        assert 0 <= u < n and 0 <= v < n and u != v, f"Invalid/loop edge {(u, v)}"
        deg[u] += 1
        deg[v] += 1
    wire_l = {l: r for l, r in wires}
    wire_r = {r: l for l, r in wires}
    for i, v in enumerate(left_att):
        if v == -1:
            assert i in wire_l
        else:
            assert 0 <= v < n and i not in wire_l
            deg[v] += 1
    for j, v in enumerate(right_att):
        if v == -1:
            assert j in wire_r
        else:
            assert 0 <= v < n and j not in wire_r
            deg[v] += 1
    for v in range(n):
        assert deg[v] == 3, f"Vertex {v} has degree {deg[v]} != 3"

    parent = list(range(n))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for u, v in int_edges:
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
    comp_has_port = {find(v) for v in left_att + right_att if v != -1}
    for v in range(n):
        assert find(v) in comp_has_port, f"Portless component containing vertex {v}"

    raw_part = []
    for i in range(p):
        raw_part.append(("V", find(left_att[i])) if left_att[i] != -1 else ("W", i))
    for j in range(q):
        raw_part.append(("V", find(right_att[j])) if right_att[j] != -1 else ("W", wire_r[j]))
    mp, nxt, part_str = {}, 0, ""
    for x in raw_part:
        if x not in mp:
            mp[x] = nxt
            nxt += 1
        part_str += str(mp[x])

    all_e = []
    port_edge_idx = {}
    for i, v in enumerate(left_att):
        if v != -1:
            port_edge_idx[i] = len(all_e)
            all_e.append((v, -1))
    for j, v in enumerate(right_att):
        if v != -1:
            port_edge_idx[p + j] = len(all_e)
            all_e.append((v, -1))
    num_port_e = len(all_e)
    all_e.extend(int_edges)
    E = len(all_e)
    v_inc = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(all_e):
        v_inc[u].append(ei)
        if v >= 0:
            v_inc[v].append(ei)

    def can_extend(fixed_port_colors):
        e_col = [-1] * E
        v_used = [0] * n
        v_uncol = [3] * n
        trail = []

        def assign(ei, c):
            u, v = all_e[ei]
            bit = 1 << c
            if (v_used[u] & bit) or (v >= 0 and (v_used[v] & bit)):
                return False
            e_col[ei] = c
            v_used[u] |= bit
            v_uncol[u] -= 1
            if v >= 0:
                v_used[v] |= bit
                v_uncol[v] -= 1
            trail.append(ei)
            return True

        def undo(mark):
            while len(trail) > mark:
                ei = trail.pop()
                c = e_col[ei]
                bit = 1 << c
                u, v = all_e[ei]
                e_col[ei] = -1
                v_used[u] ^= bit
                v_uncol[u] += 1
                if v >= 0:
                    v_used[v] ^= bit
                    v_uncol[v] += 1

        def propagate():
            changed = True
            while changed:
                changed = False
                for v in range(n):
                    if v_uncol[v] == 1:
                        rem = 7 ^ v_used[v]
                        c = 0 if rem == 1 else (1 if rem == 2 else 2)
                        for ei in v_inc[v]:
                            if e_col[ei] == -1:
                                if not assign(ei, c):
                                    return False
                                changed = True
                                break
            return True

        for ei, c in enumerate(fixed_port_colors):
            if not assign(ei, c):
                return False
        if not propagate():
            return False

        def dfs():
            best_ei, best_opts, best_mask = -1, 4, 0
            for ei in range(num_port_e, E):
                if e_col[ei] == -1:
                    u, v = all_e[ei]
                    avail = 7 ^ (v_used[u] | v_used[v])
                    if avail == 0:
                        return False
                    cnt = (avail & 1) + ((avail >> 1) & 1) + ((avail >> 2) & 1)
                    if cnt < best_opts:
                        best_opts, best_ei, best_mask = cnt, ei, avail
                        if cnt == 1:
                            break
            if best_ei == -1:
                return True
            for c in range(3):
                if best_mask & (1 << c):
                    mark = len(trail)
                    if assign(best_ei, c) and propagate() and dfs():
                        return True
                    undo(mark)
            return False

        return dfs()

    k = p + q
    t2o, _, o2idx, _ = ORBITS[k]
    valid_tuples = set()
    for tup in itertools.product((0, 1, 2), repeat=k):
        if any(tup[l] != tup[p + r] for l, r in wires):
            continue
        fixed = [0] * num_port_e
        for pos, ei in port_edge_idx.items():
            fixed[ei] = tup[pos]
        if can_extend(fixed):
            valid_tuples.add(tup)

    rel_mask = 0
    for tup in valid_tuples:
        assert tup in t2o, f"Non-parity tuple {tup}!"
        rel_mask |= (1 << t2o[tup])
    expected_cnt = sum(len(o2idx[oid]) for oid in range(len(o2idx)) if rel_mask & (1 << oid))
    assert len(valid_tuples) == expected_cnt, "Relation is not S3-invariant!"
    return rel_mask, part_str

def state_to_rows(p, q, rel_mask):
    k = p + q
    nq = POW3[q]
    _, _, o2idx, _ = ORBITS[k]
    rows = [0] * POW3[p]
    m = rel_mask
    while m:
        lsb = m & -m
        oid = lsb.bit_length() - 1
        m ^= lsb
        for tup in o2idx[oid]:
            rows[tup // nq] |= (1 << (tup % nq))
    return rows

def precompute_orbit_perm(p, q):
    k = p + q
    _, idx2o, o2idx, _ = ORBITS[k]
    out = []
    for pL in PERMS[p]:
        for pR in PERMS[q]:
            new_to_old = list(pL) + [p + x for x in pR]
            omap = []
            for oid in range(len(o2idx)):
                tup = o2idx[oid][0]
                dig = [0] * k
                tmp = tup
                for i in range(k - 1, -1, -1):
                    dig[i] = tmp % 3
                    tmp //= 3
                ntup = 0
                for i in range(k):
                    ntup = ntup * 3 + dig[new_to_old[i]]
                omap.append(1 << idx2o[ntup])
            invR = [0] * q
            for j, x in enumerate(pR):
                invR[x] = j
            out.append((pL, pR, new_to_old, invR, omap))
    return out

ORBIT_PERMS = {(p, q): precompute_orbit_perm(p, q) for p in range(4) for q in range(4)}

def canonicalize_LR(p, q, rel_mask, part_str, wires):
    best = None
    for pL, pR, new_to_old, invR, omap in ORBIT_PERMS[(p, q)]:
        nrel = 0
        m = rel_mask
        while m:
            lsb = m & -m
            nrel |= omap[lsb.bit_length() - 1]
            m ^= lsb
        mp, nxt, np = {}, 0, []
        for idx in new_to_old:
            ch = part_str[idx]
            if ch not in mp:
                mp[ch] = str(nxt)
                nxt += 1
            np.append(mp[ch])
        npart = "".join(np)
        wdict = dict(wires)
        nw = tuple((i, invR[wdict[pL[i]]]) for i in range(p) if pL[i] in wdict)
        cand = (nrel, npart, nw)
        if best is None or cand < best:
            best = cand
    return (p, q, best[0], best[1], best[2])

def compose_py(p, r, q, rowsA, partA, wiresA, rowsB, partB, wiresB):
    total = p + r + q
    parent = list(range(total))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    first = {}
    for i, ch in enumerate(partA):
        if ch in first:
            ra, rb = find(first[ch]), find(i)
            if ra != rb: parent[ra] = rb
        else:
            first[ch] = i
    first = {}
    for i, ch in enumerate(partB):
        idx = p + i
        if ch in first:
            ra, rb = find(first[ch]), find(idx)
            if ra != rb: parent[ra] = rb
        else:
            first[ch] = idx
    ext_roots = {find(i) for i in range(p)} | {find(p + r + j) for j in range(q)}
    for m in range(r):
        if find(p + m) not in ext_roots:
            return None

    np, nq = POW3[p], POW3[q]
    _, idx2o, _, _ = ORBITS[p + q]
    rel_mask = 0
    for cL in range(np):
        acc = 0
        rowA = rowsA[cL]
        while rowA:
            lsb = rowA & -rowA
            acc |= rowsB[lsb.bit_length() - 1]
            rowA ^= lsb
        if acc:
            base = cL * nq
            while acc:
                lsb = acc & -acc
                oid = idx2o[base + lsb.bit_length() - 1]
                assert oid >= 0
                rel_mask |= (1 << oid)
                acc ^= lsb
    if rel_mask == 0:
        return None

    mp, nxt, np_list = {}, 0, []
    for idx in list(range(p)) + list(range(p + r, p + r + q)):
        rt = find(idx)
        if rt not in mp:
            mp[rt] = str(nxt)
            nxt += 1
        np_list.append(mp[rt])
    part_out = "".join(np_list)

    wA = dict(wiresA)
    wB = dict(wiresB)
    wires_out = tuple((i, wB[wA[i]]) for i in range(p) if i in wA and wA[i] in wB)
    return (p, q, rel_mask, part_out, wires_out)

def main():
    t0 = time.time()
    atoms = []
    atoms_by_r = {0: [], 1: [], 2: [], 3: []}
    with open(CERT_DIR / "rcanon_atoms.tsv") as f:
        f.readline()
        for line in f:
            cols = line.rstrip("\n").split("\t")
            ra_id, n, p, q = int(cols[0]), int(cols[1]), int(cols[2]), int(cols[3])
            rel_mask, part, wires = int(cols[4], 16), cols[5], parse_wires(cols[6])
            int_edges, left_att, right_att = parse_edges(cols[7]), parse_attach(cols[8]), parse_attach(cols[9])
            rm, ps = direct_color_and_check_graph(n, p, q, int_edges, left_att, right_att, wires)
            assert rm == rel_mask and ps == part
            rows = state_to_rows(p, q, rel_mask)
            rec = (ra_id, n, p, q, rel_mask, part, wires, rows)
            atoms.append(rec)
            atoms_by_r[p].append(rec)
    print(f"[PASS 1/4] All {len(atoms)} right-S_q-canonical atoms verified edge-by-edge ({time.time()-t0:.2f}s).")

    t1 = time.time()
    states = {}
    key_to_dist = {}
    with open(CERT_DIR / "states.tsv") as f:
        f.readline()
        for line in f:
            cols = line.rstrip("\n").split("\t")
            sid, p, q = int(cols[0]), int(cols[1]), int(cols[2])
            rel_mask, part, wires = int(cols[3], 16), cols[4], parse_wires(cols[5])
            d, prev_s, prev_ra = int(cols[6]), int(cols[7]), int(cols[8])
            key = (p, q, rel_mask, part, wires)
            states[sid] = (key, d, prev_s, prev_ra)
            key_to_dist[canonicalize_LR(*key)] = d

    for sid, (key, d, _, _) in states.items():
        cur, seen, tot_n = sid, set(), 0
        while cur != -1:
            assert cur not in seen
            seen.add(cur)
            _, _, ps, pra = states[cur]
            tot_n += atoms[pra][1]
            cur = ps
        assert tot_n == d
    print(f"[PASS 2/4] All {len(states)} canonical witness chains acyclic with exact vertex counts ({time.time()-t1:.2f}s).")

    t2 = time.time()
    checked_w = 0
    with open(CERT_DIR / "key_witnesses.tsv") as f:
        f.readline()
        for line in f:
            cols = line.rstrip("\n").split("\t")
            tag, sid, p, q, d = cols[0], int(cols[1]), int(cols[2]), int(cols[3]), int(cols[4])
            rel_mask, part, wires = int(cols[5], 16), cols[6], parse_wires(cols[7])
            int_edges, left_att, right_att = parse_edges(cols[9]), parse_attach(cols[10]), parse_attach(cols[11])
            assert len(wires) == 0
            rm, ps = direct_color_and_check_graph(d, p, q, int_edges, left_att, right_att, wires)
            assert rm == rel_mask and ps == part
            checked_w += 1
    print(f"[PASS 3/4] All {checked_w} key witnesses (all K=22 & all (p,q) maxima) verified edge-by-edge ({time.time()-t2:.2f}s).")

    t3 = time.time()
    for ra_id, n, p, q, rel_mask, part, wires, _ in atoms:
        ckey = canonicalize_LR(p, q, rel_mask, part, wires)
        assert ckey in key_to_dist and key_to_dist[ckey] <= n, f"Seed violation for ra {ra_id}"
    total_tr, valid_tr = 0, 0
    for sid, (key, d, _, _) in states.items():
        p, r, relA, partA, wiresA = key
        rowsA = state_to_rows(p, r, relA)
        for ra_id, nB, _, q, relB, partB, wiresB, rowsB in atoms_by_r[r]:
            total_tr += 1
            res = compose_py(p, r, q, rowsA, partA, wiresA, rowsB, partB, wiresB)
            if res is None:
                continue
            valid_tr += 1
            ckey = canonicalize_LR(*res)
            assert ckey in key_to_dist, f"Closure failure at state {sid} x ra {ra_id}"
            assert key_to_dist[ckey] <= d + nB, f"Triangle inequality failure at state {sid} x ra {ra_id}"
    print(f"[PASS 4/4] Independent Python closure & triangle inequality VERIFIED: {valid_tr} valid / {total_tr} total transitions, 0 violations ({time.time()-t3:.2f}s).")

if __name__ == "__main__":
    main()

```
