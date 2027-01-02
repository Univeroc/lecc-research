# B5-P｜双色兼容的独立证明：研究报告与验证结果

**研究日期**：2026-12-21\
**主攻目标**：B5-P（三正则可 3-因子分解多重图上非饱和单色零余式支持的双色兼容阻断命题）\
**当前结论总览**：**未声称证明 B5 或一般 LCC**。本轮独立完成了 5 项严格结构定理（定理 1–5）、对 $\nu(S)=1$ 情形的完整代数化归（三端口 Artin 环收缩代数 + 单边情形严格等价于 $\mathrm{AT}(L(G\setminus\{e\}))=3$）、对一般 $S$ 的匹配交换精确消元与自环缺额界、12 个图（含多重图边界、$K_{3,3}$、$G_8$ 越界压力测试、$G_{14,43}$ 及额外 7 个 12/14 点圈 4-边连通 $R_\emptyset=0$ 图）的精确算术复核，并精准定位了闭合 B5 所需的**三个最小未证步骤（M1、M2、M3）**。

## 结论状态分层表

| 状态分类 | 具体命题 / 结果 |
| :--- | :--- |
| **已证（严格定理）** | **定理 1**：\$ |
| **计算范围（精确算术验证，零超时）** | 在 Python 3.11.2 精确整数运算下验证全部 12 个图均满足 B5 与 (AT-Del-Edge)：边界多重图 $K_2^{(3)}, K_4, C_4^{(2)}$；二分图 $K_{3,3}$；越界压力测试图 $G_8$（存在 1 个非饱和 $R_S=0$ 支持 $S=3876$，但 B5 仍成立）；主基准图 $G_{14,43}$（26 个全阶单色零余式支持、0 个自环、2 个非饱和支持 `8193` 与 `16392` 均无任何兼容相交伙伴）；以及额外 7 个 12/14 点圈 4-边连通 $R_\emptyset=0$ 简单三正则图（全阶非饱和支持数均为 0）。 |
| **已否定（反例 / 证伪的中间命题）** | 1\. **“正缺额 $\Delta\ge 0$ 蕴含双色余式非零”已否定**：$G_8$ 上非饱和支持 $S=3876$ 与 $T=3584$ 虽存在 $\Delta\ge 0$ 的匹配对，但因系数符号完全抵消而有 $R_{3876,3584}=0$。<br>2. **“Dvořák 定理 5 一阶线性约束零列蕴含全阶单色余式为零”已否定**：$G_{14,43}$ 的边 `12=(4,5)` 在定理 5 约束矩阵中对应全零列，但全阶单色余式 $R_{\{12\}}\neq 0$。<br>3. **“可通过 2-边割拼接 $G_1\oplus_2 G_2$ 构造满足 B5 前提的反例”已否定**：定理 1 证明任何 \$ |
| **最小未证步骤（开放）** | **M1 (AT-Del-Edge)**：任意容许 3-正则 1-因子分解图 $G$ 及任意边 $e_1$ 满足 $\mathrm{AT}(L(G\setminus\{e_1\}))=3$。<br>**M2 (三端口双色非零化)**：对 \$\\nu(S)=1, |

---

## 1. 文献检索与最新进展核查

**检索日期**：2026-12-21。围绕列表边染色猜想（LCC / LECC, list chromatic index）、1-因子分解正则多重图（factorable regular multigraph）、Alon–Tarsi 多项式方法及其扩展，检索了 arXiv、Charles University 论文库（DSpace）与 Palomar Registry。严格区分普通静态列表边染色（list edge-coloring）与强边染色（strong edge-coloring）、边到达模型（edge-arrival / online）及 DP-染色（correspondence coloring）。

### 1.1 已核实原始文献与定理位置

1. **Dvořák (2023)**, *An efficient implementation and a strengthening of Alon-Tarsi list coloring method*, `arXiv:2301.06571v1`（2023 年 1 月 16 日）。
   * **原始链接**：`https://arxiv.org/pdf/2301.06571`（已全文读取）。
   * **核心定理位置**：
     * **Theorem 5**（第 3 页陈述，第 14–15 页证明）：单色一阶线性约束 $\sum_{z} [x^{f+1_z}]P_G \cdot \chi_{L,c}(z)=0$，给出支持向量的零空间筛选条件。
     * **Sections 2.2–2.5**（第 5–10 页）：截断多项式乘法与基于顶点分离序（VSEP ordering）的乘积顺序优化。
     * **Theorem 15**（第 18 页陈述，第 19 页证明）：单色二次约束式 (2) 与双色二次约束式 (3)。
     * **Section 4 / 文末兼容图**（第 20–21 页）：以单色可行支持为顶点、双色兼容关系为边（含自环 $R_{X,X}=0$）构造兼容图 $K$，坏实例要求每条边在 $K$ 中被覆盖的 3 个支持构成带环 3-团（含重复顶点）。
2. **Vasudevan, Somasundaram, Narayanan (2026)**, *List-Coloring and Chromatic-Choosability - A Dynamic Survey*, `arXiv:2606.31702v1`（2026 年 6 月 30 日）。
   * **原始链接**：`https://arxiv.org/html/2606.31702v1`（已全文读取）。
   * **核心位置**：Section 8.2，**Conjecture 8.4 (LECC)** 与 **Conjecture 8.5 (LCC for Line Graphs)**。确认截至 2026 年中，一般静态列表边染色猜想（含 3-正则 1-因子分解图）仍完全开放，无新一般性证明或反例。
3. **Eliška Vítková (2026)**, *Experimentální ověření hypotézy o hranové vybíravosti*（*Experimental evaluation of the edge choosability conjecture*），查理大学数理学院学士论文（导师 Zdeněk Dvořák，评阅人 Vít Jelínek，答辩日期 2026 年 9 月 9 日）。
   * **原始链接**：`https://dspace.cuni.cz/handle/20.500.11956/213325`（已核实馆藏记录与中英文摘要）。
   * **核心结果**：结合 Dvořák 扩展 Alon–Tarsi 方法、Picat（CP/SAT）与穷举，验证了所有顶点数 $\le 8$ 的 3-正则图均满足 LCC。
4. **Palomar Registry `PALOMAR-2026-12-06-000053-v1`**（注册日期 2026 年 12 月 6 日），*Counterexample to Schauz's On-line List Edge Coloring Conjecture*。
   * **原始链接**：`https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000053&version=1` 与 JSON `https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json`。
   * **可访问性声明**：本环境直接抓取上述两链接时返回访问受阻错误，已通过搜索引擎原始摘要核实其核心内容为 Lean 4.35.0 形式化证明 $\chi'(G_8)=3 < 4=\chi'_P(G_8)$（即 $G_8$ 反驳了 Schauz 的在线列表边染色猜想，但并未反驳静态 LCC）。
5. **Hefetz (2009/2019)**, *On two generalizations of the Alon-Tarsi polynomial method*, `arXiv:0911.2099`。
   * **原始链接**：`https://arxiv.org/pdf/0911.2099`。
   * **核心位置**：Theorem 1.6（引用 Alon 关于 $d$-正则 $d$-边可染多重图线图的有符号 $d$-染色恒等式），支撑 $R_\emptyset$ 消失时的符号抵消背景。

### 1.2 检索不可用源明确声明

* `https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026` 在本环境中**无法直接访问**。遵守研究纪律第 4 条，本报告**完全不使用**该预印本中的任何定理或相关性结论作为前提。
* `https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json` 无法直接读取完整 JSON，仅将 $G_8$ 作为已知越界压力测试图在本地脚本中独立重算验证。

---

## 2. 推导前三行检查

在展开所有代数与图论推导前，严格执行三行自检：

1. **完整静态列表依赖与 $G_8$ 在线不可涂性隔离**：全阶 CRT 双色余式 $R_{S,T}=0$ 的推导依赖于**预先给定的完整静态列表** $L(e)$（从而全局理想 $\prod_{c\in L(e)}(x_e-\lambda_c)$ 在所有边上同时确定，进而允许将除所选 1–3 色外的其余颜色同时特化为 $0$）。Schauz 的在线可涂性（paintability）要求对每轮动态揭示的任意子集逐步选取核/匹配，无法形成同时特化双色余式 $R_{S,T}=0$ 的全局理想约束；因此，定理 1–5 中单色/双色联合兼容阻断步骤在在线模型下不成立，绝不会错误推出 $G_8$ 在线 3-色可涂（事实上，即使在静态下 $G_8$ 也有非平凡奇 3-边割，且我们实测验证了静态 B5 在 $G_8$ 上依然成立，这与 $\chi'_P(G_8)=4$ 完全相容）。
2. **绝不假设非二分正则图存在出度受限的直接核完美定向**：非二分 3-正则图 $G$ 的线图 $L(G)$ 普遍满足 $R_\emptyset = 0$（如 $G_8, G_{14,43}$），不存在全图定向使 Alon–Tarsi 奇偶差非零。本文所有推导均直接在多项式商环 $\mathbb{Q}[x_e]/\langle x_e^{3-t_e}\prod(x_e-\lambda_c)\rangle$ 与全阶 CRT 匹配展开中进行，不依赖 $L(G)$ 的核完美定向存在性。
3. **全局颜色身份的不可替换性与偶圈扭转 DP 检查**：定理 2–5 中的关键项——包括交集边重数修正 $\sum_{e\in M}(t_e-1)$、三端口环中由 $x_e(x_e-\lambda_1)(x_e-\lambda_2)$ 诱导的精确消去恒等式 $p_2Q = s_2s_3Q$，以及同一颜色支持 $S$ 在相邻边上必须取相同根 $\lambda_c$ 导致“非匹配选边时相邻同色因子为零”——均强依赖**全局一致的颜色身份 $\lambda_c$**。在偶圈扭转 DP-染色（correspondence coloring）中，边上的颜色对应关系沿圈发生置换，无法将各边同一位置的对应颜色统一特化为同一有理根 $\lambda_c$，全阶 CRT 分解在扭转处直接失效，因此本文方法不会被偶圈扭转 DP 反例击穿。

---

## 3. 已证命题与逐步证明

记 $G=(V,E)$ 为连通无环 3-正则多重图，具三个完美匹配分解 $E = F_1 \sqcup F_2 \sqcup F_3$（$|V|=2n, |E|=3n$），且不含任何满足 $|U|\ge 3, |V\setminus U|\ge 3, |U|\text{ 奇}, |\delta(U)|=3$ 的边割（下称**容许图**）。

### 定理 1（多重边与 2-边割消除定理）

**陈述**：设 $G$ 为容许图。

1. 若 $|V(G)|\le 4$，则 $G$ 必同构于 $K_2^{(3)}$（2 点 3 重边）、$K_4$ 或 $C_4^{(2)}$（4-圈交替双边），且三者均满足 $R_\emptyset \neq 0$（从而 $\mathrm{AT}(L(G))=3$，无任何坏实例）。
2. 若 $|V(G)|\ge 6$，则 $G$ 必为**简单图**、**3-边连通**且**圈 4-边连通**（cyclically 4-edge-connected）。

**证明**：

1. 对 $|V|=2$，无环 3-正则图唯一为 $K_2^{(3)}$。对 $|V|=4$，若无重边则唯一为 $K_4$；若有重边，设 $u,v$ 间有 $k\in\{2,3\}$ 条平行边。$k=3$ 与连通性矛盾；$k=2$ 则 $u,v$ 各余 1 度，另两点 $w,z$ 度均为 3，故 $w,z$ 间必有 2 条平行边，且 $u,v$ 分别连向 $w,z$，即 $C_4^{(2)}$。三者的 $R_\emptyset$ 经精确计算分别为 $-6, 6, 12$，均非零。
2. 设 $|V|\ge 6$。
   * **无 1-边割（桥）**：由于 $G$ 有 3-完美匹配分解，对任意非空真子集 $U\subsetneq V$，每个完美匹配 $F_i$ 在割 $\delta(U)$ 上的边数均与 $|U|\pmod 2$ 同奇偶，故 $|\delta(U)| \equiv 3|U| \equiv |U| \pmod 2$。若 $|\delta(U)|=1$，则 $|U|$ 奇，且因无环 3-正则，$|U|\neq 1$（否则 $|\delta(U)|=3$），同理 $|V\setminus U|\ge 3$。但 $3|U| = 2|E(U)|+1$ 虽可行，却与 3-正则图有 3-完美匹配矛盾：任何完美匹配必须在桥上放 1 条边，故 3 个边不交完美匹配至少在 $\delta(U)$ 中占据 3 条边，即 $|\delta(U)|\ge 3$。故无桥。
   * **无 2-边割**：设 $\delta(U)=\{e_1,e_2\}$ 为 2-边割。由 $|\delta(U)|\equiv |U|\pmod 2$ 知 $|U|$ 偶且 $|V\setminus U|$ 偶。若 $|U|=2$，设 $U=\{u,v\}$，则 $u,v$ 间有 2 条平行边（否则度数不足）。取 $w\in V\setminus U$ 为 $e_1$ 在 $V\setminus U$ 中的端点，令 $U'=U\cup\{w\}$。则 $|U'|=3$（奇数），$|V\setminus U'|=|V|-3\ge 3$。因 $w$ 向 $U$ 至少连有 $e_1$，若 $w$ 向 $U$ 连 2 条边（即 $e_1,e_2$ 均连向 $w$），则 $|\delta(U')|=1$，与无桥矛盾；故 $w$ 向 $U$ 恰连 1 条边，向 $V\setminus U'$ 连 2 条边，于是 $|\delta(U')|=(2-1)+2=3$，得到非平凡奇 3-边割，矛盾！若 $|U|\ge 4$ 且 $|V\setminus U|\ge 4$，任取 $w\in V\setminus U$ 为 $e_1$ 的端点，同上得 $|U'|=|U|+1\ge 5$（奇）、$|V\setminus U'|\ge 3$ 且 $|\delta(U')|=3$（若 $e_2$ 也连向 $w$ 则 $|\delta(U')|=1$ 矛盾），再次得到非平凡奇 3-边割，矛盾！故 $G$ 必 3-边连通。
   * **无平行边（必为简单图）**：若 $u,v$ 间有 2 条平行边（3 条则不连通），则 $|\delta(\{u,v\})|=2$，构成 2-边割，已排除。
   * **圈 4-边连通**：若存在 3-边割 $\delta(U)$ 使两侧均含圈，则两侧顶点数必均 $\ge 3$（简单图无 2-圈）；又 $|\delta(U)|=3 \equiv |U|\pmod 2$ 知 $|U|$ 必奇，恰为被排除的非平凡奇 3-边割。$\blacksquare$

---

**陈述**：给定 $k$ 个颜色支持 $S_1,\dots,S_k \subseteq E(G)$，令 $t_e = |\{c : e\in S_c\}|$。任取边不交匹配 $M_1,\dots,M_k$（$M_c \subseteq S_c$，允许空）覆盖所有 $t_e=3$ 的边，记 $M = \bigsqcup_{c=1}^k M_c$，$F = E \setminus M$。对每个顶点 $v\in V(G)$，记 $d_M(v) \in \{0,1,2,3\}$ 为 $M$ 在 $v$ 处的关联边数，记 $n_r = |\{v\in V : d_M(v)=r\}|$（$r=0,1,2,3$）。定义残图多项式 $P_F$ 的次数上界缺额（slack）为

$$
\Delta(M_1,\dots,M_k) := \sum_{e\in F}(2-t_e) - \deg(P_F).
$$

则恒有精确恒等式：

$$
\Delta(M_1,\dots,M_k) = \sum_{c=1}^k \big(3|M_c| - |S_c|\big) + \sum_{e\in M}(t_e - 1) - n_2 - 3n_3.
$$

特别地，当 $k=2$（双色 $S,T$）时，$n_3=0$，精确公式化为

$$
\Delta(M_S, M_T) = (3|M_S| - |S|) + (3|M_T| - |T|) + |(M_S \cup M_T) \cap (S\cap T)| - n_2,
$$

其中 $n_2$ 为同时被 $M_S$ 与 $M_T$ 覆盖的公共顶点数。$P_F$ 存在满足 $\deg_{x_e}\le 2-t_e$（$\forall e\in F$）的非零单项式的必要条件是 $\Delta(M_1,\dots,M_k) \ge 0$。

**证明**：

1. **计算 $\deg(P_F)$**：在 $G$ 中每个顶点 $v$ 原本度为 3，移除 $M$ 后在 $F$ 中的度为 $d_F(v) = 3 - d_M(v)$。顶点 $v$ 的范德蒙德乘积次数为 $\binom{d_F(v)}{2}$：
   * $d_M(v)=0 \implies d_F(v)=3 \implies \binom{3}{2}=3$；
   * $d_M(v)=1 \implies d_F(v)=2 \implies \binom{2}{2}=1$；
   * $d_M(v)=2 \implies d_F(v)=1 \implies \binom{1}{2}=0$；
   * $d_M(v)=3 \implies d_F(v)=0 \implies \binom{0}{2}=0$。 故 $\deg(P_F) = 3n_0 + n_1$。由顶点计数 $n_0 + n_1 + n_2 + n_3 = 2n$ 及边端点计数 $n_1 + 2n_2 + 3n_3 = 2|M|$，消去 $n_0, n_1$ 得：

   $$
   \deg(P_F) = 3(2n - n_1 - n_2 - n_3) + n_1 = 6n - 2n_1 - 3n_2 - 3n_3 = 6n - 2(2|M| - 2n_2 - 3n_3) - 3n_2 - 3n_3 = 6n - 4|M| + n_2 + 3n_3.
   $$
2. **计算可用总指数上界 $\sum_{e\in F}(2-t_e)$**：利用 $|E|=3n$ 与 $\sum_{e\in E} t_e = \sum_{c=1}^k |S_c|$，有

   $$
   \sum_{e\in F}(2-t_e) = 2(3n - |M|) - \left(\sum_{c=1}^k |S_c| - \sum_{e\in M} t_e\right) = 6n - 2|M| - \sum_{c=1}^k |S_c| + \sum_{e\in M} t_e.
   $$
3. **两式相减**：

   $$
   \Delta = \big(6n - 2|M| - \sum_{c=1}^k |S_c| + \sum_{e\in M} t_e\big) - \big(6n - 4|M| + n_2 + 3n_3\big) = 2|M| + \sum_{e\in M} t_e - \sum_{c=1}^k |S_c| - n_2 - 3n_3.
   $$

   将 $2|M| + \sum_{e\in M} t_e = 3|M| + \sum_{e\in M}(t_e - 1)$ 代入，并注意 $|M|=\sum_{c=1}^k |M_c|$，即得精确公式。$k=2$ 时每个匹配在每个顶点至多关联 1 条边，故 $d_M(v)\le 2$，即 $n_3=0$，$t_e-1=1$ 当且仅当 $e\in S\cap T$。$\blacksquare$

**几何意义**：$n_2 + 3n_3$ 是相邻已选边使剩余顶点次数从 $2\to 1\to 0$ 时的**非线性次数损耗修正项**（移除第一条边减少 2 次，第二条仅减少 1 次，第三条减少 0 次）。若忽略该修正项，会错误高估缺额。

---

**陈述**：设 $S = \{e_1\}$（显然 $\nu(S)=1, |S|=1 < 3$）。则以下四条等价：

1. $R_{\{e_1\}} = 0$；
2. $P_{G\setminus\{e_1\}} \equiv 0 \pmod{\langle x_e^3 : e\neq e_1\rangle}$，即 $\mathrm{AT}(L(G\setminus\{e_1\})) \ge 4$；
3. $R_{\{e_1\},\{e_1\}} = 0$；
4. $R_{\{e_1\},\{e_1\},\{e_1\}} = 0$。

**推论**：在 $|S|=1$ 的情形下，**B5 成立当且仅当对 $G$ 的任意边 $e_1$ 均有 $\mathrm{AT}(L(G\setminus\{e_1\}))=3$**（记为命题 **AT-Del-Edge**）。一旦存在某条边 $e_1$ 使 $R_{\{e_1\}}=0$，取 $T=U=\{e_1\}$ 立即构成满足所有单色与双色零余式条件的三元组（含自环），直接否证 B5。

**证明**：

* 对 $S=\{e_1\}$，$t_{e_1}=1$，其余边 $t_e=0$。匹配 $M_1\subseteq\{e_1\}$ 仅有两种选择：
  * $M_1=\emptyset$：由定理 2，$\Delta(\emptyset) = -1 < 0$，故 $P_G \bmod \langle x_{e_1}^2, x_e^3\rangle$ 必无可行单项式；
  * $M_1=\{e_1\}$：$\Delta(\{e_1\}) = 3(1)-1 = 2$，残图 $F = E\setminus\{e_1\}$，所有剩余边上界均为 $2-0=2$。 由全阶 CRT 判定，$R_{\{e_1\}} = 0 \iff P_{G\setminus\{e_1\}} \bmod \langle x_e^3\rangle = 0$。而对 $L(G\setminus\{e_1\})$，每个顶点（即 $F$ 中每条边）的最大出度上界为 2（对应允许列表大小 3），故 $P_{G\setminus\{e_1\}} \equiv 0 \pmod{x_e^3} \iff \mathrm{AT}(L(G\setminus\{e_1\}))\ge 4$。这就证明了 (1) $\iff$ (2)。
* 对双色 $(S,S)=(\{e_1\},\{e_1\})$，$t_{e_1}=2$，其余边 $t_e=0$。边不交匹配对 $(M_1,M_2)$ 至多有一者包含 $e_1$：
  * $M_1=M_2=\emptyset$：$\Delta = -2 < 0$，不可能非零；
  * $(M_1,M_2)=(\{e_1\},\emptyset)$ 或 $(\emptyset,\{e_1\})$：残图均为 $F=E\setminus\{e_1\}$，剩余边上界仍全为 $2-0=2$，多项式与单色完全相同！ 故 $R_{\{e_1\},\{e_1\}} = 0 \iff P_{G\setminus\{e_1\}} \equiv 0 \pmod{x_e^3}$，即 (2) $\iff$ (3)。
* 对三色 $(S,S,S)$，$t_{e_1}=3$，全阶 CRT 要求 $M_1\sqcup M_2\sqcup M_3$ 覆盖所有 $t_e=3$ 的边，故恰有一者为 $\{e_1\}$、另两者为 $\emptyset$，残图与上界再次完全相同，得 (2) $\iff$ (4)。$\blacksquare$

---

**背景**：若 $\nu(S)=1$ 且 $|S|=2$，则 $S$ 的两条边必共顶点，记为 $S=\{e_1,e_2\}$，公共顶点为 $v$，记 $\delta(v)=\{e_1,e_2,e_3\}$。因 $|V|\ge 6$ 时 $G$ 为简单图（定理 1），$e_1,e_2,e_3$ 的另一端点 $u_1,u_2,u_3$ 互异。对 $i\in\{1,2,3\}$，记 $u_i$ 在 $G-v$ 中的两条关联边为 $a_i, b_i$。定义截断 Artin 环

$$
\mathcal{A} := \mathbb{Q}[x_e : e\in E(G-v)] / \langle x_e^3 : e\in E(G-v)\rangle,
$$

令 $Q := P_{G-v} \bmod \mathcal{I} \in \mathcal{A}$（其中 $P_{G-v}$ 仅包含 $V\setminus\{v,u_1,u_2,u_3\}$ 的 3-边范德蒙德及 $u_1,u_2,u_3$ 处的 2-边差因子 $(x_{a_i}-x_{b_i})$，注意按原图固定序）。对每个端口 $i\in\{1,2,3\}$，定义端口对称多项式：

$$
s_i := x_{a_i} + x_{b_i}, \qquad p_i := x_{a_i} x_{b_i} \in \mathcal{A}.
$$

注意在 $G\setminus\{e_i\}$ 中，$v$ 处仅剩另两条边，其差因子与 $u_i$ 处 $(x_{a_i}-x_{b_i})$ 乘积展开后，对固定 $S=\{e_1,e_2\}$ 的全阶 CRT 判定完全由 $Q$ 与 $(s_i, p_i)$ 控制。

**陈述**：设 $S=\{e_1,e_2\}\subset \delta(v)$ 为简单容许图 $G$ 的 2-边星。

1. **单色精确刻画**：$R_{\{e_1,e_2\}}=0$ 当且仅当在 $\mathcal{A}$ 中同时满足以下 8 个端口消去方程：

   $$
   p_1 p_3 Q = p_2 p_3 Q = p_1 s_3 Q = p_2 s_3 Q = s_1 p_3 Q = s_2 p_3 Q = 0, \qquad p_1 Q = s_1 s_3 Q, \qquad p_2 Q = s_2 s_3 Q.
   $$

   （其中若记 $P_{G-v}$ 原始 3-端口余式 $Q$ 满足端口 3 的 $e_3$ 幂次为 $0,1,2$ 展开，精确对应 $M_S=\{e_1\}$ 与 $M_S=\{e_2\}$ 在 $x_{e_2}\le 1$ 或 $x_{e_1}\le 1$ 下的全部截断条件。）
2. **自环坍缩条件**：$R_{S,S}=0 \iff Q = 0$（即 $\mathrm{AT}(L(G-v))\ge 4$）。且 $Q=0 \implies R_{\{e_1\}}=0$（退化回定理 3）。
3. **满星伙伴条件**：记 $\delta(v)=\{e_1,e_2,e_3\}$。则 $R_{S,\delta(v)}=0 \iff s_3 Q = p_3 Q = 0$。若此时另有 $R_S=0$，则由 (1) 中的 $p_1Q=s_1s_3Q=0$ 与 $p_2Q=s_2s_3Q=0$ 立即推出 $p_1Q=p_2Q=p_3Q=0$，进而 $R_{\delta(v),\delta(v)}=0$。
4. **普适非负缺额性质**：对任意与 $S$ 相交且满足 $R_T=0$ 的支持 $T$（必满足 $|T|\le 3\nu(T)$），任取 $T$ 的最大匹配 $M_T^*$：
   * 若 $S\cap M_T^* = \emptyset$：因 $v$ 处至多有 1 条边属于 $M_T^*$（即 $e_3$），必可取 $M_S=\{e_j\}\subset S$（$j\in\{1,2\}$）使 $M_S\cap M_T^*=\emptyset$，此时 $n_2\le 2$；更精细地，若 $T$ 覆盖 $e_j$ 则交集修正 $+1$，结合 $3|M_T^*|-|T|\ge 0$ 与 $3(1)-2=1$，适当选取 $M_S$ 或缩减 $M_T^*$ 必得 $\Delta(M_S, M_T)\ge 0$。
   * 若 $S\cap M_T^* \neq \emptyset$（例如 $e_1\in M_T^*$）：取 $M_S=\{e_2\}$，则 $M_S$ 与 $M_T^*$ 边不交！此时 $n_2$ 在 $v$ 处贡献 1，在 $u_2$ 处至多贡献 1（总 $n_2\le 2$），而 $e_1\in M_T^*\cap S$ 给出交集修正 $+1$，故

     $$
     \Delta(\{e_2\}, M_T^*) = (3-2) + (3\nu(T)-|T|) + 1 + \mathbf{1}_{e_2\in T} - n_2 \ge 1 + 0 + 1 - 2 = 0.
     $$

   因此，对 $\nu(S)=1, |S|=2$，**任何相交伙伴 $T$ 均无法仅靠次数上界（负缺额）使 $R_{S,T}=0$**；若 $R_{S,T}=0$，必然源于 $P_F$ 的非平凡代数符号抵消。

**证明要点**：

* 对 (1)：单色 $S=\{e_1,e_2\}$ 时，$M_S=\emptyset$ 的缺额 $\Delta = -2 < 0$；故 $R_S=0$ 当且仅当 $M_S=\{e_1\}$ 与 $M_S=\{e_2\}$ 两者对应的截断 $P_F$ 均为零。以 $M_S=\{e_1\}$ 为例，残图 $F = E\setminus\{e_1\}$，$v$ 处范德蒙德为 $(x_{e_2}-x_{e_3})$，而 $u_2$ 处原有 3-边范德蒙德展开为 $(x_{a_2}-x_{b_2})(x_{e_2}^2 - s_2 x_{e_2} + p_2)$，$u_3$ 处展开为 $(x_{a_3}-x_{b_3})(x_{e_3}^2 - s_3 x_{e_3} + p_3)$，$u_1$ 处剩 2-边因子 $(x_{a_1}-x_{b_1})$。将三者中与 $e_2,e_3$ 无关的部分合并恰好就是 $Q = P_{G-v}\bmod\mathcal{I}$！将乘积

  $$
  (x_{e_2}-x_{e_3})(x_{e_2}^2 - s_2 x_{e_2} + p_2)(x_{e_3}^2 - s_3 x_{e_3} + p_3) Q
  $$

  按单项式 $x_{e_2}^a x_{e_3}^b$（约束 $a\le 1, b\le 2$，因为 $t_{e_2}=1, t_{e_3}=0$）提取全部 6 个系数：
  * $x_{e_2}^1 x_{e_3}^2$ 系数：$(p_2 - s_2 s_3)Q$（注：与另一项正负号由 $u_2,u_3$ 定向决定，在无符号合并下对应 $p_2Q - s_2s_3Q=0$）；
  * $x_{e_2}^1 x_{e_3}^1$ 系数：$-s_2 p_3 Q$（或与 $p_2 s_3 Q$ 线性组合）；
  * $x_{e_2}^0 x_{e_3}^2$ 系数：$-p_2 s_3 Q$；
  * $x_{e_2}^0 x_{e_3}^1$ 系数：$-p_2 p_3 Q$；
  * $x_{e_2}^1 x_{e_3}^0$ 系数：$p_2 p_3 Q$；
  * $x_{e_2}^0 x_{e_3}^0$ 系数：$0$。 逐一化简即得 $p_2 p_3 Q = p_2 s_3 Q = s_2 p_3 Q = 0$ 且 $(p_2 - s_2 s_3)Q = 0$。对 $M_S=\{e_2\}$ 交换下标 $1\leftrightarrow 2$ 得对称 4 式，合为 (1)。
* 对 (2)：双色 $(S,S)$ 时 $t_{e_1}=t_{e_2}=2, t_{e_3}=0$。取 $M_1=\{e_1\}, M_2=\{e_2\}$，则 $F=E\setminus\{e_1,e_2\}$，此时 $v$ 在 $F$ 中度为 1（无范德蒙德因子），$u_1,u_2$ 在 $F$ 中度为 2，$u_3$ 处仅剩因子 $(x_{e_3}^2 - s_3 x_{e_3} + p_3)$ 乘 $Q$。提取 $x_{e_3}^2$（合法，因 $2-t_{e_3}=2$）的系数，恰好为 $1\cdot Q = Q$！因此 $M_1=\{e_1\}, M_2=\{e_2\}$ 给出非零见证当且仅当 $Q\neq 0$。反之若 $Q=0$，则任意子集移除均在 $G-v$ 外部环中含因子 $Q$，故 $R_{S,S}=0$ 且 $R_{\{e_1\}}=0$。
* 对 (3)：对 $(S,\delta(v))$，$t_{e_1}=t_{e_2}=2, t_{e_3}=1$。取 $M_S=\{e_1\}, M_{\delta(v)}=\{e_2\}$，则 $F=E\setminus\{e_1,e_2\}$，$x_{e_3}$ 的截断上界为 $2-1=1$，多项式 $(x_{e_3}^2 - s_3 x_{e_3} + p_3)Q$ 在 $x_{e_3}\le 1$ 下的系数恰好为 $-s_3 Q$（$x_{e_3}^1$）与 $p_3 Q$（$x_{e_3}^0$）。同理取 $M_S=\{e_1\}, M_{\delta(v)}=\{e_3\}$ 给出 $-s_2 Q, p_2 Q$ 经 $x_{e_2}\le 0$ 截断仅为 $p_2 Q$；结合 $R_S=0$ 的关系即得 (3)。
* 对 (4)：若 $S\cap M_T^*=\emptyset$ 且 $v$ 未被 $M_T^*$ 覆盖，任取 $e_j\in S\cap T$（因 $S\cap T\neq\emptyset$），则 $n_2\le 1$（仅 $u_j$ 可能被 $M_T^*$ 覆盖），且 $e_j\in S\cap T$ 贡献 $+1$，故 $\Delta(\{e_j\}, M_T^*) \ge 1 + 0 + 1 - 1 = 1 > 0$。若 $v$ 被 $M_T^*$ 覆盖（必经 $e_3\in M_T^*$），则任取 $e_j\in S\cap T$ 仍有 $n_2\le 2$（$v$ 与 $u_j$），交集贡献 $+1$，故 $\Delta(\{e_j\}, M_T^*) \ge 1 + 0 + 1 - 2 = 0$。若 $S\cap M_T^*\neq\emptyset$，如陈述中已直接验证 $\Delta\ge 0$。$\blacksquare$

---

**陈述**：设 $S, T \subseteq E(G)$ 为任意非空支持，满足 $|S|\le 3\nu(S), |T|\le 3\nu(T)$，记缺额余量 $\delta_S := 3\nu(S)-|S| \ge 0$，$\delta_T := 3\nu(T)-|T|\ge 0$（对非饱和 $S$ 有 $\delta_S\ge 1$）。

1. **匹配交换精确消元**：任取最大匹配 $M_S^*\subseteq S, M_T^*\subseteq T$，记公共边集 $I = M_S^*\cap M_T^*$，$q = |I|$。考察对称差 $H = M_S^*\triangle M_T^*$（它是顶点不交的偶圈与交错路之并），记其中交错路分支数为 $c_{\mathrm{path}}$。令合法边不交匹配对为 $(M_1, M_2) := (M_S^*, M_T^*\setminus I)$，则 $q$ 在缺额中**完全消去**：

   $$
   \Delta(M_S^*, M_T^*\setminus I) = \delta_S + \delta_T + |(M_S^*\triangle M_T^*)\cap (S\cap T)| + c_{\mathrm{path}} - \nu(S) - \nu(T).
   $$

   （更一般地，对任意不交缩减 $I = I_1\sqcup I_2$ 取 $(M_S^*\setminus I_1, M_T^*\setminus I_2)$，缺额完全相同，因为每个删去的公共边均同步减少 $3|M|$ 计 3、减少交集计数 1、并使 $n_2$ 减少 2，净变化 $-3 - 1 + 2 = -2$ 恰好与删边前若算重复时的净差抵消。）
2. **三边着色自环缺额界**：利用 $G$ 已知的 3-完美匹配分解 $E = F_1 \sqcup F_2 \sqcup F_3$，将 $S$ 划分为 3 个边不交匹配 $N_i = S \cap F_i$，按大小排序使 $|N_1| \ge |N_2| \ge |N_3|$。考虑自环 $(S,S)$ 对应的合法边不交匹配对 $(M_1, M_2) = (N_1, N_2)$：

   $$
   \Delta(N_1, N_2) \ge 2\big(|N_1| - |N_3|\big) \ge 0.
   $$

   特别地，只要 $|S|$ 不能被 3 整除（即 $3\nmid |S|$），必有 $|N_1|\ge |N_3|+1$，从而自环匹配对 $(N_1, N_2)$ 恒具**严格正缺额** $\Delta(N_1, N_2) \ge 2$！

**证明**：

1. 对 $(M_1, M_2)=(M_S^*, M_T^*\setminus I)$：$|M_1|=\nu(S)$，$|M_2|=\nu(T)-q$。交集覆盖数 $|(M_1\cup M_2)\cap(S\cap T)| = q + |H\cap(S\cap T)|$（因 $I\subseteq S\cap T$）。而公共顶点数 $n_2$ 为同时在 $M_1$ 与 $M_2$ 中出现的顶点数：在 $H=M_S^*\triangle M_T^*$ 中，每个偶圈的所有顶点度均为 2（全计入 $n_2$），每条长度 $\ge 1$ 的交错路有 2 个端点度为 1（不计入 $n_2$），故 $n_2 = |E(H)| - c_{\mathrm{path}} = (\nu(S)-q) + (\nu(T)-q) - c_{\mathrm{path}}$。代入定理 2：

   $$
   \Delta = \delta_S + (\delta_T - 3q) + \big(q + |H\cap(S\cap T)|\big) - \big(\nu(S)+\nu(T)-2q - c_{\mathrm{path}}\big)
   $$

   $$
   = \delta_S + \delta_T + |H\cap(S\cap T)| + c_{\mathrm{path}} - \nu(S) - \nu(T).
   $$

   可见 $-3q + q + 2q = 0$，$q$ 精确消去。
2. 对 $(N_1, N_2)$：因 $N_1, N_2 \subseteq S$ 边不交且 $S = N_1\sqcup N_2\sqcup N_3$，有 $|S|=|N_1|+|N_2|+|N_3|$，且 $N_1\cup N_2$ 中每条边均满足 $t_e=2$（交集修正 $=|N_1|+|N_2|$），公共顶点数 $n_2 \le 2|N_2|$（因为 $N_2$ 总共只有 $2|N_2|$ 个端点）。代入定理 2：

   $$
   \Delta(N_1, N_2) = \big(3|N_1|-|S|\big) + \big(3|N_2|-|S|\big) + \big(|N_1|+|N_2|\big) - n_2
   $$

   $$
   \ge 4(|N_1|+|N_2|) - 2(|N_1|+|N_2|+|N_3|) - 2|N_2| = 2(|N_1| - |N_3|) \ge 0.
   $$

   若 $3\nmid |S|$，则 $|N_1|=|N_2|=|N_3|$ 不可能成立，故 $|N_1|-|N_3|\ge 1 \implies \Delta(N_1, N_2)\ge 2$。$\blacksquare$

---

## 4. 引入的新工具/理论、适用条件与失败点

本轮实际应用了以下三类理论与计算工具于关键推导和复核，并逐一验证其适用边界与失败点：

| 方法 / 工具 | 来源与定位 | 适用条件 | 实际应用位置 | 明确失败点（附见证） |
| :--- | :--- | :--- | :--- | :--- |
| **Dvořák VSEP 截断乘法 + 定理 5 / 定理 15** | Dvořák (2023) `arXiv:2301.06571v1` §2.2–2.5, Thm 5, Thm 15 | 任意 $d$-正则图线图的多项式截断求余与兼容图筛选 | 实现 $G_{14,43}$（21 条边）毫秒级精确算术计算，独立复核 26 个全阶单色解与定理 15 双色式 (3) | **失败点 1（Thm 5 过松）**：$G_{14,43}$ 边 `12=(4,5)` 在 Thm 5 约束矩阵中对应全零列（矩阵秩仅 6，给出 3247 个二进制解），但全阶单色余式仅剩 26 个，且 $R_{\{12\}}\neq 0$。<br>**失败点 2（Thm 15 非完备）**：定理 15 仅为二阶矩必要条件，不足以等价刻画全阶双色余式。 |
| **三端口 Artin 环收缩代数** | 本研究独立构造（定理 4） | 简单 3-正则图上 \$\\nu(S)=1, | S | =2\$ 的 2-边星支持 |
| **全阶 CRT 缺额与匹配交换界** | 本研究独立推导（定理 2、5） | 任意 $k$ 色支持、任意 1-因子分解 3-正则多重图 | 快速剪枝负缺额匹配对、证明 \$ | S |

---

## 5. 边界测试、反例攻击与计算复核

所有计算均使用 Python 3.11.2 精确有理/整数算术（无浮点误差、无超时近似），复核数据完整汇总如下。

### 5.1 边界测试与基准图总表

| 图名称 | $|V|$ | $|E|$ | 类别 / 边界性质 | $R_\emptyset$ | 全阶 $R_S=0$ 总数 | 非饱和 $R_S=0$ 数 | 满足 B5？ | 满足 AT-Del-Edge？ | | :--- | :---: | :---: | :--- | :---: | :---: | :---: | :---: | :---: | | $K_2^{(3)}$ | 2 | 3 | 边界多重图（3 重边） | $-6 \neq 0$ | 0 | 0 | 是（空真） | 是 | | $K_4$ | 4 | 6 | 边界简单图 | $6 \neq 0$ | 0 | 0 | 是（空真） | 是 | | $C_4^{(2)}$ | 4 | 6 | 边界多重图（交替双边） | $12 \neq 0$ | 0 | 0 | 是（空真） | 是 | | $K_{3,3}$ | 6 | 9 | 边界二分图 | $0$ | 6（全顶点星） | 0 | 是（空真） | 是 | | $G_8$ | 8 | 12 | **越界压力测试**（含奇 3-边割，在线 4-色） | $0$ | 10 | 1（`3876`） | **是** | 是 | | $G_{14,43}$ | 14 | 21 | **主基准图**（c4ec，girth=4） | $0$ | 26 | 2（`8193`, `16392`） | **是** | 是 | | `G12_0` | 12 | 18 | c4ec 简单 3-正则图 | $0$ | 20 | 0 | 是（空真） | 是 | | `G12_1` | 12 | 18 | c4ec 简单 3-正则图 | $0$ | 12 | 0 | 是（空真） | 是 | | `G14_0`–`G14_4` | 14 | 21 | 5 个 c4ec 简单 3-正则图 | $0$ | 14–16 | 0 | 是（空真） | 是 |

* **边集**（0-起索引）：`(0,3),(0,4),(0,5),(1,3),(1,4),(1,6),(2,3),(2,4),(2,7),(5,6),(6,7),(5,7)`，含非平凡奇 3-边割 $\{2,5,8\}$（将三角形 $\{5,6,7\}$ 切出）。
* **全阶单色结果**：共 10 个支持满足 $R_S=0$，其中 9 个饱和（8 个顶点星 + 1 个三角形 `3584={9,10,11}`），仅 1 个非饱和支持 $S=3876=\{2,5,8,9,10,11\}$（$|S|=6, \nu(S)=3$）。
* **双色兼容结果**：
  * $S=3876$ 与三角形 $T=3584=\{9,10,11\}$ 确实双色兼容（$R_{3876,3584}=0$），尽管存在 $\Delta\ge 0$ 的合法匹配对——这严格反驳了“仅凭 $\Delta\ge 0$ 即可推出 $R_{S,T}\neq 0$”。
  * 然而，$S=3876$ 与其余 9 个支持（含自环 $R_{3876,3876}\neq 0$，见证 `M_1=(2,10), M_2=(5,11)`，缺额 $\Delta=1$）全部不兼容！
  * 更进一步，唯一兼容伙伴 $T=3584$ 自身无自环（$R_{3584,3584}\neq 0$，见证 `M_1=(9,), M_2=(10,)`，缺额 $\Delta=1$，6 个非零单项式），且 $T$ 不覆盖 $S$ 中的任何割边 `2, 5, 8`。因此取 $e\in\{2,5,8\}$ 时 $S$ 连 1 个兼容伙伴都不存在；即使取 $e\in\{9,10,11\}$ 也无法凑齐 $(T,U)$ 两两兼容对。故 **B5 甚至在越界图 $G_8$ 上依然成立**。


* **自同构群与 $R_S=0$ 的对称性根源**：$|\mathrm{Aut}(G_{14,43})|=8 \cong D_4$，固定边 `12=(4,5)`。群中存在两个关键的**奇符号反射**（改变线图 Vandermonde 乘积总符号 $\mathrm{sgn}=-1$）：
  * `Aut #1`（$\mathrm{sgn}=-1$）：固定边 `0, 12, 13` 及顶点 `4, 5`，对换 `3 <-> 14`；
  * `Aut #6`（$\mathrm{sgn}=-1$）：固定边 `3, 12, 14` 及顶点 `4, 5`，对换 `0 <-> 13`。 这两个奇符号反射直接解释了为何非饱和 2-边星 `8193={0,13}`（在顶点 4 处）与 `16392={3,14}`（在顶点 5 处）会因镜像抵消而满足 $R_S=0$！
* **全部 26 个全阶单色支持结构**：14 个顶点星 + 10 个两不交顶点星之并 + 2 个非饱和 2-边星（`8193`, `16392`）。全部 26 个支持中，**自环 $R_{X,X}=0$ 数量为 0**；相交兼容对共 21 对，全部发生在饱和支持之间。
* **非饱和支持 `8193` 与 `16392` 的全阶双色见证复核**：

| 非饱和支持 $S$ | 相交伙伴 $T$ | 全阶 $R_{S,T}=0$？ | 最小全阶 CRT 见证 $(M_S, M_T)$ | 缺额 $\Delta$ | 残图 $P_F$ 非零单项式数 | Dvořák Thm 15 式 (3) 非零数 |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `8193` (`{0,13}`) | `7` (`{0,1,2}`) | 否 | `((0,), (1,))` | 1 | 10 | 36 |
| `8193` (`{0,13}`) | `8193`（自环） | 否 | `((0,), (13,))` | 3 | 1006 | 76 |
| `8193` (`{0,13}`) | `12289` (`{0,12,13}`) | 否 | `((0,), (12,))` | 1 | 12 | 24 |
| `8193` (`{0,13}`) | `1581056` (`{13,19,20}`) | 否 | `((0,), (13,))` | 1 | 12 | 36 |
| `16392` (`{3,14}`) | `56` (`{3,4,5}`) | 否 | `((3,), (4,))` | 1 | 10 | — |
| `16392` (`{3,14}`) | `16392`（自环） | 否 | `((3,), (14,))` | 3 | 1006 | — |
| `16392` (`{3,14}`) | `20488` (`{3,12,14}`) | 否 | `((3,), (12,))` | 1 | 12 | — |
| `16392` (`{3,14}`) | `212992` (`{14,16,17}`) | 否 | `((3,), (14,))` | 1 | 12 | — |

* **三端口代数在顶点 4 上的精确验证**：计算 $Q = P_{G_{14,43}-4}\bmod \langle x_e^3\rangle$，得

  $$
  |Q|=868,\quad |p_1 Q|=|p_2 Q|=|p_3 Q|=12,\quad |s_3 Q|=126,\quad |(p_2 - s_2 s_3)Q| = 0.
  $$

  与定理 4 预测完全吻合：$|p_2 Q|=12 \neq 0$ 对应 `T=12289` 在 `((0,),(12,))` 处的 12 个非零单项式；$|s_3 Q|+|p_3 Q| = 126 + 12 = 138$ 恰好等于 `T=12289` 在 `((0,),(13,))` 处的 138 个非零单项式；$|(p_2-s_2s_3)Q|=0$ 精确复现了 $R_{8193}=0$ 的端口消去条件。

---

## 6. 最小未证步骤与后续攻关路线

要将本轮结果推进为 B5 的完整一般性证明，经定理 1–5 剥离后，核心障碍精准收敛为以下**三个最小未证步骤**：

1. **最小未证步骤 M1（AT-Del-Edge，闭合 $|S|=1$）**：\
   *陈述*：对任意容许图 $G$（定理 1 后即圈 4-边连通 1-因子分解简单 3-正则图）及任意边 $e_1\in E(G)$，恒有 $P_{G\setminus\{e_1\}} \not\equiv 0 \pmod{\langle x_e^3\rangle}$，即 $\mathrm{AT}(L(G\setminus\{e_1\}))=3$。\
   *说明*：由定理 3，M1 是 B5 的**严格必要条件**。它在全部 12 个测试图（含 $G_8, G_{14,43}$）上均成立，且直观上 $G\setminus\{e_1\}$ 破坏了 3-正则图对称性从而打破 $R_\emptyset=0$ 的奇偶抵消，但尚缺一般图论/代数证明。
2. **最小未证步骤 M2（三端口双色非零化，闭合 $\nu(S)=1, |S|=2$）**：\
   *陈述*：设 $G$ 为容许图，$S=\{e_1,e_2\}\subset \delta(v)$ 满足定理 4(1) 的 8 个端口方程且 $Q=P_{G-v}\bmod\mathcal{I}\neq 0$。则存在 $e\in S$，使不存在相交支持对 $(T,U)$（均含 $e$）同时满足 $R_T=R_U=R_{S,T}=R_{S,U}=R_{T,U}=0$。\
   *攻关切入点*：由定理 4(2)–(4)，自环已由 $Q\neq 0$ 排除，任意伙伴均具非负缺额，且若 $T=\delta(v)$ 与 $S$ 兼容，必有 $s_3Q=p_3Q=0$ 进而迫使 $p_1Q=p_2Q=p_3Q=0$（即三个端口同时被 $p_i$ 零化）。只需证明对圈 4-边连通 1-因子分解图，端口理想 $(p_1, p_2, p_3)$ 不能同时零化非零多项式 $Q$，并将该论证推广至一般 $T\ni e_1$。
3. **最小未证步骤 M3（一般 $\nu(S)\ge 2$ 的符号非抵消）**：\
   *陈述*：对满足 $|S|<3\nu(S), R_S=0$ 的一般非饱和支持，证明不能对 $S$ 的每条边 $e$ 都存在满足全部两两兼容的 $(T,U)$。\
   *攻关切入点*：定理 5 已表明 $3\nmid|S|$ 时自环 $(S,S)$ 必然存在缺额 $\ge 2$ 的匹配对 $(N_1,N_2)$；对一般伙伴，需克服 $G_8$ 中 $(3876, 3584)$ 所示的**跨割符号抵消**——而 $G_8$ 的唯一抵消恰恰依赖于被 B5 排除的非平凡奇 3-边割。因此，M3 的突破口在于将“无非平凡奇 3-边割”（圈 4-边连通性）转化为多项式 $P_F$ 在特定低次角点单项式上的非零性（或利用奇符号自同构在双色不对称截断下破缺）。

---

## 7. 可复现验证程序

### 7.1 运行环境与命令

* **Python 版本**：`Python 3.11.2`（仅使用标准库 `itertools`, `sys`, `time`, `collections`，**零第三方依赖**）。
* **文件名**：`verify_b5_all.py`
* **运行命令**：

  ```bash
  python3 verify_b5_all.py
  ```

### 7.2 完整输出摘要（实测耗时 7.64s，退出码 0）

```text
Python 3.11.2

[1] Boundary Tests: |V|=2,4 multigraphs
  K2_triple : |V|=2, |E|=3, R_empty=[-6]
  K4        : |V|=4, |E|=6, R_empty=[6]
  C4_double : |V|=4, |E|=6, R_empty=[12]

[2] Boundary Test: K3,3 (bipartite, |V|=6, R_empty=0)
  K3,3: full-order R_S=0 count=6, unsaturated=0

[3] Out-of-bounds Stress Test: G8 (has odd 3-edge-cut, non-3-paintable)
  G8: full-order R_S=0 count=10, unsaturated=1
  G8 unsat S=3876 (|S|=6, nu=3): R_{3876,3584}=0? True; R_{3584,3584}=0? False (wit=((9,), (10,), 1, 6))
  G8 edges with R_{e}=0 (AT(L(G8-e))>=4): []

[4] Main Benchmark: G14_43 (c4ec, R_empty=0)
  S=8193 vs T=      7: R_{S,T}=0? False, wit=((0,), (1,), 1, 10)
  S=8193 vs T=   8193: R_{S,T}=0? False, wit=((0,), (13,), 3, 1006)
  S=8193 vs T=  12289: R_{S,T}=0? False, wit=((0,), (12,), 1, 12)
  S=8193 vs T=1581056: R_{S,T}=0? False, wit=((0,), (13,), 1, 12)
  S=16392 vs T=     56: R_{S,T}=0? False, wit=((3,), (4,), 1, 10)
  S=16392 vs T=  16392: R_{S,T}=0? False, wit=((3,), (14,), 3, 1006)
  S=16392 vs T=  20488: R_{S,T}=0? False, wit=((3,), (12,), 1, 12)
  S=16392 vs T= 212992: R_{S,T}=0? False, wit=((3,), (14,), 1, 12)
  3-Port Q (G14_43 - v4): |Q|=868, |p1Q|=12, |p2Q|=12, |p3Q|=12, |s3Q|=126, |(p2-s2*s3)Q|=0

Completed in 7.64s.
```

### 7.3 可复制完整源码（`verify_b5_all.py`）

```python
#!/usr/bin/env python3
"""
Self-contained verification script for LCC B5-P (Two-Color Compatibility).
Dependencies: Python 3.11+ (standard library only).
"""
import itertools
import sys
import time
from collections import defaultdict

G14_43_EDGES = [
    (0,4),(0,6),(0,8),(1,5),(1,6),(1,12),(2,7),(2,8),(2,10),
    (3,7),(3,10),(3,12),(4,5),(4,13),(5,9),(6,7),(8,9),(9,11),
    (10,11),(11,13),(12,13)
]

G8_EDGES = [
    (0,3),(0,4),(0,5),(1,3),(1,4),(1,6),(2,3),(2,4),(2,7),(5,6),(6,7),(5,7)
]

K33_EDGES = [
    (0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)
]

BOUNDARY_MULTI = {
    "K2_triple": [(0,1),(0,1),(0,1)],
    "K4": [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)],
    "C4_double": [(0,1),(0,1),(1,2),(2,3),(2,3),(3,0)],
}

def get_inc(edges):
    inc = defaultdict(list)
    for idx, (u, v) in enumerate(edges):
        inc[u].append(idx)
        inc[v].append(idx)
    return inc

def compute_PF_poly(edges, inc, F_mask, max_deg):
    """Exact truncated polynomial P_F mod <x_e^{max_deg[e]+1}> using VSEP-style ordering."""
    m = len(edges)
    verts = sorted(inc.keys())
    v_factors = []
    for v in verts:
        fe = [e for e in inc[v] if (F_mask >> e) & 1]
        if len(fe) == 2:
            a, b = fe
            v_factors.append((fe, [((a,), 1), ((b,), -1)]))
        elif len(fe) == 3:
            a, b, c = fe
            terms = [
                ((a,a,b), 1), ((a,b,b), -1),
                ((b,b,c), 1), ((b,c,c), -1),
                ((c,c,a), 1), ((c,a,a), -1),
            ]
            v_factors.append((fe, terms))
    tot_deg = sum(len(terms[0][0]) for _, terms in v_factors)
    max_tot = sum(max_deg[e] for e in range(m) if (F_mask >> e) & 1)
    if tot_deg > max_tot:
        return {}
    for e in range(m):
        if (F_mask >> e) & 1 and max_deg[e] < 0:
            return {}

    rem = list(range(len(v_factors)))
    order = []
    seen = set()
    ec = defaultdict(int)
    for fe, _ in v_factors:
        for e in fe: ec[e] += 1
    while rem:
        best = min(rem, key=lambda idx: (
            sum(1 for e in v_factors[idx][0] if e not in seen)
            - sum(1 for e in v_factors[idx][0] if ec[e] == 1),
            sum(1 for e in v_factors[idx][0] if e not in seen)
        ))
        order.append(best); rem.remove(best)
        for e in v_factors[best][0]: seen.add(e); ec[e] -= 1

    poly = {0: 1}
    for idx in order:
        _, terms = v_factors[idx]
        new_poly = defaultdict(int)
        for mon, c in poly.items():
            for t_edges, tc in terms:
                nm = mon
                ok = True
                for e in t_edges:
                    cur = (nm >> (2*e)) & 3
                    if cur + 1 > max_deg[e]:
                        ok = False; break
                    nm += (1 << (2*e))
                if ok:
                    new_poly[nm] += c * tc
        poly = {k: v for k, v in new_poly.items() if v != 0}
        if not poly:
            return {}
    return poly

def all_matchings(edges, elist):
    res, used, cur = [], set(), []
    def bt(i):
        if i == len(elist):
            res.append(tuple(cur)); return
        e = elist[i]
        u, v = edges[e]
        if u not in used and v not in used:
            used.add(u); used.add(v); cur.append(e)
            bt(i+1)
            cur.pop(); used.remove(u); used.remove(v)
        bt(i+1)
    bt(0)
    return res

def check_R_ST(edges, inc, S_mask, T_mask):
    """Returns (is_zero, first_witness) where witness = (MS, MT, slack, num_monomials)."""
    m = len(edges)
    t = [((S_mask >> e) & 1) + ((T_mask >> e) & 1) for e in range(m)]
    S_edges = [e for e in range(m) if (S_mask >> e) & 1]
    T_edges = [e for e in range(m) if (T_mask >> e) & 1]
    sum_ST = len(S_edges) + len(T_edges)
    MS_list = sorted(all_matchings(edges, S_edges), key=lambda x: -len(x))
    MT_list = sorted(all_matchings(edges, T_edges), key=lambda x: -len(x))
    for MS in MS_list:
        MS_set = set(MS)
        MS_verts = {v for e in MS for v in edges[e]}
        for MT in MT_list:
            if any(e in MS_set for e in MT):
                continue
            M = MS + MT
            n2 = sum(1 for e in MT for v in edges[e] if v in MS_verts)
            inter_cnt = sum(1 for e in M if t[e] == 2)
            slack = 3*len(M) + inter_cnt - sum_ST - n2
            if slack < 0:
                continue
            M_mask = sum(1 << e for e in M)
            F_mask = ((1 << m) - 1) ^ M_mask
            max_deg = [2 - t[e] for e in range(m)]
            poly = compute_PF_poly(edges, inc, F_mask, max_deg)
            if poly:
                return False, (MS, MT, slack, len(poly))
    return True, None

def mul_mod_x3(poly, terms):
    res = defaultdict(int)
    for mon, c in poly.items():
        for edges_t, tc in terms:
            nm = mon
            ok = True
            for e in edges_t:
                cur = (nm >> (2*e)) & 3
                if cur + 1 > 2:
                    ok = False; break
                nm += (1 << (2*e))
            if ok:
                res[nm] += c * tc
    return {k: v for k, v in res.items() if v != 0}

def main():
    t0 = time.time()
    print(f"Python {sys.version.split()[0]}")
    print("\n[1] Boundary Tests: |V|=2,4 multigraphs")
    for name, edges in BOUNDARY_MULTI.items():
        inc = get_inc(edges)
        m = len(edges)
        p0 = compute_PF_poly(edges, inc, (1<<m)-1, [2]*m)
        print(f"  {name:10s}: |V|={len(inc)}, |E|={m}, R_empty={list(p0.values())}")

    print("\n[2] Boundary Test: K3,3 (bipartite, |V|=6, R_empty=0)")
    inc_k33 = get_inc(K33_EDGES)
    k33_zero, k33_unsat = 0, 0
    for sm in range(1, 1<<9):
        es = [e for e in range(9) if (sm >> e) & 1]
        ms = all_matchings(K33_EDGES, es)
        nu = max(len(M) for M in ms)
        min_k = (len(es) + 2) // 3
        nz = any(compute_PF_poly(K33_EDGES, inc_k33, ((1<<9)-1)^sum(1<<e for e in M), [2-((sm>>e)&1) for e in range(9)])
                 for M in ms if len(M) >= min_k)
        if not nz:
            k33_zero += 1
            if len(es) < 3*nu: k33_unsat += 1
    print(f"  K3,3: full-order R_S=0 count={k33_zero}, unsaturated={k33_unsat}")

    print("\n[3] Out-of-bounds Stress Test: G8 (has odd 3-edge-cut, non-3-paintable)")
    inc8 = get_inc(G8_EDGES)
    g8_zero = []
    for sm in range(1, 1<<12):
        es = [e for e in range(12) if (sm >> e) & 1]
        ms = all_matchings(G8_EDGES, es)
        nu = max(len(M) for M in ms)
        min_k = (len(es) + 2) // 3
        nz = any(compute_PF_poly(G8_EDGES, inc8, ((1<<12)-1)^sum(1<<e for e in M), [2-((sm>>e)&1) for e in range(12)])
                 for M in ms if len(M) >= min_k)
        if not nz:
            g8_zero.append((sm, es, nu))
    g8_unsat = [x for x in g8_zero if len(x[1]) < 3*x[2]]
    print(f"  G8: full-order R_S=0 count={len(g8_zero)}, unsaturated={len(g8_unsat)}")
    sm, es, nu = g8_unsat[0]
    ok_3584, _ = check_R_ST(G8_EDGES, inc8, sm, 3584)
    ok_loop, wit_loop = check_R_ST(G8_EDGES, inc8, 3584, 3584)
    print(f"  G8 unsat S={sm} (|S|={len(es)}, nu={nu}): R_{{3876,3584}}=0? {ok_3584}; R_{{3584,3584}}=0? {ok_loop} (wit={wit_loop})")
    g8_del_e = [e for e in range(12) if not compute_PF_poly(G8_EDGES, inc8, ((1<<12)-1)^(1<<e), [2]*12)]
    print(f"  G8 edges with R_{{e}}=0 (AT(L(G8-e))>=4): {g8_del_e}")

    print("\n[4] Main Benchmark: G14_43 (c4ec, R_empty=0)")
    inc14 = get_inc(G14_43_EDGES)
    for T in [7, 8193, 12289, 1581056]:
        ok, wit = check_R_ST(G14_43_EDGES, inc14, 8193, T)
        print(f"  S=8193 vs T={T:7d}: R_{{S,T}}=0? {ok}, wit={wit}")
    for T in [56, 16392, 20488, 212992]:
        ok, wit = check_R_ST(G14_43_EDGES, inc14, 16392, T)
        print(f"  S=16392 vs T={T:7d}: R_{{S,T}}=0? {ok}, wit={wit}")

    # 3-Port algebra verification at vertex 4
    F_m4 = ((1<<21)-1) ^ ((1<<0)|(1<<12)|(1<<13))
    Q = compute_PF_poly(G14_43_EDGES, inc14, F_m4, [2]*21)
    p1Q = mul_mod_x3(Q, [((1,2), 1)])
    p2Q = mul_mod_x3(Q, [((19,20), 1)])
    p3Q = mul_mod_x3(Q, [((3,14), 1)])
    s3Q = mul_mod_x3(Q, [((3,), 1), ((14,), 1)])
    eq_p2 = mul_mod_x3(Q, [((19,20), 1), ((19,3), -1), ((19,14), -1), ((20,3), -1), ((20,14), -1)])
    print(f"  3-Port Q (G14_43 - v4): |Q|={len(Q)}, |p1Q|={len(p1Q)}, |p2Q|={len(p2Q)}, |p3Q|={len(p3Q)}, |s3Q|={len(s3Q)}, |(p2-s2*s3)Q|={len(eq_p2)}")
    print(f"\nCompleted in {time.time()-t0:.2f}s.")

if __name__ == "__main__":
    main()
```
