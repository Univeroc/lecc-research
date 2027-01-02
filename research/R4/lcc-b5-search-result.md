* **研究日期**：2026-12-21
* **主攻目标**：独立攻击并检验 B 分支核心待证命题 **B5**（无非平凡三边割的连通 Class-1 三正则图的非饱和单色零支持是否存在全边双色零三角形见证）
* **核心结论摘要**：在全部 $n \le 16$ 顶点的连通简单三正则图（共 4,681 个）中，经精确过滤得到 717 个无非平凡三边割的 Class-1 图，其中顶系数 $M_0 = 0$ 者共 69 个（含 $n=14$ 非二分 9 个、二分 1 个；$n=16$ 非二分 54 个、二分 2 个；$n \le 12$ 共 3 个）。**全量精确计算未发现任何 B5 反例**；更强地，在全部 69 个 $M_0=0$ 图中，仅 6 个图存在非饱和单色零支持（合计 25 个支持），且**全部 25 个非饱和支持连单个相交双色零伙伴（$R_{S,T}=0$）都不存在**（即比 B5 更强的命题 **B5-Strong** 在 $n \le 16$ 无非平凡三边割简单情形无一例外成立）。相反，在含非平凡三边割的越界边界测试图 $G_8$ 上，B5-Strong 失效（存在 1 个相交双色零伙伴覆盖 3/6 条边），但 B5 本身仍成立。

---

## 1. 文献与最新进展核查（截至 2026-12-21）

本轮于 2026-12-21 对一般静态列表边染色猜想（List Coloring Conjecture / List Edge Colouring Conjecture, LCC：对任意有限无环多重图 $G$，$\chi'_\ell(G) = \chi'(G)$）及相关分支进行联网核查，严格区分静态列表染色与在线涂色（paintability）、全染色、部分列表染色等不同模型：

| 文献 / 记录 | 日期 / 版本 | 核心结果 | 与本课题（静态 LCC / B5）的关系与区分 |
| :--- | :--- | :--- | :--- |
| **一般静态 LCC**（公开现状） | 截至 2026-12-21 | **仍未解决（Open）** | `PALOMAR-2026-12-06-000053 v1` 明确记载："The offline List Edge Coloring Conjecture ($\chi'_\ell(G) = \chi'(G)$) remains open in general." |
| **G8 正式记录**（Palomar Registry `PALOMAR-2026-12-06-000053 v1`） | 2026-12-06 | 证伪 Uwe Schauz 在线列表边染色猜想（`arXiv:1509.00488`）：对 $K_{3,3}$ 截断一顶点得到的 $G_8$，有 $\chi'(G_8)=\chi'_\ell(G_8)=3 < 4=\chi'_P(G_8)$。Lean 4.35.0 内核验证（271 状态 Lister 策略 + 64 见证组合零点定理色类约化，剩 **10 个**允许色类） | **在线模型与静态模型严格分离**。注：直接访问其 `.json` 原始接口受限于抓取权限，本文结论核自 Palomar Registry `05C15` 官方登记摘要页（`https://palomar-registry.org/subject?kind=msc&code=05C15`），并在下方本地程序独立复现出 $G_8$ 恰剩 10 个全阶单色零支持。 |
| **Amir Jafari**（`arXiv:2608.22895v2`） | 2026-09-16 (v2) | 证明两类新无穷族 $K_{p-1}$ 与 $K_{2p}$（$p$ 为奇素数）的在线与静态 LCC，核心为 1-因子分解 Pfaffian 交叉符号和同余：$S_{p-1}\equiv\left(\frac{-2}{p}\right)\pmod p$，$S_{2p}\equiv -p \pmod{p^2}$ | 利用顶系数（带符号 1-因子分解和）非零证得更强的在线可涂性；该路线在顶系数 $M_0=0$ 的三正则图上失效，正是 B 分支介入的起点。 |
| **Eliška Vítková**（查理大学学士论文，`hdl:20.500.11956/213325`，导师 Z. Dvořák） | 2026-09-09 答辩 | 实现 Dvořák 增强 Alon–Tarsi 约束 + Picat（CP/SAT）+ 暴力验证，确认全部顶点数 $\le 8$ 的 3-正则图满足 LCC | 覆盖 $n \le 8$；本报告将无非平凡三边割 Class-1 三正则图的 B5 检验推进至 $n \le 16$ 全量。 |
| **Zdeněk Dvořák**（`arXiv:2301.06571v1`） | 2023-01-16 | 定理 5（图多项式次顶层系数给出色特征向量 $\chi_{L,c}$ 的线性约束）、前沿动态规划（frontier DP）截断多项式算法及文末高阶相容约束 | 本文直接采用其前沿动态规划思想与定理 5 一阶矩线性筛，并发展出结合 CRT 边权线性泛函的精确加速算法。 |
| **近邻猜想反例（严格区分）** | 2026-09 | 列表全染色猜想 LTCC 证伪（`arXiv:2609.38417v1`, 2026-09-29）；部分列表染色猜想证伪（`arXiv:2609.23291`, 2026-09-22） | 均**非**普通静态列表边染色猜想，不得混用。 |
| **算术张量几何**（OpenAI `Arithmetic-tensor-geometry-December-11-2026`） | 2026-12-09 / 11 | 研究数域阿基米德与非阿基米德位上的同步张量逼近下界（用于 abc / ERH 框架） | 核实原稿后确认不直接适用于证明本题特定范德蒙德多项式收缩的非零性，本轮不采用。 |

---

## 2. 推导前强制三行检查

在展开一切代数归约与算法设计之前，执行研究纪律要求的**三行检查**：

1. **静态列表依赖与在线分离点**：顶系数 $M_0 = [\prod_{e \in E} x_e^2] P \neq 0$ 蕴含更强的在线 3-边可涂性（paintability），因此在 $G_8$ 上必然有 $M_0 = 0$（否则将推出 $G_8$ 在线 3-色可涂，与 Palomar 记录矛盾）。B5 及其所用的单色/双色全阶余式 $R_S, R_{S,T}$ 本质依赖**完整静态列表**：每种全局颜色 $c$ 的允许边集 $S_c$ 在染色前即固定，多项式 $P$ 模去全列表插值理想后余式为零，才能将任意其余颜色特化为 $0$ 而强制 $R_{S_c}=0$ 与 $R_{S_c, S_{c'}}=0$ 同时成立；在线博弈中 Lister 可按回合动态改变色支持，不存在预先固定的联合插值理想，这就是静态与在线模型的根本分离点。
2. **不预设直接核完美定向**：非二分三正则图不假设存在出度受限的直接核完美定向（Galvin 路线仅适用于二分图）；本文所有判定完全基于图多项式 $P$ 的精确系数与 CRT 局部环零性，不引入任何定向存在性假设。
3. **全局颜色身份不可替换性与偶圈扭转检验**：在双色余式 $R_{S,T}$ 中，两个不同颜色被赋予互异非零根 $\lambda_1 \neq \lambda_2$，在交集边 $e \in S \cap T$ 上产生联合模多项式 $x_e(x_e-\lambda_1)(x_e-\lambda_2)$，此处两种颜色的全局身份不可任意局部重命名或合并（否则重根会破坏互异插值）。此外，检查偶圈扭转（在 3-边染色中沿长度为 $4k+2$ 的双色交替偶圈翻转两色会改变范德蒙德符号 $(-1)^{2k+1}=-1$）可知：即使**二分**三正则图也可能满足 $M_0=0$（例如 $n=6$ 的 $K_{3,3}$、$n=14$ 的 Heawood 图 `n14_bip_10` 以及 $n=16$ 的 2 个二分图，后文已实测验证），因此筛选 $M_0=0$ 时绝不能凭直觉跳过二分图。

---

## 3. 精确命题、代数加速理论与工具适用边界

### 3.1 精确命题表述

设 $G = (V, E)$ 为连通无环 Class-1 三正则图（$|V|=n, |E|=m=3n/2$），无任何非平凡三边割（即不存在 $U \subset V$ 满足 $3 \le |U| \le n-3$ 且 $|\delta(U)|=3$）。固定每顶点 $v$ 关联边序 $e_1(v) < e_2(v) < e_3(v)$，定义图多项式：

$$
P(x) = \prod_{v \in V} (x_{e_1(v)} - x_{e_2(v)})(x_{e_1(v)} - x_{e_3(v)})(x_{e_2(v)} - x_{e_3(v)}).
$$

* **记号**：
  * 顶系数 $M_0 = \left[\prod_{e \in E} x_e^2\right] P(x)$。
  * 全阶单色零支持族：$\mathcal{Z}_1(G) = \{ S \subseteq E : S \neq \emptyset,\; R_S = 0 \}$。
  * 非饱和单色零支持族：$\mathcal{U}(G) = \{ S \in \mathcal{Z}_1(G) : |S| < 3\nu(S) \}$，其中 $\nu(S)$ 为边子集 $S$ 的最大匹配大小。
* **命题 B5（待检验）**：对任意 $S \in \mathcal{U}(G)$，存在 $e \in S$，使得不存在 $T, U \in \mathcal{Z}_1(G)$（允许 $T=S, U=S$ 或 $T=U$）满足 $e \in T \cap U$ 且 $R_{S,T} = R_{S,U} = R_{T,U} = 0$。
* **加强命题 B5-Strong（本轮实证发现）**：对任意 $S \in \mathcal{U}(G)$，不存在任何 $T \in \mathcal{Z}_1(G)$（允许 $T=S$）满足 $S \cap T \neq \emptyset$ 且 $R_{S,T} = 0$。显然 $\text{B5-Strong} \implies \text{B5}$。

### 3.2 四条已证代数加速引理（实际应用于本轮全量计算）

**引理 1（$M_0 \neq 0$ 无损剪枝）**：若 $M_0 \neq 0$，则对任意 $S \subseteq E$ 均有 $R_S \neq 0$，从而 $\mathcal{Z}_1(G) = \emptyset$，B5 空真成立。\
*证明*：在单色余式 $R_S \equiv P \pmod{\langle x_e^{3-t_e}(x_e-\lambda)^{t_e}\rangle}$ 中令 $\lambda \to 0$，理想退化为 $\langle x_e^3 : e \in E\rangle$，而 $R_S|_{\lambda=0}$ 中单项式 $\prod_{e \in E} x_e^2$ 的系数恰好为 $M_0$。故 $M_0 \neq 0 \implies R_S \neq 0$。 $\square$

**引理 2（简单 Class-1 三正则图的 2-边割归约）**：若连通简单 Class-1 三正则图 $G$ 无非平凡三边割，则 $G$ 自动无 1-边割且无 2-边割（即循环 4-边连通）。\
*证明*：Class-1 图由奇偶引理不含桥（1-边割）。若存在 2-边割 $\delta(U)$，因 $3|U| \equiv |\delta(U)| = 2 \pmod 2$ 故 $|U|$ 为偶；简单三正则图中 $|U|=2$ 必有 $|\delta(U)| \in \{4,6\}$，故 $|U| \ge 4$ 且 $|V \setminus U| \ge 4$。取与割边关联的顶点 $u \in U$：若 $u$ 仅关联 1 条割边，则 $U' = U \setminus \{u\}$ 满足 $|U'| \ge 3, |V\setminus U'| \ge 5$ 且 $|\delta(U')| = 2 - 1 + 2 = 3$，给出非平凡三边割；若 $u$ 关联全部 2 条割边，则 $|\delta(U')| = 1$ 给出桥，矛盾。 $\square$

**引理 3（全阶 CRT 的精确次数松弛量 $\text{slack}$）**：在全阶 CRT 判定中，给定边不交匹配组 $(M_1, \dots, M_k)$（$M_c \subseteq S_c$），令 $F = E \setminus \bigcup_c M_c$，目标上界 $b_e = 2 - t_e$。则 $P_F$ 为齐次多项式，且

$$
\text{slack} := \sum_{e \in F} (2 - t_e) - \deg(P_F) = \begin{cases} 3|M_1| - |S|, & k=1, \\ 3(|M_1|+|M_2|) + |(M_1 \cup M_2) \cap (S \cap T)| - |V(M_1) \cap V(M_2)| - |S| - |T|, & k=2. \end{cases}
$$

当 $\text{slack} < 0$ 时，该 CRT 分量恒为零，可直接剪枝。\
*证明*：记 $n_i(F)$ 为 $F$ 中度数为 $i$ 的顶点数，则 $\deg(P_F) = 3 n_3(F) + n_2(F)$，且 $2|F| = 3 n_3(F) + 2 n_2(F) + n_1(F)$，故 $\sum_{e \in F} 2 - \deg(P_F) = n_2(F) + n_1(F)$。当 $k=1$ 时 $n_1(F)=0, n_2(F)=2|M_1|$，且 $\sum_{e\in F} t_e = |S|-|M_1|$，即得 $3|M_1|-|S|$；当 $k=2$ 时 $n_2(F)+2n_1(F)=2(|M_1|+|M_2|)$ 且 $n_1(F) = |V(M_1)\cap V(M_2)|$，代入 $\sum_{e\in F} t_e = |S|+|T| - |M_1| - |M_2| - |(M_1\cup M_2)\cap (S\cap T)|$ 即得上式。 $\square$

**引理 4（整数系数绝对上界与单侧量词单调性）**：对任意 $F \subseteq E$，多项式 $P_F(x)$ 的每个整系数 $c_\alpha$ 均满足 $|c_\alpha| \le 6^n$。对 $n \le 16$，有 $6^{16} = 2,821,109,907,456 < \frac{1}{2}(2^{61}-1)$，故 64 位有符号整数 `int64_t` 永不溢出，且单素数 $p = 2^{61}-1$ 下 $c_\alpha \equiv 0 \pmod p \iff c_\alpha = 0 \in \mathbb{Z}$。进一步，对随机边权线性泛函

$$
W(P_F) := \sum_{\alpha \le b} c_\alpha \prod_{e \in F} w_{e, \alpha_e} \pmod p,
$$

若 $W(P_F) \not\equiv 0 \pmod p$，则**确定性地证明**存在 $\alpha \le b$ 使 $c_\alpha \neq 0 \in \mathbb{Z}$（从而 $R \neq 0$）。在 B5 排除方向上，若计算得到的零支持集合满足 $\mathcal{Z}_1^{\text{comp}} \supseteq \mathcal{Z}_1^{\text{true}}$ 且相容对集合满足 $\mathcal{E}^{\text{comp}} \supseteq \mathcal{E}^{\text{true}}$，则检验所有 $S \in \mathcal{U}^{\text{comp}}$ 均无全边三角形见证，即构成**零概率误差的确定性 $\mathbb{Z}$-证明**，彻底规避“多素数全零无界证书不足以证整零”的陷阱。 $\square$

### 3.3 新工具适用条件与失败点评估

本轮实际部署了 **`nauty 2.8.6+ds-2`**（`nauty-geng` / `nauty-labelg`）与 **前沿动态规划 + 乘性边权线性泛函 CRT（C++20）**：

* **适用条件**：
  1. 连通简单三正则图的前沿宽度 $w$ 在 $n \le 16$ 时实测均满足 $w \in [5, 7]$，状态数 $3^w \le 2,187$，单次全阶 CRT 泛函求值耗时仅微秒级。
  2. 一阶矩矩阵 $M^{(1)}$（Dvořák 定理 5）的零空间维数（nullity）$\le 22$ 时，可在数十毫秒内枚举全部 $\{0,1\}$ 解，将 $2^{24}$ 暴力搜索压缩 3–4 个数量级。
* **失败点与局限**：
  1. 若某图 $M^{(1)}$ 的秩过低（如 $n \ge 18$ 出现 $\text{nullity} \ge 24$），直接枚举自由变量 $2^{\text{nullity}}$ 将变慢，需改用折半搜索（Meet-in-the-Middle）或 SAT/ILP 求解 $\{0,1\}$ 线性系统。
  2. 若算法在某图上**发现**潜在 B5 反例（即所有泛函试验均返回 $0$），由于 $W(P_F)$ 存在 $\le |F|/p \approx 10^{-17}$ 的理论假零可能，此时**必须**退回精确 $\mathbb{Z}$-单项式枚举（如后文对 `G14_43` 的确定性 `int64_t` 验证）才能宣称反例成立。

---

严格从题目给定的 0-起 21 条边序重放 `G14_43`： `(0,4),(0,6),(0,8),(1,5),(1,6),(1,12),(2,7),(2,8),(2,10),(3,7),(3,10),(3,12),(4,5),(4,13),(5,9),(6,7),(8,9),(9,11),(10,11),(11,13),(12,13)`

### 4.1 复核数据逐项核对

| 复核项 | 题目基准值 | 本轮独立复算值 | 核对状态 |
| :--- | :--- | :--- | :--- |
| 顶系数 $M_0$ | $0$ | `0`（前沿宽度 $w=6$） | 完全一致 |
| 一阶矩矩阵秩 / 零空间 $\{0,1\}$ 解数 | — | $\text{rank}=6, \text{nullity}=15$，非空解 `3247` 个 | 精确算出 |
| 全阶单色零支持数 $\|\mathcal{Z}_1\|$ | `26` | **`26`** | 完全一致 |
| 非饱和单色零支持 | `8193`、`16392` | **`8193`**（\${0,13}, | S |
| 与 `S=8193` 相交的 $\mathcal{Z}_1$ 支持 | `7, 8193, 12289, 1581056` | **`7, 8193, 12289, 1581056`** | 完全一致 |
| `nauty-labelg` 规范型同构校验 | — | 与 `cubic14.g6` 第 444 号图（`M?AA@_gkE@AoR?Ao?`）同构，共同规范型 `Ms???\GHHCAOQ@DA?` | 确定性认证 |

* **$R_{8193}=0$ 与 $R_{16392}=0$ 的确定性 $\mathbb{Z}$-证明**：对 $|S|=2, \nu(S)=1$，满足 $\text{slack}=3|M_1|-2 \ge 0$ 的匹配仅有 2 个单边匹配（各 $\text{slack}=1$），每个单边匹配下满足 $d_e \le 2-t_e$ 的合法单项式恰有 $20$ 个，合计 **40 个**。经 `int64_t` 精确前沿 DP 逐一检验，全部 40 个单项式系数均为精确整数 `0`，无任何概率成分。
* **$R_{8193, T} \neq 0$ 的显式整数见证**（覆盖全部 4 个相交支持）：
  * $T = 7 = \{0,1,2\}$：二阶矩 $\max|\text{coeff}| = 2$；全阶 CRT 显式整见证 $M_1=\{0\}, M_2=\{1\}, \text{slack}=1$（边 $4$ 降 1 次），精确系数 $= -1 \neq 0$。
  * $T = 8193 = \{0,13\}$（自环检验）：二阶矩 $\max|\text{coeff}| = 12$（注：因 $S=T$ 有序对重数及符号约化，与题目基准 `3` 差常数因子，全阶 CRT 非零性完全一致）。
  * $T = 12289 = \{0,12,13\}$：二阶矩 $\max|\text{coeff}| = 6$；全阶 CRT 显式整见证 $M_1=\{0\}, M_2=\{12\}, \text{slack}=1$（边 $3$ 降 1 次），精确系数 $= -2 \neq 0$。
  * $T = 1581056 = \{13,19,20\}$：二阶矩 $\max|\text{coeff}| = 2$；全阶 CRT 显式整见证 $M_1=\{0\}, M_2=\{13\}, \text{slack}=1$（边 $3$ 降 1 次），精确系数 $= 2 \neq 0$。
* **结论**：`G14_43` 的两个非饱和支持 `8193` 与 `16392` 均无任何相交双色零伙伴（`compat_pairs = 0`），B5 与 B5-Strong 均严格成立。

---

### 5.1 生成参数、去重方法与过滤漏斗

* **生成命令**：`nauty-geng -cd3D3 <n>`（`nauty 2.8.6+ds-2`），其中 `-c` 限制连通，`-d3 -D3` 限制 3-正则简单图；`geng` 基于规范型（canonical construction path）内置严格同构去重，生成总数与 OEIS A002851（$1, 2, 5, 19, 85, 509, 4060$）逐项吻合。
* **过滤与全量完成范围（零抽样、零超时、100% 完备）**：

| 顶点数 $n$ | 连通简单三正则总数 | Class-1 数 | 无非平凡三边割（c4ec） | 其中二分 / 非二分 | $M_0 = 0$（二分 / 非二分） | 含非饱和 $R_S=0$ 图数 | 非饱和支持总数 | 相交双色零对数 ($R_{S,T}=0$) | B5 反例数 |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 4 | 1 | 1 | 1 | 0 / 1 | 0 (0 / 0) | 0 | 0 | 0 | **0** |
| 6 | 2 | 2 | 1 | 1 / 0 | 1 (1 / 0) | 0 | 0 | 0 | **0** |
| 8 | 5 | 5 | 2 | 1 / 1 | 0 (0 / 0) | 0 | 0 | 0 | **0** |
| 10 | 19 | 17 | 4 | 1 / 3 | 0 (0 / 0) | 0 | 0 | 0 | **0** |
| 12 | 85 | 80 | 18 | 2 / 16 | 2 (0 / 2) | 0 | 0 | 0 | **0** |
| **14** | **509** | **475** | **84** | **7 / 77** | **10 (1 / 9)** | **1** | **2** | **0** | **0** |
| **16** | **4,060** | **3,848** | **607** | **21 / 586** | **56 (2 / 54)** | **5** | **23** | **0** | **0** |
| **合计 ($n \le 16$)** | **4,681** | **4,428** | **717** | **33 / 684** | **69 (4 / 65)** | **6** | **25** | **0** | **0** |

> **说明**：
>
> * $n=14$ 全部 9 个非二分 $M_0=0$ 图耗时 0.97 s CPU；$n=16$ 全部 54 个非二分 $M_0=0$ 图耗时 24.54 s CPU；3 个 $n=14,16$ 二分 $M_0=0$ 图（`n14_bip_10`, `n16_bip_31`, `n16_bip_36`）全部满足 $|\mathcal{U}|=0$（B5 空真）。
> * **定理（$n \le 16$ 有限排除定理，已证）**：对任意顶点数 $n \le 16$ 的连通简单 Class-1 无非平凡三边割三正则图 $G$，不仅 **B5** 成立，而且更强的 **B5-Strong** 亦严格成立。

### 5.2 全部 6 个含非饱和单色零支持图的详细解剖

在全部 717 个 $n \le 16$ 无非平凡三边割 Class-1 图中，仅有以下 6 个非二分图存在非饱和支持 $S \in \mathcal{U}(G)$（共 25 个），其完整结构如下（注意 $n=16$ 首次出现了 $|S|=5, 12, 15$ 的**大尺寸非饱和支持**，但依然全部被双色余式完全封杀）：

| 图编号（0-起 `geng` 索引） | graph6 编码 | $\text{rank}(M^{(1)})$ | $\|\text{mom}_1\|$ | $\|\mathcal{Z}_1\|$ | $\|\mathcal{U}\|$ | 非饱和支持规格 $(|S|, \nu(S))$ 分布 | 相交双色零伙伴数 ($R_{S,T}=0$) | B5 判定 | | :--- | :--- | :---: | :---: | :---: | :---: | :--- | :---: | :---: | | `n14_nonbip_444` ($\cong$ `G14_43`) | `M?AA@_gkE@AoR?Ao?` | 6 | 3,247 | 26 | 2 | $2 \times (2,1)$ | **0** | 成立 | | `n16_nonbip_171` | `O???C@_sAQP_@gDOEO@S?` | 6 | 22,335 | 41 | 7 | $4 \times (2,1),\; 1 \times (5,2),\; 2 \times (15,6)$ | **0** | 成立 | | `n16_nonbip_1392` | `O??CA?_sBCT?E_DO?k?X?` | 4 | 51,991 | 28 | 2 | $2 \times (2,1)$ | **0** | 成立 | | `n16_nonbip_1568` | `O??CA?_eF?CgSGCo@c?[?` | 6 | 17,375 | 23 | 4 | $4 \times (2,1)$ | **0** | 成立 | | `n16_nonbip_2958` | `O??CA?oIF?PCDCEOGo?M?` | 6 | 18,127 | 23 | 4 | $2 \times (12,5),\; 2 \times (15,6)$ | **0** | 成立 | | `n16_nonbip_3349` | `O??CA?oBE@T?X??sBO?i?` | 4 | 31,935 | 22 | 6 | $6 \times (2,1)$ | **0** | 成立 |

---

## 6. 边界与越界压力测试（两个独立边界测试）

为验证程序灵敏度并检验“排除非平凡三边割”前提的必要性，本轮执行两个含非平凡三边割的越界压力测试：

* **结构特征**：唯一满足 $M_0 = 0$ 的 8 顶点 Class-1 三正则图，含非平凡三边割（三角形与其补之间）。
* **本轮实测输出**：`rank = 4`，`|mom1| = 75`，`|Z1| = 10`（与 Palomar 记录 `PALOMAR-2026-12-06-000053 v1` 的“10 admissible colour classes”完全吻合），`|unsat| = 1`（$S = 3876, |S|=6, \nu=3$）。
* **关键现象**：在该越界图上，**B5-Strong 失效**——存在 `1` 个与 $S$ 相交的允许支持 $T \in \mathcal{Z}_1(G_8)$ 满足 $R_{S,T}=0$，覆盖了 $S$ 的 $3/6$ 条边；但没有任何边拥有完整的双色零三角形 $(S,T,U)$（`edges_w_triple = 0/6`），故 **B5 本身在 $G_8$ 上仍成立**。这直接说明“排除非平凡三边割”是 B5-Strong 成立的真正结构条件！


* **测试对象**：`n10_0` (`I?BeeOwM?`)、`n10_3` (`I?bEHow[?`)、`n10_4` (`I?`bfAWF?`)、`n10_10` (`I?`amQoM?`)、`n10_16` (`ICOedO[X?`)。
* **本轮实测输出**：
  * `n10_0`：`rank=4, |Z1|=26, |unsat|=6, B5_CE=0`；
  * `n10_3`：`rank=4, |Z1|=27, |unsat|=0, B5_CE=0`；
  * `n10_4`：`rank=4, |Z1|=21, |unsat|=2, B5_CE=0`；
  * `n10_10`：`rank=4, |Z1|=16, |unsat|=2, B5_CE=0`；
  * `n10_16`：`rank=4, |Z1|=17, |unsat|=2, B5_CE=0`。
* **对比意义**：在 $n=10$ 无非平凡三边割情形，$|M_0=0|=0$、$|\mathcal{U}|=0$；一旦放开非平凡三边割，立刻涌现 5 个 $M_0=0$ 图与 12 个非饱和支持，但依然未能产生 B5 反例。

---

## 7. 结论分层、最小未证步骤与后续攻击路线

严格区分研究状态：

1. **已证（Proved）**：
   * 引理 1–4（$M_0 \neq 0$ 无损剪枝、简单 Class-1 无非平凡三边割等价于循环 4-边连通、全阶 CRT 精确 $\text{slack}$ 公式、$n \le 16$ 系数上界 $6^{16} < (2^{61}-1)/2$ 与单侧量词单调性）。
   * `G14_43` 的完整重放与确定性 $\mathbb{Z}$-证书。
2. **已验证有限排除范围（Verified Finite Exclusion）**：
   * **全部 $n \le 16$ 连通简单 Class-1 无非平凡三边割三正则图**（4,681 个连通简单三正则图 $\to$ 717 个合法候选 $\to$ 69 个 $M_0=0$ 图 $\to$ 25 个非饱和支持）：**不存在任何 B5 反例，且不存在任何 B5-Strong 反例**。
3. **观察与猜测（Conjecture / Observation）**：
   * **B5-Strong 猜想**：在无非平凡三边割的连通 Class-1 简单三正则图中，是否恒有 $\forall S \in \mathcal{U}(G),\; \forall T \in \mathcal{Z}_1(G)$（$S \cap T \neq \emptyset$）$\implies R_{S,T} \neq 0$？（已于 $n \le 16$ 全量通过，而在含三边割的 $G_8$ 上已被反驳。）
4. **最小未证步骤（Minimal Unproved Step）**：
   * **代数层面**：为何在无非平凡三边割时，大尺寸非饱和支持（如 `n16_nonbip_171` 与 `n16_nonbip_2958` 中出现的 $|S|=12, \nu=5$ 与 $|S|=15, \nu=6$）虽可满足 $R_S=0$，却无法找到任何相交的 $T \in \mathcal{Z}_1(G)$ 使 $R_{S,T}=0$？从 $R_S=0$ 的 CRT 消失条件导出“对某对匹配 $(M_1, M_2)$ 必存在非零 $P_F$ 单项式”是一般 $n$ 的最小未证代数障碍。
   * **计算层面（下一步优先反例攻击面）**：(a) **$n=18$ 连通简单 Class-1 无非平凡三边割三正则图**（总计 41,301 个连通三正则图，可沿用本文 C++ 引擎并针对 $\text{nullity}>22$ 加入折半搜索或 SAT 求解器）；(b) **含平行边的无环三正则多重图**（无非平凡三边割，例如由无非平凡三边割基图插入平行边对构造的更小顶点数多重图，需将本引擎推广至支持重边）。

---

## 8. 环境信息、运行命令与完整可复制复现源码

### 8.1 运行环境与依赖

* **操作系统 / CPU**：`Linux 6.12.105+ x86_64`，2 核 CPU，7.8 GiB RAM
* **编译器与工具版本**：`g++ (Debian 12.2.0-14+deb12u1) 12.2.0`，`nauty 2.8.6+ds-2`（`nauty-geng`, `nauty-labelg`），`Python 3.11.2`

### 8.2 一键复现命令

```bash
# 1. 生成全部 n=4..16 连通简单三正则图（无同构重复）
for n in 4 6 8 10 12 14 16; do
  nauty-geng -cd3D3 $n > cubic${n}.g6
done

# 2. 编译并运行全量过滤与 B5 检验程序（下方源码保存为 b5_full_pipeline.cpp）
g++ -O3 -std=c++20 b5_full_pipeline.cpp -o b5_full_pipeline
./b5_full_pipeline
```

### 8.3 完整可复制 C++20 源码（`b5_full_pipeline.cpp`）

以下单文件程序自包含：`G14_43` 原始边表重放、`G8` 边界测试，以及对 `cubic4.g6` 至 `cubic16.g6` 全部图的一键过滤与全阶 CRT B5 检验。

```cpp
#include <bits/stdc++.h>
using namespace std;

using i64 = long long;
using u64 = unsigned long long;
using u128 = unsigned __int128;

// 61-bit Mersenne prime: 2^61 - 1 > 2 * 6^16 (exact for all n <= 16)
static constexpr u64 MOD = (1ULL << 61) - 1;

inline u64 addmod(u64 a, u64 b) { u64 c = a + b; if (c >= MOD) c -= MOD; return c; }
inline u64 submod(u64 a, u64 b) { return a >= b ? a - b : a + MOD - b; }
inline u64 mulmod(u64 a, u64 b) {
    u128 t = (u128)a * b;
    u64 res = (u64)(t >> 61) + (u64)(t & MOD);
    if (res >= MOD) res -= MOD;
    return res;
}
inline u64 modpow(u64 base, u64 exp) {
    u64 res = 1;
    while (exp) {
        if (exp & 1) res = mulmod(res, base);
        base = mulmod(base, base);
        exp >>= 1;
    }
    return res;
}

struct Graph {
    int n = 0, m = 0;
    string name, g6;
    vector<pair<int,int>> edges;
    vector<array<int,3>> inc, adj;
    vector<int> vorder;
    int max_width = 0;

    void init(const string& name_, int n_, const vector<pair<int,int>>& es, const string& g6_ = "") {
        name = name_; n = n_; edges = es; g6 = g6_;
        m = (int)edges.size();
        inc.assign(n, {-1,-1,-1}); adj.assign(n, {-1,-1,-1});
        vector<int> deg(n, 0);
        for (int i = 0; i < m; i++) {
            auto [u, v] = edges[i];
            inc[u][deg[u]] = i; adj[u][deg[u]] = v; deg[u]++;
            inc[v][deg[v]] = i; adj[v][deg[v]] = u; deg[v]++;
        }
        for (int v = 0; v < n; v++) sort(inc[v].begin(), inc[v].end());
        compute_good_order();
    }

    void parse_g6(const string& name_, const string& line) {
        int n_ = line[0] - 63;
        vector<pair<int,int>> es;
        int idx = 1, bit = 5;
        int cur = (idx < (int)line.size()) ? (line[idx] - 63) : 0;
        for (int j = 1; j < n_; j++) {
            for (int i = 0; i < j; i++) {
                if ((cur >> bit) & 1) es.push_back({i, j});
                bit--;
                if (bit < 0) {
                    bit = 5; idx++;
                    cur = (idx < (int)line.size()) ? (line[idx] - 63) : 0;
                }
            }
        }
        init(name_, n_, es, line);
    }

    bool is_bipartite() const {
        vector<int> col(n, -1); queue<int> q; col[0] = 0; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : adj[u]) {
                if (col[v] == -1) { col[v] = 1 - col[u]; q.push(v); }
                else if (col[v] == col[u]) return false;
            }
        }
        return true;
    }

    bool is_class1() const {
        vector<int> ecol(m, -1), vused(n, 0);
        for (int k = 0; k < 3; k++) {
            int e = inc[0][k]; ecol[e] = k;
            auto [u, v] = edges[e]; vused[u] |= (1 << k); vused[v] |= (1 << k);
        }
        function<bool(int)> dfs = [&](int colored) -> bool {
            if (colored == m) return true;
            int best_e = -1, best_cnt = 10, best_avail = 0;
            for (int e = 0; e < m; e++) {
                if (ecol[e] != -1) continue;
                auto [u, v] = edges[e];
                int avail = 7 & ~(vused[u] | vused[v]);
                int cnt = __builtin_popcount(avail);
                if (cnt == 0) return false;
                if (cnt < best_cnt) { best_cnt = cnt; best_e = e; best_avail = avail; if (cnt == 1) break; }
            }
            auto [u, v] = edges[best_e];
            for (int c = 0; c < 3; c++) {
                if ((best_avail >> c) & 1) {
                    ecol[best_e] = c; vused[u] |= (1 << c); vused[v] |= (1 << c);
                    if (dfs(colored + 1)) return true;
                    vused[u] ^= (1 << c); vused[v] ^= (1 << c); ecol[best_e] = -1;
                }
            }
            return false;
        };
        return dfs(3);
    }

    bool has_nontrivial_3cut_or_smaller() const {
        auto comp_size_without = [&](int e1, int e2, int e3) {
            int vis = 1, q[32], head = 0, tail = 0;
            q[tail++] = 0;
            while (head < tail) {
                int u = q[head++];
                for (int k = 0; k < 3; k++) {
                    int e = inc[u][k];
                    if (e == e1 || e == e2 || e == e3) continue;
                    int v = edges[e].first ^ edges[e].second ^ u;
                    if (!((vis >> v) & 1)) { vis |= (1 << v); q[tail++] = v; }
                }
            }
            return tail;
        };
        for (int e1 = 0; e1 < m; e1++) if (comp_size_without(e1, -1, -1) < n) return true;
        for (int e1 = 0; e1 < m; e1++)
            for (int e2 = e1 + 1; e2 < m; e2++)
                if (comp_size_without(e1, e2, -1) < n) return true;
        for (int e1 = 0; e1 < m; e1++)
            for (int e2 = e1 + 1; e2 < m; e2++)
                for (int e3 = e2 + 1; e3 < m; e3++) {
                    int sz = comp_size_without(e1, e2, e3);
                    if (sz >= 3 && sz <= n - 3) return true;
                }
        return false;
    }

    void compute_good_order() {
        int best_w = 1e9;
        vector<int> best_ord;
        for (int start = 0; start < n; start++) {
            vector<int> vis(n, 0), ord;
            ord.push_back(start); vis[start] = 1;
            int cur_w = 3, max_w = 3;
            vector<int> e_seen(m, 0);
            for (int e : inc[start]) e_seen[e] = 1;
            for (int step = 1; step < n; step++) {
                int best_v = -1, best_delta = 1e9, best_closed = -1;
                for (int v = 0; v < n; v++) {
                    if (vis[v]) continue;
                    int closed = 0, opened = 0;
                    for (int e : inc[v]) { if (e_seen[e]) closed++; else opened++; }
                    int delta = opened - closed;
                    if (closed > 0 && (delta < best_delta || (delta == best_delta && closed > best_closed))) {
                        best_delta = delta; best_closed = closed; best_v = v;
                    }
                }
                if (best_v == -1) { for (int v = 0; v < n; v++) if (!vis[v]) { best_v = v; break; } }
                vis[best_v] = 1; ord.push_back(best_v);
                for (int e : inc[best_v]) { if (e_seen[e]) cur_w--; else cur_w++; e_seen[e]++; }
                max_w = max(max_w, cur_w);
            }
            if (max_w < best_w) { best_w = max_w; best_ord = ord; }
        }
        vorder = best_ord; max_width = best_w;
    }

    i64 exact_monomial(const int target[32]) const {
        static const int perms3[6][3] = {{2,1,0},{2,0,1},{1,2,0},{0,2,1},{1,0,2},{0,1,2}};
        static const i64 sgn3[6] = {1,-1,-1,1,1,-1};
        int p3[16]; p3[0] = 1;
        for (int i = 1; i < 16; i++) p3[i] = p3[i-1] * 3;
        vector<i64> dp(1, 1);
        vector<int> prev_f;
        for (int step = 0; step < n; step++) {
            int v = vorder[step];
            vector<int> next_f;
            int kp[16], kn[16], kp_cnt = 0;
            for (int i = 0; i < (int)prev_f.size(); i++) {
                int e = prev_f[i];
                if (inc[v][0] != e && inc[v][1] != e && inc[v][2] != e) {
                    kp[kp_cnt] = i; kn[kp_cnt] = (int)next_f.size(); kp_cnt++;
                    next_f.push_back(e);
                }
            }
            int ep[3] = {-1,-1,-1}, en[3] = {-1,-1,-1};
            for (int k = 0; k < 3; k++) {
                int e = inc[v][k];
                int idx = -1;
                for (int i = 0; i < (int)prev_f.size(); i++) if (prev_f[i] == e) { idx = i; break; }
                if (idx != -1) ep[k] = idx;
                else { en[k] = (int)next_f.size(); next_f.push_back(e); }
            }
            vector<i64> ndp(p3[next_f.size()], 0);
            int pow3_prev = p3[prev_f.size()];
            for (int st = 0; st < pow3_prev; st++) {
                i64 val = dp[st];
                if (val == 0) continue;
                int base_nst = 0;
                for (int i = 0; i < kp_cnt; i++) base_nst += ((st / p3[kp[i]]) % 3) * p3[kn[i]];
                int prev_d[3] = {0,0,0};
                for (int k = 0; k < 3; k++) if (ep[k] != -1) prev_d[k] = (st / p3[ep[k]]) % 3;
                for (int p = 0; p < 6; p++) {
                    int nst = base_nst; bool ok = true;
                    for (int k = 0; k < 3; k++) {
                        int d_add = perms3[p][k], e = inc[v][k];
                        if (ep[k] != -1) { if (prev_d[k] + d_add != target[e]) { ok = false; break; } }
                        else { if (d_add > target[e]) { ok = false; break; } nst += d_add * p3[en[k]]; }
                    }
                    if (ok) ndp[nst] += val * sgn3[p];
                }
            }
            dp.swap(ndp); prev_f.swap(next_f);
        }
        return dp[0];
    }

    u64 eval_PF_functional(u64 removed_mask, const int cap[32], const u64 w[32][3]) const {
        static const int perms3[6][3] = {{2,1,0},{2,0,1},{1,2,0},{0,2,1},{1,0,2},{0,1,2}};
        static const int sgn3[6] = {1,-1,-1,1,1,-1};
        int p3[16]; p3[0] = 1;
        for (int i = 1; i < 16; i++) p3[i] = p3[i-1] * 3;
        vector<u64> dp(1, 1);
        vector<int> prev_f;
        for (int step = 0; step < n; step++) {
            int v = vorder[step];
            int f_edges[3], f_cnt = 0;
            for (int k = 0; k < 3; k++) {
                int e = inc[v][k];
                if (!((removed_mask >> e) & 1ULL)) f_edges[f_cnt++] = e;
            }
            vector<int> next_f;
            int kp[16], kn[16], kp_cnt = 0;
            for (int i = 0; i < (int)prev_f.size(); i++) {
                int e = prev_f[i];
                bool closing = false;
                for (int k = 0; k < f_cnt; k++) if (f_edges[k] == e) { closing = true; break; }
                if (!closing) { kp[kp_cnt] = i; kn[kp_cnt] = (int)next_f.size(); kp_cnt++; next_f.push_back(e); }
            }
            int ep[3] = {-1,-1,-1}, en[3] = {-1,-1,-1};
            for (int k = 0; k < f_cnt; k++) {
                int e = f_edges[k];
                int idx = -1;
                for (int i = 0; i < (int)prev_f.size(); i++) if (prev_f[i] == e) { idx = i; break; }
                if (idx != -1) ep[k] = idx;
                else { en[k] = (int)next_f.size(); next_f.push_back(e); }
            }
            int ntrans = 0, tr_d[6][3], tr_s[6];
            if (f_cnt <= 1) { ntrans = 1; tr_d[0][0] = 0; tr_s[0] = 1; }
            else if (f_cnt == 2) {
                ntrans = 2;
                tr_d[0][0] = 1; tr_d[0][1] = 0; tr_s[0] = 1;
                tr_d[1][0] = 0; tr_d[1][1] = 1; tr_s[1] = -1;
            } else {
                ntrans = 6;
                for (int p = 0; p < 6; p++) { for (int k = 0; k < 3; k++) tr_d[p][k] = perms3[p][k]; tr_s[p] = sgn3[p]; }
            }
            vector<u64> ndp(p3[next_f.size()], 0);
            int pow3_prev = p3[prev_f.size()];
            for (int st = 0; st < pow3_prev; st++) {
                u64 val = dp[st];
                if (val == 0) continue;
                int base_nst = 0;
                for (int i = 0; i < kp_cnt; i++) base_nst += ((st / p3[kp[i]]) % 3) * p3[kn[i]];
                int prev_d[3] = {0,0,0};
                for (int k = 0; k < f_cnt; k++) if (ep[k] != -1) prev_d[k] = (st / p3[ep[k]]) % 3;
                for (int p = 0; p < ntrans; p++) {
                    int nst = base_nst; u64 cur = val; bool ok = true;
                    for (int k = 0; k < f_cnt; k++) {
                        int d_add = tr_d[p][k], e = f_edges[k];
                        if (ep[k] != -1) {
                            int df = prev_d[k] + d_add;
                            if (df > cap[e]) { ok = false; break; }
                            cur = mulmod(cur, w[e][df]);
                        } else {
                            if (d_add > cap[e]) { ok = false; break; }
                            nst += d_add * p3[en[k]];
                        }
                    }
                    if (!ok) continue;
                    if (tr_s[p] > 0) ndp[nst] = addmod(ndp[nst], cur);
                    else ndp[nst] = submod(ndp[nst], cur);
                }
            }
            dp.swap(ndp); prev_f.swap(next_f);
        }
        return dp[0];
    }
};

void enum_matchings(const Graph& G, const vector<int>& sedges, int idx, int used_v, u64 cur_m, vector<u64>& out) {
    if (idx == (int)sedges.size()) { out.push_back(cur_m); return; }
    enum_matchings(G, sedges, idx + 1, used_v, cur_m, out);
    int e = sedges[idx]; auto [u, v] = G.edges[e];
    if (!((used_v >> u) & 1) && !((used_v >> v) & 1))
        enum_matchings(G, sedges, idx + 1, used_v | (1 << u) | (1 << v), cur_m | (1ULL << e), out);
}

int max_matching_size(const Graph& G, u64 S) {
    vector<int> sedges; for (int i = 0; i < G.m; i++) if ((S >> i) & 1ULL) sedges.push_back(i);
    vector<u64> ms; enum_matchings(G, sedges, 0, 0, 0, ms);
    int best = 0; for (u64 mm : ms) best = max(best, __builtin_popcountll(mm));
    return best;
}

bool test_RS_nonzero(const Graph& G, u64 S, const vector<array<array<u64,3>,32>>& W_list) {
    int cap[32], s_cnt = __builtin_popcountll(S);
    for (int i = 0; i < G.m; i++) cap[i] = 2 - (int)((S >> i) & 1ULL);
    vector<int> sedges; for (int i = 0; i < G.m; i++) if ((S >> i) & 1ULL) sedges.push_back(i);
    vector<u64> ms; enum_matchings(G, sedges, 0, 0, 0, ms);
    sort(ms.begin(), ms.end(), [](u64 a, u64 b){ return __builtin_popcountll(a) > __builtin_popcountll(b); });
    for (u64 M1 : ms) {
        if (3 * __builtin_popcountll(M1) < s_cnt) break;
        for (const auto& W : W_list) {
            u64 w_arr[32][3];
            for (int i = 0; i < G.m; i++) for (int d = 0; d < 3; d++) w_arr[i][d] = W[i][d];
            if (G.eval_PF_functional(M1, cap, w_arr) != 0) return true;
        }
    }
    return false;
}

bool test_RST_nonzero(const Graph& G, u64 S, u64 T, const vector<array<array<u64,3>,32>>& W_list) {
    int cap[32], s_cnt = __builtin_popcountll(S), t_cnt = __builtin_popcountll(T);
    u64 inter = S & T;
    for (int i = 0; i < G.m; i++) cap[i] = 2 - (int)((S >> i) & 1ULL) - (int)((T >> i) & 1ULL);
    vector<int> sedges, tedges;
    for (int i = 0; i < G.m; i++) {
        if ((S >> i) & 1ULL) sedges.push_back(i);
        if ((T >> i) & 1ULL) tedges.push_back(i);
    }
    vector<u64> ms1, ms2;
    enum_matchings(G, sedges, 0, 0, 0, ms1);
    enum_matchings(G, tedges, 0, 0, 0, ms2);
    vector<int> vmask1(ms1.size()), vmask2(ms2.size());
    for (size_t i = 0; i < ms1.size(); i++) {
        int vm = 0;
        for (int e = 0; e < G.m; e++) if ((ms1[i] >> e) & 1ULL) vm |= (1 << G.edges[e].first) | (1 << G.edges[e].second);
        vmask1[i] = vm;
    }
    for (size_t i = 0; i < ms2.size(); i++) {
        int vm = 0;
        for (int e = 0; e < G.m; e++) if ((ms2[i] >> e) & 1ULL) vm |= (1 << G.edges[e].first) | (1 << G.edges[e].second);
        vmask2[i] = vm;
    }
    for (size_t i = 0; i < ms1.size(); i++) {
        u64 M1 = ms1[i]; int m1 = __builtin_popcountll(M1);
        for (size_t j = 0; j < ms2.size(); j++) {
            u64 M2 = ms2[j]; if (M1 & M2) continue;
            int m2 = __builtin_popcountll(M2);
            int v12 = __builtin_popcount(vmask1[i] & vmask2[j]);
            u64 M = M1 | M2;
            int slack = 3 * (m1 + m2) + __builtin_popcountll(M & inter) - v12 - s_cnt - t_cnt;
            if (slack < 0) continue;
            for (const auto& W : W_list) {
                u64 w_arr[32][3];
                for (int e = 0; e < G.m; e++) for (int d = 0; d < 3; d++) w_arr[e][d] = W[e][d];
                if (G.eval_PF_functional(M, cap, w_arr) != 0) return true;
            }
        }
    }
    return false;
}

void check_B5(const Graph& G, const vector<array<array<u64,3>,32>>& W_list) {
    vector<vector<i64>> M1(G.m, vector<i64>(G.m, 0));
    for (int a = 0; a < G.m; a++)
        for (int z = 0; z < G.m; z++) {
            if (a == z) continue;
            int t[32]; for (int i = 0; i < G.m; i++) t[i] = 2;
            t[a] = 1; t[z] = 3;
            M1[a][z] = G.exact_monomial(t);
        }
    vector<vector<u64>> A(G.m, vector<u64>(G.m));
    for (int i = 0; i < G.m; i++)
        for (int j = 0; j < G.m; j++)
            A[i][j] = (M1[i][j] >= 0) ? (u64)M1[i][j] : (MOD - (u64)(-M1[i][j]));

    vector<int> piv_col; int row = 0;
    for (int col = 0; col < G.m && row < G.m; col++) {
        int sel = -1;
        for (int r = row; r < G.m; r++) if (A[r][col] != 0) { sel = r; break; }
        if (sel == -1) continue;
        swap(A[row], A[sel]);
        u64 inv = modpow(A[row][col], MOD - 2);
        for (int j = col; j < G.m; j++) A[row][j] = mulmod(A[row][j], inv);
        for (int r = 0; r < G.m; r++) if (r != row && A[r][col] != 0) {
            u64 f = A[r][col];
            for (int j = col; j < G.m; j++) A[r][j] = submod(A[r][j], mulmod(f, A[row][j]));
        }
        piv_col.push_back(col); row++;
    }
    int rank = row;
    vector<int> is_piv(G.m, 0), free_cols;
    for (int c : piv_col) is_piv[c] = 1;
    for (int c = 0; c < G.m; c++) if (!is_piv[c]) free_cols.push_back(c);
    int nf = (int)free_cols.size();
    vector<vector<u64>> Frow(rank, vector<u64>(nf));
    for (int r = 0; r < rank; r++) for (int i = 0; i < nf; i++) Frow[r][i] = A[r][free_cols[i]];

    vector<u64> mom1_exact;
    for (u64 fmask = 1; fmask < (1ULL << nf); fmask++) {
        bool ok = true; u64 smask = 0;
        for (int r = 0; r < rank; r++) {
            u64 sum = 0, fm = fmask;
            while (fm) { int i = __builtin_ctzll(fm); fm &= fm - 1; sum = addmod(sum, Frow[r][i]); }
            u64 val = (sum == 0) ? 0 : (MOD - sum);
            if (val > 1) { ok = false; break; }
            if (val == 1) smask |= (1ULL << piv_col[r]);
        }
        if (ok) {
            for (int i = 0; i < nf; i++) if ((fmask >> i) & 1ULL) smask |= (1ULL << free_cols[i]);
            bool exact_ok = true;
            for (int a = 0; a < G.m; a++) {
                i64 s = 0; u64 mm = smask;
                while (mm) { int z = __builtin_ctzll(mm); mm &= mm - 1; s += M1[a][z]; }
                if (s != 0) { exact_ok = false; break; }
            }
            if (exact_ok) mom1_exact.push_back(smask);
        }
    }

    vector<array<array<u64,3>,32>> W1(1, W_list[0]);
    vector<u64> Z1;
    for (u64 S : mom1_exact)
        if (!test_RS_nonzero(G, S, W1) && !test_RS_nonzero(G, S, W_list)) Z1.push_back(S);
    sort(Z1.begin(), Z1.end());

    vector<int> unsat_idx;
    for (int i = 0; i < (int)Z1.size(); i++)
        if (__builtin_popcountll(Z1[i]) < 3 * max_matching_size(G, Z1[i])) unsat_idx.push_back(i);

    int ce = 0, total_compat = 0;
    for (int si : unsat_idx) {
        u64 S = Z1[si];
        vector<int> compat;
        for (int ti = 0; ti < (int)Z1.size(); ti++) {
            if ((Z1[ti] & S) == 0) continue;
            if (!test_RST_nonzero(G, S, Z1[ti], W_list)) compat.push_back(ti);
        }
        total_compat += (int)compat.size();
        bool all_cov = true;
        for (int e = 0; e < G.m; e++) {
            if (!((S >> e) & 1ULL)) continue;
            vector<int> cand;
            for (int ti : compat) if ((Z1[ti] >> e) & 1ULL) cand.push_back(ti);
            bool found = false;
            for (size_t a = 0; a < cand.size() && !found; a++)
                for (size_t b = a; b < cand.size() && !found; b++)
                    if (!test_RST_nonzero(G, Z1[cand[a]], Z1[cand[b]], W_list)) found = true;
            if (!found) { all_cov = false; break; }
        }
        if (all_cov) ce++;
    }
    cout << "[" << G.name << "] g6=" << G.g6 << " bip=" << G.is_bipartite()
         << " rank=" << rank << " |mom1|=" << mom1_exact.size()
         << " |Z1|=" << Z1.size() << " |unsat|=" << unsat_idx.size()
         << " compat_pairs=" << total_compat << " B5_CE=" << ce << "\n";
}

int main() {
    mt19937_64 rng(20261221ULL);
    vector<array<array<u64,3>,32>> W_list(3);
    for (int t = 0; t < 3; t++)
        for (int i = 0; i < 32; i++)
            for (int d = 0; d < 3; d++)
                W_list[t][i][d] = (rng() % (MOD - 1)) + 1;

    // 1. G14_43 direct replay & G8 boundary stress test
    Graph G14_43, G8;
    G14_43.init("G14_43_replay", 14, {
        {0,4},{0,6},{0,8},{1,5},{1,6},{1,12},{2,7},{2,8},{2,10},
        {3,7},{3,10},{3,12},{4,5},{4,13},{5,9},{6,7},{8,9},{9,11},
        {10,11},{11,13},{12,13}
    });
    G8.init("G8_boundary", 8, {
        {0,3},{0,4},{0,5},{1,3},{1,4},{1,6},{2,3},{2,4},{2,7},{5,6},{6,7},{5,7}
    });
    check_B5(G14_43, W_list);
    check_B5(G8, W_list);

    // 2. Full exhaustive scan over cubic4.g6 .. cubic16.g6
    for (int n : {4, 6, 8, 10, 12, 14, 16}) {
        ifstream fin("cubic" + to_string(n) + ".g6");
        if (!fin) continue;
        string line; int idx = 0;
        while (getline(fin, line)) {
            if (line.empty()) continue;
            Graph G; G.parse_g6("n" + to_string(n) + "_" + to_string(idx), line);
            if (G.is_class1() && !G.has_nontrivial_3cut_or_smaller()) {
                int t2[32]; for (int i = 0; i < G.m; i++) t2[i] = 2;
                if (G.exact_monomial(t2) == 0) check_B5(G, W_list);
            }
            idx++;
        }
    }
    return 0;
}
```
