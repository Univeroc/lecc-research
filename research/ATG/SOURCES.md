# 原稿、阅读范围与核验依据

核对日期为 2026-12-27。按 OpenAI 的[目录](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#family-382)和[修订记录](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/history.md)选取 382–386 组。版本固定为 [`25d68c071b4859f800ddbe07a3d51f37830104d2`](https://github.com/openai/math/commit/25d68c071b4859f800ddbe07a3d51f37830104d2)。下表总计 20 篇 4419 页，含基础论文、过渡结果、直接与间接应用以及只作方法对照的稿件。最后四篇共 2569 页。篇幅只说明材料规模。

逐份下载 main 上的 PDF 和 build/main.tex 后，用固定提交的原始文件逐字节复比，40 项全部相符。日期据仓库目录，页码据 PDF。TeX 入口不一定包含图或所有分文件。下文“精读”指核对所列论证中的假设、推导和使用位置，“追读”指沿依赖读所需段落，“定位”仅指定位用途。未通读所有应用，未独立认证其结论或复现形式化。

|编号|原论文（点题名读 PDF）|页数|TeX|本轮阅读重点|
|---|---|---:|---|---|
|00|[Arithmetic tensor geometry](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)|104|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex)|全文章节及附录，重点复算 §§2、8、16–17、A、B|
|01|[Adelic comparison for tensors and Hodge filtrations](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf)|218|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex)|精读 A.1、A.6、A.12，追读 H.1|
|02|[Monodromy and algebraic relations among periods](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf)|125|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex)|追读 §§5–7 的轨道论证|
|03|[Schanuel's conjecture](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Schanuels-conjecture-December-11-2026/paper.pdf)|21|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Schanuels-conjecture-December-11-2026/build/main.tex)|追读周期轨道和变端点的使用|
|04|[The Mumford–Tate conjecture for abelian varieties](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/paper.pdf)|21|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/build/main.tex)|追读正规化子和同时共轭|
|05|[Algebraic independence of odd zeta values](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf)|18|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/build/main.tex)|追读 2 进稠密性和轨道|
|06|[The conjectures of Leopoldt and Gross–Kuz’min](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf)|83|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex)|精读 §§4–6，追读 §§7–11 的构造与闭合|
|07|[The p-adic Schanuel conjecture](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/paper.pdf)|163|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex)|精读附录 A 的群码计算，追查主线|
|08|[The abc conjecture](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/paper.pdf)|82|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/build/main.tex)|精读 §§2、9、11、12 的关键论证，追读解码条件|
|09|[Vojta’s conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf)|113|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex)|追读 §5 与解码、运输|
|10|[Effective Zilber-Pink for mixed Shimura varieties](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf)|156|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex)|追读 §13 的比较输入|
|11|[The extended Riemann hypothesis for Dedekind zeta functions](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf)|145|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex)|精读 §§2、4–5 和 §§11、13–14 的关键步骤|
|12|[Beal's conjecture and primes of order three](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf)|45|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex)|追读两种覆盖与高度不等式|
|13|[The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf)|187|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex)|追读第 II 部分的乘积公式及应用|
|14|[Simultaneous adelic comparison and arithmetic tensor geometry](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf)|162|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex)|追读定理 1.3 及尺度与局部律|
|15|[Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)|207|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex)|追读绝对高度与共享输入|
|16|[On the Birch and Swinnerton-Dyer Conjecture for elliptic curves over ℚ](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf)|896|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex)|追读秩论证的比较输入与第 888 页的独立性|
|17|[Finiteness of Tate–Shafarevich groups of abelian varieties over number fields](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf)|606|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex)|追读滤过、装箱与第 598–599 页统一下界|
|18|[The Riemann hypothesis for elliptic curves over ℚ and their symmetric powers](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf)|988|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex)|追读定理 3.5、第 978 页变换和第 983 页极限|
|19|[The Tate conjecture for divisors in positive characteristic](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf)|79|[源码](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/build/main.tex)|精读 §2 的秩和交换，追读 §1.3 与结尾|

## 形式化与预印本的边界

[仓库说明](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/README.md)把这些原稿列为核验程度不一的研究材料，部分结果可能有问题。以下来自仓库的 Lean 范围说明。没有在本机重跑，Comparator 核验的命题与论文采用的证明方法需分别确认。

- [382](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/382.md) 列出 Schanuel、调节子秩、奇 zeta 值等结论。说明明确排除了通用张量界、Hodge 滤过比较、周期关系的单值群定理和 Mumford–Tate 猜想。尤其不能据此称 ATG 整篇已逐条形式化。
- [383](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/383.md) 包括 abc、Vojta 及相关结论。要核对哪一步用了什么比较定理，仍应读正文。
- [384](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/384.md) 说明列出 Dedekind、Hecke、Artin 相关结论，注意零点、极点与定义域。
- [385](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/385.md) 明说 Beal 的 Lean 证明采用另一证明，另外三稿的主要结果未覆盖。
- [386](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) 椭圆曲线在有理数域上区分秩等式与首项公式。这里的 RH 未覆盖高次对称幂。Tate 除子结论所列的是有限域上维数至多二的光滑射影概形，稿中任意维与一般有限生成域的推广另计。

## 前作和交叉阅读

- [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf) 是欧氏几何前作。19 使用其有限点版本，另在低秩绕行的构造处提到 00。相关性不能一律计作对 00 定理 8.1 的调用。
- [Eto，arXiv:2612.39031v1](https://arxiv.org/abs/2612.39031v1) §9 表 4 与图 9 专门比较乘积不等式的形态。此处用来交叉核对调用关系，作者也将这部分定性为文献分析。[Feng，arXiv:2612.21913v1](https://arxiv.org/abs/2612.21913v1) 第 4–9 节是另一份导读线索。这两篇均未当作 OpenAI 原稿或独立证明。
- 另查 arXiv 的 arithmetic tensor geometry、list edge coloring、list edge colouring、list chromatic index 和交叉词，查 [Palomar](https://palomar-registry.org/) 修订 4680 与 GitHub 代码。在检索覆盖内未找到 ATG 解决一般静态 LECC 的可核验结果。[完全图稿](https://arxiv.org/abs/2608.22895) 限定图类。[G8 的 Palomar 记录](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json) 对应[实际证明入口](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)，经 Solution.lean 导入。在线为 4，普通与静态列表均为 3。已查题面、入口及部分子文件，未本机重放。OpenAlex 请求受限，检索结果不能证明不存在其他工作。

## 文件指纹

每个编号对应上表一行。SHA-256 按下载字节计算，用于版本核对。

```text
532b755b3da3966c6bcca40d8fc0ecbace19c87170c0ee0eb41456185f763a68  00/paper.pdf
e2535996d9b9d318fd527f56fff8e0480a20027220c37a196bc02f98a44dee23  00/build/main.tex
aba24566c27884a0f6a8759927da9ba260f192465ff43f74e4b3d2bd9ab4b7d9  01/paper.pdf
d64a5cd89ef50873c2619a3e85d5bc05fe3cc1f5b1ad7ab1a95e39b751949f9c  01/build/main.tex
8c873b401b704751da9df4a5edc7367231c7da4816bf3593f349388534adb1e2  02/paper.pdf
b0c0509595cf158f7e3b9b899a7c7e4a90856951845668f02911aaa53deb5bfd  02/build/main.tex
4b5ca366769736b4180acd575dfda50019d01c17b34af0d052d5cb83a38d7da9  03/paper.pdf
218a8c9d38e1e45471a53dfa1a6af6c65a326044dfc7270b7ccad92f01df1339  03/build/main.tex
24be87a6a5de81a63fafb20089330c01ff1f7961879c168e9fc1f858b6138f5c  04/paper.pdf
cec25fbb8b544ac480f825ecb022b84359295c1e5a9f9f9bbfd8794d1ff8289c  04/build/main.tex
e9dd4b40c7996143f8303fb8ae00963e3746b4a8c145d9a01494a437bb737d3f  05/paper.pdf
8926d8010bab95f3323a47235a1eb4ebc5da514a67d92d0773b35387dfb0a6ca  05/build/main.tex
01113843367e510fdae19f705d1236bc8b427ff62c4947778062b66af6ef00e6  06/paper.pdf
dd6de4c3a95a5da486217122971425c2b0197d088c560a6e9a50491f53c12ab4  06/build/main.tex
4e83f1733cf4768616c16be38f14f172983edf5efe8c749de114d2353dea0694  07/paper.pdf
468e894c7680fa9ad403f9ec79f5a1a415cb226aeb391cfb5befaafb0802c83b  07/build/main.tex
6397398788d164cf8f11348445afe31452e764741f75aa04069867f339f36dbf  08/paper.pdf
107a60261f60a2e39ff4b4d6e007b571ad4a49a0401e7a17bc237d619539a4a7  08/build/main.tex
b99aba8023154463ba36b3dbecee71ec1e15b29153bfe9ed57015be5e3622e7a  09/paper.pdf
b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a  09/build/main.tex
a9b4fe50e2b1a5df9e4fd5f8b6bad495c21e7a83c908f1be6da1cd116227d53a  10/paper.pdf
d132cbdcd0be7d46453df83af863bb00282213320b7e5099ba5ffe8cd5500b12  10/build/main.tex
95af7eae4661b66b4a4b2e21ca84f96dcb7558a5cde6b7ef7611898bea903ac1  11/paper.pdf
7231eac3da04b6f8792231b635667fc9b011441e90845778a89990e4068f2916  11/build/main.tex
3f090021c5c0f91171a41263b1286b29cba1c7c12d13b3a15ac820b7330389fe  12/paper.pdf
186ac2dc0717c50f642fd5b5fdaaec4adc0c780364b2fba8fad68e2726288c8a  12/build/main.tex
e761086241d8bdd6d9fd0009a4fec6be7eae86393e5eb5a9598257ac16d8d6ce  13/paper.pdf
a6ae72988f22b0873eb662d173e20f0e939a14cfc46873d2794f2cd01e0a2a9a  13/build/main.tex
d400b721522aebdc2983d95606d46dbabc8948c830ad9e5718b8d01ff70caa02  14/paper.pdf
78ff160248ae96732f1a6a4c3867ff9fd77dc1ef1d1c607d367c2d4595332d98  14/build/main.tex
ceb103a5340739235684658f612f1eeebae88ffa1ba492c72710cf0fd58598b1  15/paper.pdf
4d673ba425def965b955bb45a11b4313a7dc436b6a56e2169c65fb58eb5eb98e  15/build/main.tex
3f159abc3488649cae83cd96397c596d8ed66684a8a33dc85411d2880c05e465  16/paper.pdf
aa26ec0068ed70e5c10946955c071b14e724c1193859699f76f7aa595c60e756  16/build/main.tex
37b8295c9791446bcef53fa201846a115a2c92cab465f51270330e49e1c9a8ee  17/paper.pdf
214b3e25ee3dc8a41ee104ddaf2df62ea3df59bf48789fcce0d62b93640d99f1  17/build/main.tex
295c550cb8050dfc14c0258b193fe875fe3b8213bd3c93cbdebc8d090cd56b6d  18/paper.pdf
54f32184eb39b15c5a567d847c6425fc6e8799ba484889baf247d7a4fd237830  18/build/main.tex
554975cf84b7c4b76d1f65b3b6efff0ea379d4cdd36c28679829feac8d5cc831  19/paper.pdf
d73acd897ea2c02ebd181b69b0e86de4b694e69177f11aa0cf679962bb369115  19/build/main.tex
```
