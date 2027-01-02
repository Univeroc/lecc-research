# 允许一整行没有私格的严格缩星核验

2027-01-01 · [纸笔稿与检索](LECC_U3_DIFF_EXCEPTION.md) · [原图提取](LECC_U3_DIFF_EMBED.md)

在线检查　指定预染位置与依次处理的真名时使用整张内表及全部实际口色。  
核定向检查　每次恢复一个最高号位置，都单独数它所在列的较优邻边。至多一条边余量为零时，先证明如何使其变成正数。  
DP 检查　利用同列各表删去同一个真名，以及所有含某色的边同时处理的稳定性。

## 已核验的范围

记 $k=n+1\ge2$。给 $K_{n,n+1}$ 的每条内边一张 $k$ 元表，允许指定一行 $q$ 完全没有私格。其他行各给一格，其表与同列其余各表均不交。可按这种条件从更长原表中选取 $k$ 项。

* `U3DiffPrivate.Almost.pairs` 对任意不能延拓的口色字 $x$，存在参考列 $z$，对每个 $i$ 都有某一行 $b$ 及该行单独无法延拓的口色字 $y$，其中 $y_i=x_i$ 且 $y_z=x_z$。允许 $b,y$ 随 $i$ 改变。
* `Almost.uniform` 只读内表即可固定 $1\le r\le k$ 和 $|E_i|\le k-r$。对每个口色字，未命中 $E_i$ 的各列如有至少 $r$ 种不同名字，就有一份全部内边同时避开各口色的真实解。
* `Almost.strict` 和 `Almost.embedded` 在全长列表、普通 $k$ 色见证和严格少边假设 `LECC.Ports.Smaller k` 下，给出原图的真实解。后一条用任意无环多重图的端点模型，输入中不需要指定子图诱导、割的划分或实口普通色互异。[原图提取的 `remove_count`](LECC_U3_DIFF_EMBED.lean) 给出缩图少 $k(k-1)$ 条实边。
* `two_rows_of_failure` 在固定 $k$ 的最少边坏图中，对任意一个这样的完全二部子图，以及任意 $k$ 元内边子表选择，至少有两个不同的行，每一格都与同列另一张子表有交。

形式化直接证明了统一判据所需的失败必要条件及相应的严格缩图，没有将纸笔稿的多行障碍分类写成双向定理。也没有验证任意 $k$ 的差积展开或证明极小坏图一定含所需完全二部子图。三度的无条件六表结论见[三口六表](LECC_U3_DIFF_SDR_CHECK.md)。

## 编译

使用 Lean 4.35.0，提交 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`。沿用[逐行私格核验](LECC_U3_DIFF_PRIVATE_CHECK.md)的编译产物目录及 mathlib，然后按下表顺序在 `audit` 运行 `lean -DwarningAsError=true -o <产物目录>/<模块>.olean <模块>.lean`。十个模块按发布路径逐项通过，共 38 项 `#print axioms` 仅显示 `propext`、`Classical.choice`、`Quot.sound`。38 是检查项数。以本机实际源码为准，不把计算机程序的有限搜索当作 Lean 定理。

| 文件 | 核验内容 | 检查项 | SHA-256 |
|---|---|---:|---|
| [RESERVE](LECC_U3_DIFF_RESERVE.lean) | 一条边余量为零，按要求依次处理至多两种颜色 | 3 | `6F11A70A3965ECBFD4E2E74917E0BDF33A4AA99F4C1022768BA4DDCBE4483701` |
| [EXTRA](LECC_U3_DIFF_EXTRA.lean) | 加入最高号格，按公格位置核对较优邻边数 | 5 | `304B44D0F49F72EFD7059645F902A17B17AEF39865AB208756C155087EAAC24D` |
| [LAYERS](LECC_U3_DIFF_LAYERS.lean) | 用 Hall 给出两层极端编号的匹配 | 2 | `19A9C61512C972264CF2C8A1A13A6576ECA55F778DB76B71FCEC119285490EE8` |
| [NUMBERED](LECC_U3_DIFF_NUMBERED.lean) | 完成两种正常编号 | 3 | `B27977B8A849360F026F8167488DFDAE3D871A02C3838D209B3EE9753A42C226` |
| [UNMARKED](LECC_U3_DIFF_UNMARKED.lean) | 无紧行时的指定最高号，缩短表长的公格染色 | 4 | `2DFA41A42CC2243DD7E81B5E5046F6FBA3A235A8CCC54BE02AC6D1E14AF2DF0E` |
| [ALMOST](LECC_U3_DIFF_ALMOST.lean) | 恢复私格，无紧行和单个紧行 | 3 | `A343C5CB556E76B2662EB47472172DB0B38F135B28E0551AC548706FCB180895` |
| [GEOMETRY](LECC_U3_DIFF_GEOMETRY.lean) | 指定错排位置，核验残图度数 | 2 | `59B8D81818D002DE225A8F3C412B0C2A3BA98FB961FD2717DB009F2437EFB6ED` |
| [PREPARE](LECC_U3_DIFF_PREPARE.lean) | 先染其余紧行，核验各余表并恢复预染格 | 5 | `6F31EB717DD0810FB3CA6BA58CC2FBA65752306123AC1E0E80201E7798E78BA7` |
| [BLOCKED](LECC_U3_DIFF_BLOCKED.lean) | 失败迫使各指定行有共同的长交集 | 6 | `62CA33FABEFA4F401EE615E517E44BDD32EF5A683880138B91B67F6A8A5A356F` |
| [EXCEPTION](LECC_U3_DIFF_EXCEPTION.lean) | 统一口色判据、严格少边与原图必要条件 | 5 | `85E154AAD0ED1DC796266F9B5DDEA20C7FA1156DC79D92B7B71D967FDB998206` |
