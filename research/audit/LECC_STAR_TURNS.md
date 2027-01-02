# 在同一张表上检查空边移动

工作稿。接[空边传播 §§2–4](../A53/LECC_HOLE_PROPAGATION.md)、[返回稿 §§2–3](../A53/LECC_VACANCY_LOOPS.md)和[单空选路更正](../CORRECTIONS.md#single-hole-priority-dec29)。检验原图上能否跨过受阻点。只移动空边或增加可用起点数量不计过关。

查新于 2026-12-30。arXiv 两种拼写、Vizing chain、partial coloring 和 Kempe，Palomar 两种拼写和 Vizing chain，GitHub 两种拼写及[在线分离源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)。[多步链](https://arxiv.org/abs/2210.07363)和[短链](https://arxiv.org/abs/2410.12479)用额外色，[列表交换](https://arxiv.org/abs/2110.06191)含平面条件。未检得经核实的一般静态解。OpenAlex 限流，检索不完备。

在线检查　已知整张静态表与删边解，容许撤回已用颜色。
核定向检查　不使用原图的核完美定向。只检查具体换色后的冲突。
DP 检查　比较两份染色间同一真色在不同实边上的出现位置，不能套用任意局部对应。
