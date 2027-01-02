# MIXED 条件二失败的真实极小块全族

2027-01-02　接续 [firstcolour/MIXED](../firstcolour/MIXED.md) 与 [原题 §1](../firstcolour/REPORT.md)。手证和有限 SAT 自查。

查新已访问 Palomar 的 list edge colouring、matching transversal，arXiv API 的 list edge coloring / colouring，未见直接解答。核对 [PySAT 求解接口](https://raw.githubusercontent.com/pysathq/pysat/master/pysat/solvers.py) 的 solve 并实际使用 Glucose 4。沿用本轮 Goel 原稿，未借用其猜想条件推论。

在线检查　先知道全部列表，再删指定色。
核定向检查　直接检验图的路和圈，无须核定向。
DP 检查　所有核心边共用真实颜色 1,2，邻边异色。

## 例一　简单图，条件一成立，每条候选归属至多二

六条核心边按零起编号依次为 01、02、12、03、34、35，每条原表均为 $\{a,1,2\}$。可从点 4 起添任意正长度的新尾路，各表为 $\{1,2,3\}$，得到恰四色域的连通简单图族。六边取 $1,2,a,a,1,2$，尾路从 2 起交替 2 和 1，既是普通三染见证也是原表解。

删去 $a$，极小不可染子图的全部候选集按边号恰为
$$
L=\{0,1,2\},\quad K=\{0,1,3\},\quad M=\{3,4,5\}.
$$
尾路任一选中边段均可从靠核心的一端向外贪心染完，故无极小块含尾边。核心余表统一为 12，二边可染的充要条件是度至多二且无奇圈，因为此时各非平凡分量都是路或偶圈。全图只有三角形 012 和两颗三边星（中心为点 0、3）构成极小障碍，删其中任一边均可染。

三项互不包含，删冗余不改变族。仅 K,L 双共享，共同边号 0,1 都只服务 K,L，故条件一成立。K 的第三条边号 3 属于 M 且同时邻接边号 0,1，违反条件二。边号 0 与 3 的归属分别为 $\{K,L\},\{K,M\}$，也不满足原稿 §1 的包含条件；K,L 双共享使 §9 不适用。边号 2 和 3 构成击中全族的匹配。若折叠 K,L 只留共同边，再从 M 选 3，则两种回填均被挡住。允许重选 M 时可取 4 配 0，故只反驳任意固定外解可回填。

## 例二　允许平行边时底图可取二部树形骨架

边序 01、01、02、13、24、25，前两条有不同身份。仍用同一核心表，按序取 $1,2,a,a,1,2$。三颗星的候选集恰为 012、013、245（此处数字均为边号）。二部多重图没有奇圈，同理全族无其他项。首项第三边号 2 服务末项且邻接两条共同边，仍违反条件二。可同样从点 4 接尾路。

## 核验与范围

单进程 python mixed.py，分别枚举两图各 64 个核心边子集。选中的邻边异色用正、负两条子句编码。输出按程序顺序为 [(0,1,2),(0,1,3),(3,4,5)] 和 [(0,1,2),(0,1,3),(2,4,5)]。核验未依赖独立 UNSAT 证书，手证见上。例子不反驳 MIXED 充分性，不是 LECC 反例。未主张极小失败子族中仍出现这种配置。

```python
from pysat.solvers import Solver
from itertools import combinations
def check(E):
    m=len(E)
    def sat(mask):
        with Solver(name='g4') as s:
            for i,j in combinations(range(m),2):
                if mask>>i&1 and mask>>j&1 and set(E[i])&set(E[j]):
                    s.add_clause([i+1,j+1])
                    s.add_clause([-i-1,-j-1])
            return s.solve()
    F=[]
    for mask in range(1<<m):
        if not sat(mask) and all(sat(mask^(1<<i)) for i in range(m) if mask>>i&1):
            F.append(tuple(i for i in range(m) if mask>>i&1))
    print(E,F)
    assert len(F)==3 and max(sum(i in f for f in F) for i in range(m))==2
check([(0,1),(0,2),(1,2),(0,3),(3,4),(3,5)])
check([(0,1),(0,1),(0,2),(1,3),(2,4),(2,5)])
```
