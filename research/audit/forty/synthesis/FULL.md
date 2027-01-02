# 四口块环上的静态三表及反例搜索

在线检查　一次读完所有块和接线列表，绕环确定一致状态后才选择边色。  
核定向检查　使用有限关系合成，无定向假设。  
DP 检查　接线沿用同一真名，两侧相同三色集时两根接线都能保留恒等关系。任意对应不保证这一点。

## 结论

接续[反向检验](../../LECC_RETHINK_COUNTER.md)，用旧 B-G 输入的图检验真正的列表可染性。旧 B-G 所问单双色余式联合覆盖不在此判定。以下为计算机辅助证明稿，作者自查。

用下列两种块任取非空有限序列围成环。每块有左右各两个口，右口向下一块左口逐一接边，配对任意，每口一条边。编号只在块内使用。

* A 的内边为 06、16、09、19，左口 0、1，右口 6、9。
* C 的内边为 (3,4),(3,5),(7,8),(10,11),(4,7),(2,8),(5,8),(4,10),(2,11),(5,11)，左口 7、10，右口 2、3。

**定理**　每块内部所有边的表含有这个块自己的共同三元集，连接边各有任意至少三项的表，则整环可染。不同块的共同集任意，全图色数不限。全同表给出普通三边染色。旧图 G36 正是 A、C 交替三次的环，块内连接 6 到 7、9 到 10，跨块接线按旧图反向遍历。定理允许它的十二条接线任意给表。不能把块内统一条件去掉。

## 证明与复验

各块内用自己的三元集，编号 0、1、2。暂时给四口各接一条悬边，也取这个三元集。把一侧两口的虚拟颜色记成无序可重对，依次为 00、01、02、11、12、22。程序 [verify.py](verify.py) 穷举每条实边和悬边的三色，逐边排掉所有先前邻边已用色。A 正好允许左右同一无序对，C 允许左右同一异色对或两个不同的同色对。各侧任意顺序都成立，分别有 15、18 种有序四口字。写这两个关系为 I、J。

虚拟口色 x 在三元集 S 内。把它改为接线实际色 z，只要 z=x 或 z 不在 S 即可。两侧都要满足，且 z 必须在接线自己的表内。两根独立接线各自检验，允许对两侧无序对分别任选顺序。因块内四口字允许两边独立排序，合成中每一次选择均能读为同一份整图解。

相邻共同集相同，接线表若不含外色就等于该集，否则外色可代任意色。因此这一段至少允许 I，采用按真名固定的统一编号。不同共同集交大小 h 为 0、1、2。先规范为前三个整数和前 h 个整数并上从 3 开始的 3-h 个整数。每根接线只需从 0 到 8 枚举所有三元集，最多三个外名，接线间不必保留外名的相等性，因为无共同端点，且它们不参与内部染色。再独立置换左右集的编号，涵盖实际固定编号。即使由同名引起的跨接缝一致性会限制这些置换，放宽所得全族都通过下述检验。

[six.py](six.py) 的 trans 生成这些关系。先按包含保留每根线的极小关系，再组合两根。布尔关系按行位掩码编码，乘法是对中间状态取并。加入 I 后整体按包含保留 136 个极小生成元 G。取初始族 G，每轮加入当前族右乘 G 中任意元素或 J 的乘积，按包含删去非极小元。族大小依次为 136、236、335、365、365，末轮按集合相等判断。每轮最小对角元数都是 2。由关系乘法对包含的单调性，任一以接缝开始的有限词都包含终族中的某关系，归纳时取当前下界乘下一个生成元，再取其终族下界。环从一条接缝开始，故有对角元，依次回溯中间状态和块内染色即可。这里的两个状态属于选定切口的虚拟编号，不保证其他切口的任意预染能延拓。

在本目录执行 python -B verify.py。仅需标准库，见 [记录](verified.txt)。这也适用于其他能逐字包含 I 或 J 的四口块，只需其悬边虚拟色允许上述外色替换。

## 搜索与限制

[extend.py](extend.py) 用 PySAT Glucose42 合成旧十二点块的内部列表。外层每条边恰三色，内层指定边界，禁用当前所有表外项，求正常染色。若有解，外层加入禁止同时保留这份解全部内边选项的子句。若所有目标字都无法延拓，得到预染障碍。上限退出无结论。按 [block.py](block.py) 的 B 边顺序，内部表依次为

    123 012 123 012 023 012 023 123 123 013 023 023 123 013 012 012

按口 0、1、2、3 排列，口表均 012。[rel.py](rel.py) 直接穷举内部染色，81 个字中恰 0101、0110 不能延拓。这否定任意内表都能按真名独立保留每个异色对，未否定其他关系或整环重选。用 python -B rel.py 查看末张表。此例不符合定理的内部共同集条件。未找到一般静态反例，尚缺任意块内表下可闭合的联合关系，任意图还没有到这些环的归约。

## 来源

2027-01-02 本地时间查阅本轮通查两拼法、arXiv、Palomar、GitHub 和 [Tanaka Lean 源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)，后者声明 G8 在线失败且静态成立，未本地重编。补查 查询脚本 中七个网址，均返回 200。下载的 Goel v2 说明 是预印本主张，涉及二部或单圈等色支撑和其他特例，未用作证明。Palomar 的 edge choosability 和 list edge counterexample 结果未发现一般静态解决。arXiv 两拼法和 Crossref 题名核对未检出直接适用的一般结论，GitHub 补查噪声大。按 PySAT [求解器源码](https://github.com/pysathq/pysat/blob/master/pysat/solvers.py)核对增量调用和假设去重。未核定首创性。
## 续查　两个禁用字不能迫成坏环

在线检查　先知道障碍块的全表，再决定从哪一侧绕环。  
核定向检查　用局部多项式和偶圈延拓，不要求整图的核完美定向。  
DP 检查　两个禁用字使用全局真名，外部名在一个口不会与内边冲突，任意对应不适用。

**定理二（计算机辅助，作者自查）**　上述环含一对相邻 A、C 块，其间接线和方向按旧十二点块 B。B 的十六条内边使用上节指定的十六张表，允许全局一致改名。其他所有内边和接线的表任意，均至少三项。则全图有列表解。允许额外的任意多个 A 或 C，块可翻向，接线可交叉。普通见证总可取每个接口的两个颜色为 0、1，按实际接线在两侧传递，由 I 与 J 的有序可延拓性补各块。不涉及 B-G 的余式覆盖。

**穿过一块。** 对 A、C 任一块，任意指定一侧两根接线的合法真色（可同名），另一侧暂不指定，内边总能染。A 是偶四圈，每边扣去至多一项后还剩至少两项，同表交替，异表则从相邻不同表的独有色出发，反向绕圈贪心。对 C，只需处理接触预染侧的四条内边各二项，其余六条各三项。按上文 C 的十条边从零编号，表长减一为 t。

设 P 为每个点关联内边按边号排列所得 Vandermonde 乘积。四个二度点和四个三度点给总次数 16，等于 t 的和。若无解，以每种颜色为独立不定元，在有理函数域上对每个边变量按其表的首一消失多项式约化，所得余式在整个表格上为零，逐变量插值得余式恒零。次数只下降，取指数 t 减第 i 个单位向量的系数时，只能是某个变量 j 的最高允许幂再加一，通过一次约化降一。于是每种真色的支撑向量都在矩阵
$$
 M_{ij}=[X^{t-e_i+e_j}]P
$$
的核内，对角项为零（顶系数为零）。程序 through.py 逐点展开行列式，枚举 1023 个非零二进制向量。入口 7、10 时只剩掩码 3，即边号 0、1。入口 2、3 时只剩 145，即边号 0、4、7。两者都漏掉边号 2，矛盾。此处更正中间口头误读，唯一非空候选并非全支撑。上述推导使用 [Dvořák 的次顶层约束](https://arxiv.org/abs/2301.06571)，已在此给出所需版本的直接证明。

**障碍块。** 用 4 表示任意不在内部 0123 中的颜色。四口彼此不相邻，故这个合并不改变是否能填内边。robust.py 穷举内边染色并对每个口独立记录未冲突的颜色，625 个边界字中恰 0101、0110 失败。另对四个口各取 0123 中任意三项的 256 组输入，以 NetworkX Hopcroft–Karp 在两端九状态二部图上核对均有完美匹配，且最少八整行可用。后一个匹配检验仅作交叉检查。

**同一份解。** 先给 B 的 0 号口任选一个非 0 的表色，1 号口任取。沿这一侧出发逐块穿过。每步染完内边后，给出口的两根接线分别选色，各自至多被本块两条边禁用，出口点各异。走完回到 B 后，两个禁用字均已被排除，按实际四口补 B。若无其他块，开始的两条接线直接回到 B，同理。因而只要某块有一个入口状态能应付所有出口，且余链都具穿过性质，就可直接闭合。坏环要求沿任何连续段在两个方向均不存在这样的状态。未排除所有段都缺整行的环，未得到一般反例。

**检索与复验**　续查 arXiv 两拼法、Palomar 的 list edge counterexample、Crossref 的 precolouring extension list edge coloring cubic graph，均返回 200，未见一般静态解决。另读 [NetworkX 源码](https://github.com/networkx/networkx/blob/main/networkx/algorithms/bipartite/matching.py)，按无向二部图指定完整左岸。保存附录各文件至同目录，用 Python 3.11 执行 python -B through.py、python -B robust.py、python -B verify.py。第二项的附加匹配检查需要 networkx，可只运行到 forbidden 输出以核对主证明（此时删去 import networkx）。extend.py 仅复现初次发现过程，另需 python-sat。未独立外审或做 Lean 验证。

## 第三轮　任意分叉的二部块网络与首色匹配

在线检查　先看每个块的全部静态表，再决定保护口。  
核定向检查　只用块级二部匹配和局部延拓。  
DP 检查　真色按口与内部的共同名字核对，未允许任意置换。

**定理三。** 取任意四正则二部多重图 H，将左岸各点替换为前述十二点障碍块 B，十六张内表照旧，允许逐块独立重命名。右岸各点替换为八点块 C，内表任意至少三项。H 的每条边接相应的两个口，四个口与四条边之间任选双射。接线各给任意至少三项的表。则整图可染。更强地，任意指定首色 a，若所有接线都允许 a，可以事先选择一个 H 的完美匹配让它所有接线同取 a，仍有全解。这里的首色还可出现在其他边。全图的四正则性只指块图，实际图三正则。

**双口引理。** C 的任意两个口都可事先任给颜色，仍可染完十条内边（另两口留待后染）。同侧已证。跨侧按前述 P、t 直接求顶系数，按入口 (7,2)、(7,3)、(10,2)、(10,3) 依次为 1、−1、−1、1，见 cross.py，逐点展开与上轮相同。若余表无解，约化必把 P 化为零，最高次 t 项不变，矛盾。少于两个口时可虚拟补到两个。

**证明。** 可先任取 H 的一个完美匹配 F，给其中每条接线任选一项。若都允许 a 就全取 a。H 去 F 是三正则二部图，再取完美匹配 D。每次存在性由正则二部图对任一左集数关联边得 Hall 条件，重边计重。D 上每根线只负责所属的一个 B。该口在两个禁用字中合计使用至多两个真名，选表中避开它们的一项。即使 F 先前给了危险颜色也无妨。每个 C 恰有两口指定，双口引理填完内部。其余接线分别避开 C 端已用的两色即可。四个口是不同顶点，接线之间不冲突。每个 B 已有 D 的一个安全口，所以四口确定后必能补入。这同时说明即使 F 各线预先指定不同色也可接回。所得全解里首色的全部实边组成同一匹配，并击中删首色后的每个不可染余表子图，否则限制此解即矛盾。故不能用这种网络逼出首色匹配冲突。

**普通见证。** 为避免把实际可染而普通不可染的图误算作检验输入，另对 H 作以下选择。若对每个 B 及 C，均有两条普通行 0、1 在两侧各出现一次，则由 I、J 和 B 的分段构造补成普通解。这样的接线对任意 H 都能安排，先按正则二部论证拆成四个完美匹配，前两组赋 0，后两组赋 1，每个块左右各接一根 0 与一根 1，内部按前两轮统一三表填入。对于任意口双射，也能直接取普通见证。把每个块左右各两个口配成一对，接线作为顶点，每个配对作一条边，得到二正则图。沿圈交替遇到来自 H 左、右岸的配对，故圈长为偶数（含平行二圈）。交替给接线 0、1 即可。B 两个子块间接线取 0、1 各一次。

**扩展与限制。** 同证适用于左岸每个块有任一口只需避开至多两个颜色便能自由填其余边界字的情形，这里要求 D 实际选中的那个口具备该性质，每个口均具备时任取 D。右岸可换成任意具有双口引理的块。若 H 的一侧换成任意内表的 C，另一侧也换成任意内表的 C，就没有保护口保证，全同三表时单口固定后仍有大量禁用字。未排除一般多口网络或真实反例。

**资料与复算。** 本轮重查 arXiv 两拼法、Palomar list edge colouring、Crossref matching extension list edge coloring cubic graph，读 [Goel 预印本源码](https://raw.githubusercontent.com/david44hello/paper_list_edge_colouring_local_restrictions/main/paper/list_edge_colouring_local_restrictions_v1.tex) 的预留匹配假设，该摘要的普通行和异表条件未用于本证。未检出一般解决。按 [NetworkX 最大匹配源码](https://raw.githubusercontent.com/networkx/networkx/main/networkx/algorithms/matching.py) 的无向简单图接口，将邻接关系去重后在 allocate.py 测试左右各 3、4、6、9、23 个块的环形分叉输入，每个 B 连同号 C 两次及相邻编号各一次，右侧每点复制两个容量槽，全部可分配一处保护口。此试算只核容量二，正文的容量一由 Hall 手证。执行 python -B cross.py 和 python -B allocate.py。全稿属自查，未独立审查。

## 附录　复算源码

### block.py

~~~python
from itertools import combinations,product
B = [(3,4),(3,5),(6,7),(7,8),(9,10),(10,11),
         (0,6),(1,6),(4,7),(2,8),(5,8),
         (0,9),(1,9),(4,10),(2,11),(5,11)]
P=[(i,12+i) for i in range(4)]
def allcf(E,q):
 adj=[[j for j,f in enumerate(E[:i]) if len(set(e)&set(f))] for i,e in enumerate(E)]
 x=[]
 s=set(range(q))
 def f(i):
  if i==len(E):yield tuple(x);return
  for a in s-{x[j] for j in adj[i]}:
   x.append(a)
   yield from f(i+1)
   x.pop()
 yield from f(0)
if __name__=='__main__':
 from collections import Counter
 C=Counter(x[-4:] for x in allcf(B+P,3))
 print(sum(C.values()),C)
 for i in range(3):
  c=next((x for x in allcf(B+P,3) if x[-4:]==(0,0,i,i)),None)
  print(c)

~~~

### pieces.py

~~~python
from block import *
from collections import Counter
A=[(0,6),(1,6),(0,9),(1,9)]
C=[e for e in B if e not in A+[(6,7),(9,10)]]

~~~

### rel.py

~~~python
from itertools import product,combinations,permutations
from block import B,P
from pieces import A,C
D=lambda xs:(''.join(map(str,xs)))
def calc(E,p,L,terms):
 Q=E+[(v,20+v) for v in p]
 adj=[[j for j,f in enumerate(Q[:i]) if set(e)&set(f)] for i,e in enumerate(Q)]
 x=[]
 rel=set()
 def rec(i):
  if i==len(E):
   cols=[set(terms[j])-set(x[r] for r in adj[i+j]) for j in range(4)]
   rel.update(product(*cols))
   return
  for a in set(L[i])-{x[j] for j in adj[i]}:
   x.append(a)
   rec(i+1);x.pop()
 rec(0)
 return rel
def output(R,terms):
 S,T=[list(product(*terms[i:i+2])) for i in [0,2]]
 print('  ',' '.join(map(D,T)))
 for s in S:
  print(D(s),' '.join(' X' if s+t in R else ' .' for t in T))
 print(len(R))
if __name__=='__main__':
 L=['123', '012', '123', '012', '023', '012', '023', '123', '123', '013', '023', '023', '123', '013', '012', '012']
 T=['012']*4
 for e,p in [(A,[0,1,6,9]),(C,[7,10,2,3]),(B,[0,1,2,3])]:
  R=calc(e,p,[L[B.index(g)] for g in e],T)
  output(R,T)

 assert set(product(*T))-R=={tuple('0101'),tuple('0110')}

~~~

### through.py

~~~python
from pieces import *
from itertools import permutations
def check(E,p):
 inc={v:[i for i,e in enumerate(E) if v in e] for v in set(sum(E,()))}
 t=[2-len(set(e)&set(p)) for e in E]
 n=len(E)
 def calc(t):
  order=sorted(inc,key=lambda v:-int(v in p))
  def rec(i):
   if i==len(order):return 1
   s=0
   for perm in permutations(range(len(inc[order[i]]))):
    g=inc[order[i]]
    if any(t[j]<x for j,x in zip(g,perm)):continue
    for j,x in zip(g,perm):t[j]-=x
    s+=(-1)**sum(x>y for j,x in enumerate(perm) for y in perm[j+1:])*rec(i+1)
    for j,x in zip(g,perm):t[j]+=x
   return s
  return rec(0)
 assert calc(t)==0 and n==10 and sum(t)==16
 M=[[calc([z-(k==i)+(k==j) for k,z in enumerate(t)]) for j in range(n)] for i in range(n)]
 T=[s for s in range(1,1<<n) if all(sum(c for i,c in enumerate(r) if (s>>i)&1)==0 for r in M)]
 print(p,T,flush=True);assert len(T)==1 and T[0]!=1023
if __name__=='__main__':
 for p in [[7,10],[2,3]]:check(C,p)



~~~

### robust.py

~~~python
from rel import *
from itertools import combinations
import networkx as nx
L=['123', '012', '123', '012', '023', '012', '023', '123', '123', '013', '023', '023', '123', '013', '012', '012']
R=calc(B,[0,1,2,3],L,['01234']*4)
assert set(product('01234',repeat=4))-R=={tuple('0101'),tuple('0110')}
print('forbidden',set(product('01234',repeat=4))-R)
T=list(combinations('0123',3))
m=9
for a,b,c,d in product(T,repeat=4):
 G=nx.Graph()
 U=list(product(a,b))
 G.add_nodes_from(U)
 for x,y in U:
  for z,w in product(c,d):
   if (x,y,z,w) in R:G.add_edge((x,y),(z,w,1))
 m=min(m,sum(all((x,y,z,w) in R for z,w in product(c,d)) for x,y in U))
 assert len(nx.bipartite.hopcroft_karp_matching(G,top_nodes=U))==18
print('min full rows',m)

~~~

### cycle.py

~~~python
from itertools import permutations,product
S=list(product(range(3),repeat=2))
def R(a):
 return tuple(sum(1<<j for j,(c,d) in enumerate(S) if ((a==0 or x!=y) and {x,y}=={c,d}) or (a==1 and x==y and c==d and x!=c)) for x,y in S)
def mul(A,B):
 D=[0]*512
 for i in range(1,512):D[i]=D[i&(i-1)]|B[(i&-i).bit_length()-1]
 return tuple(D[i] for i in A)
def link(p,q):
 return tuple(1<<S.index((p[x],q[y])) for x,y in S)
def weak(M,N):
 return all(x&y==x for x,y in zip(M,N))
def run():
 PS=list(permutations(range(3)))
 a,c=R(0),R(1)
 links=[link(p,q) for p in PS for q in PS]
 G=set(mul(mul(mul(a,l),c),m) for l in links for m in links)
 print(len(G))
 cur=set(G)
 for i in range(1,7):
  print(i,len(cur),min(sum((x>>j)&1 for j,x in enumerate(M)) for M in cur),flush=True)
  if i==6:return
  tmp=set(mul(a,b) for a in cur for b in G)
  cur=[]
  for t in sorted(tmp,key=lambda x:sum(k.bit_count() for k in x)):
   if not any(weak(m,t) for m in cur):cur.append(t)
if __name__=='__main__':run()

~~~

### six.py

~~~python
from cycle import S,R
from itertools import combinations,combinations_with_replacement,permutations,product
U=list(combinations_with_replacement(range(3),2))
def trans(h):
 a=set(range(3));b=set(range(h))|set(range(3,6-h))
 T=[]
 for l in combinations(range(9),3):
  T.append({(x,y) for x in a for y in range(3) if any((z not in a or z==x) and (z not in b or z==sorted(b)[y]) for z in l)})
 T=[x for x in T if not any(y<x for y in T)]
 return {tuple(sum(1<<j for j,(u,v) in enumerate(U) if any((x,s) in l and (y,t) in m for x,y in [(a,b),(b,a)] for s,t in [(u,v),(v,u)])) for a,b in U) for l,m in product(T,repeat=2)}
def mul(A,B):
 def get(i):
  w=0
  for j,r in enumerate(B):
   if (1<<j)&i:w|=r
  return w
 return tuple(map(get,A))
def sub(A,B):return all(x&y==x for x,y in zip(A,B))
def minimal(S):
 R=[]
 for a in sorted(S,key=lambda M:sum(x.bit_count() for x in M)):
  if not any(sub(b,a) for b in R):R.append(a)
 return R
if __name__=='__main__':
 D=[trans(h) for h in range(4)]
 C=tuple(sum(1<<j for j,(u,v) in enumerate(U) if (x==y and u==v and x!=u) or x!=y and (x,y)==(u,v)) for x,y in U)
 I=tuple(1<<i for i in range(6))
 P=[tuple(1<<U.index(tuple(sorted((p[x],p[y])))) for x,y in U) for p in permutations(range(3))]
 G=minimal({mul(mul(p,L),q) for d in D[:3] for L in d for p in P for q in P})
 print(U,[len(d) for d in D],len(G),G[:4],flush=True)
 for k in range(4):
  f={mul(mul(p,L),q) for L in D[k] for p in P for q in P}
  print(k,len(f),min(sum(bool(x&(1<<j)) for j,x in enumerate(M)) for M in f))
 cur=[I]
 for i in range(1,9):
  cur=minimal({mul(mul(t,C if i%2==0 else I),g) for t in cur for g in G+[I]})
  print(i,len(cur),min(sum(bool(x&(1<<j)) for j,x in enumerate(M)) for M in cur),flush=True)

~~~

### verify.py

~~~python
from six import *
from block import B,allcf
A=[(0,6),(1,6),(0,9),(1,9)]
C=[e for e in B if e not in A+[(6,7),(9,10)]]
I=tuple(1<<i for i in range(6))
J=tuple(sum(1<<j for j,(u,v) in enumerate(U) if (x==y and u==v and x!=u) or x!=y and (x,y)==(u,v)) for x,y in U)
for E,p,M in [(A,[0,1,6,9],I),(C,[7,10,2,3],J)]:
 R={x[-4:] for x in allcf(E+[(v,12+v) for v in p],3)}
 assert R=={(a,b,c,d) for a,b in S for c,d in S if M[U.index(tuple(sorted((a,b))))]&(1<<U.index(tuple(sorted((c,d)))))}
 print(len(R))
P=[tuple(1<<U.index(tuple(sorted((p[x],p[y])))) for x,y in U) for p in permutations(range(3))]
G=minimal({mul(mul(p,L),q) for h in range(3) for L in trans(h) for p in P for q in P}|{I})
def trace(M):return sum(bool(x&(1<<j)) for j,x in enumerate(M))
print(len(G),min(map(trace,G)))
cur=G
while True:
 nxt=minimal(set(cur)|{mul(a,b) for a in cur for b in G+[J]})
 print(len(nxt),min(map(trace,nxt)),flush=True)
 assert min(map(trace,nxt))
 if set(nxt)==set(cur):break
 cur=nxt

~~~

### extend.py

~~~python
from itertools import combinations,product
from block import B,P
from pysat.solvers import Glucose42
def static(q,targets,cap=50000):
 m=len(B)
 def v(i,c):return i*q+c+1
 pal=range(q)
 # solver1 list membership variables. each list contains 3 colors
 with Glucose42() as l,Glucose42() as r:
  for i in range(m):
   for cs in combinations(pal,q-2):l.add_clause([v(i,c) for c in cs])
   for cs in combinations(pal,4):l.add_clause([-v(i,c) for c in cs])
  for i,e in enumerate(B+P):
   r.add_clause([v(i,c) for c in pal])
   for a,b in combinations(pal,2):r.add_clause([-v(i,a),-v(i,b)])
   for j,f in enumerate((B+P)[:i]):
    if set(e)&set(f):
     for c in pal:r.add_clause([-v(i,c),-v(j,c)])
  for cnt in range(cap):
   if not l.solve():return ('UNSAT',cnt)
   L=l.get_model()
   neg=[i for i in L if i<0]
   for target in targets:
    if r.solve(assumptions=neg+[v(m+i,c) for i,c in enumerate(target)]):
     X=[i for i in r.get_model() if i>0 and i<=m*q]
     l.add_clause([-i for i in X])
     break
   else:
    return ('SAT',cnt,[''.join(str(c) for c in pal if L[v(i,c)-1]>0) for i in range(m)])
  return ('limit',cap)
if __name__=='__main__':
 for q in [4,5]:
  for t in [[(0,0,1,1)],[(0,1,0,1)],[(0,1,0,1),(0,1,1,0)],[(0,0,1,1),(0,0,2,2)],[(0,0,1,1),(0,0,2,2),(0,0,0,0)]]:
   print(q,t,static(q,t,10000),flush=True)

~~~

### lookup.py

~~~python
import requests,json,pathlib,time
base=pathlib.Path(__file__).resolve().parent
queries={
"pal":"https://data.palomar-registry.org/api/v1/results?q=edge+choosability",
"pal2":"https://data.palomar-registry.org/api/v1/results?q=list+edge+counterexample",
"arxiv":"https://export.arxiv.org/api/query?search_query=all:%22edge%20choosability%22%20OR%20all:%22list%20edge%20colouring%22%20OR%20all:%22list%20edge%20coloring%22&sortBy=submittedDate&sortOrder=descending&max_results=20",
"git":"https://api.github.com/search/repositories?q=choosability+OR+list-edge-colouring+OR+list-edge-coloring&sort=updated&per_page=45",
"solver":"https://raw.githubusercontent.com/pysathq/pysat/master/pysat/solvers.py",
"ref":"https://api.crossref.org/works?query.bibliographic=static+list+edge+colouring+choosability+counterexample+small+graphs+sat+solver&rows=12",
"al":"https://raw.githubusercontent.com/david44hello/paper_list_edge_colouring_colour_supports/main/README.md",
}
for name,url in queries.items():
    try:
        r=requests.get(url,timeout=10)
        print(name,r.status_code,len(r.content),flush=True)
        if r.ok:
            (base/('online.'+name)).write_bytes(r.content)
    except Exception as e: print(name,e,flush=True)

~~~

### cross.py

~~~python
from pieces import *
from itertools import permutations
def check(E,p):
 inc={v:[i for i,e in enumerate(E) if v in e] for v in set(sum(E,()))}
 t=[2-len(set(e)&set(p)) for e in E]
 n=len(E)
 def calc(t):
  order=sorted(inc,key=lambda v:-int(v in p))
  def rec(i):
   if i==len(order):return 1
   s=0
   for perm in permutations(range(len(inc[order[i]]))):
    g=inc[order[i]]
    if any(t[j]<x for j,x in zip(g,perm)):continue
    for j,x in zip(g,perm):t[j]-=x
    s+=(-1)**sum(x>y for j,x in enumerate(perm) for y in perm[j+1:])*rec(i+1)
    for j,x in zip(g,perm):t[j]+=x
   return s
  return rec(0)
 assert n==10 and sum(t)==16
 a=calc(t)
 if a:
  print(p,a)
  return
 M=[[calc([z-(k==i)+(k==j) for k,z in enumerate(t)]) for j in range(n)] for i in range(n)]
 T=[s for s in range(1,1<<n) if all(sum(c for i,c in enumerate(r) if (s>>i)&1)==0 for r in M)]
 print(p,T,flush=True);assert len(T)==1 and T[0]!=1023
if __name__=='__main__':
 for p in combinations([7,10,2,3],2):check(C,p)



~~~

### allocate.py

~~~python
import networkx as nx
# blocks C_i and B_i, i mod n, two parallel links to B_i, one each to B_(i+-1)
for n in [3,4,6,9,23]:
 E=[(i,(i+j)%n,j) for i in range(n) for j in (0,0,1,-1)]
 G=nx.Graph()
 for r,(i,j,k) in enumerate(E):
  for s in (0,1):G.add_edge(('b',j),('c',i,s),weight=1)
 M=nx.max_weight_matching(G,maxcardinality=True)
 assert len(M)==n
 print(n,len(M))

~~~
