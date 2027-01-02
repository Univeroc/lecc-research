# K₂,₃ 的常数权重总能给出三口差积首项

2027-01-01 · 接[任意六表的常数权重](LECC_U3_DIFF_K23.md)、[可迭代替换的输入](LECC_MONIC_POLES.md)及[真实解的多项式权重](LECC_BOUNDARY_PRODUCT.md#ideal)。手证结合有限计算。附两份可复核程序及完整输出。两份程序由本轮同一作者编写并运行，未经过独立审稿，有限覆盖没有在 Lean 内核中重放。

## 0　结论

**定理 1。** 给 $K_{2,3}$ 任意六张内部三元表。把两点侧记为两行，三点侧记为三列，给每一列接一个口。用代数独立的 $z_a$ 表示全部出现过的真名，取 $R=\mathbb Q[z_a]$，$F=\operatorname{Frac}(R)$。口变量为 $X_1,X_2,X_3$。对每份真实正常内边列表解 $f$ 定义

$$
 A_f(X)=\prod_{i=1}^3
          (X_i-z_{f(1,i)})(X_i-z_{f(2,i)}).
$$

总能为各 $f$ 同时选取**不含口变量的权重** $w_f\in F$，使

$$
 \sum_f w_f A_f(X)
  =\Delta_3(X)+\sum_{0<|\rho|\le3}c_\rho D^\rho\Delta_3(X),
 \qquad c_\rho\in R,\qquad \deg_z c_\rho\le|\rho|.                    \tag{1}
$$

这里 $\Delta_3=\prod_{i<j}(X_j-X_i)$，$D_i$ 为将 $X_i$ 的幂降一次的线性算子，常数降为零，不乘幂次。$\rho$ 为三元多重指标。非零 $c_\rho$ 还可取为恰 $|\rho|$ 次的齐次式。权重本身可有真名分母，合并后的系数均为真名多项式。有限多个应用可以同时专化到互异有理数，避开使用到的非零分母。这里没有要求预先指定的每一种数值编码都保持所有秩。

(1) 给出的正是[可迭代替换 §1 式 (2)](LECC_MONIC_POLES.md)在 $k=3$ 的输入。固定一份非零口色代入，左侧至少一项非零，故一份真实内解可同时避开这三个口色。所有权重只依赖内表，不先读取外部口表。若任一内表更长，先取三项即可。

**进一步的判定。** 可以取右侧恰为 $\Delta_3$，当且仅当每个三口色两两不同的字都可接回。此处仍指上述独立真名下的常数权重。六表按真名改名、换行、换列归并后共有 206197 个轨道。其中 200937 个可以直接取差积。余下 5260 个的低次修正不可全部去掉，但 (1) 仍成立。

**与已有结论的关系。** [旧手证 §3](LECC_U3_DIFF_K23.md)在三列色名差不同时给出二次的非零常数权重。[此前的缩星规则转行列式 §5.1](LECC_U3_DIFF_SEPARABLE.md)借助既有六表覆盖能给出首项为差积的可读回多项式。本文证明两项可同时成立，并给出常数张成的确切子空间。没有把同一片原有的最小坏图排除重复计数。

在线检查　必须先读取六张内表，才能列出真实内解和禁止的口色字。  
核定向检查　只对 $K_{2,3}$ 的真实赋值、有限秩和行列式进行检验。  
DP 检查　同一真名在所有内边和口上是同一个不定元，任意局部对应不保留取值方程。

## 1　常数张成与禁字方程

令 $V$ 为 $F$ 上每个口变量次数至多二的多项式空间，维数 27。取

$$
 W=\operatorname{span}_F\{A_f:f\text{ 是真实正常内解}\}\subseteq V .
$$

每列的两张内表并记为 $M_i$，$3\le |M_i|\le6$。令 $Z$ 为在 $\prod_i M_i$ 中没有真实内解可以逐列同时避开的口色字。每个 $y\in Z$ 定义一个取值泛函

$$
 E_y(P)=P(z_{y_1},z_{y_2},z_{y_3}),\qquad
 N=\bigcap_{y\in Z}\ker E_y\subseteq V.
$$

逐定义有 $W\subseteq N$。即使考虑任意外部新名，也只需网格内的这些方程。确实，如果某个不可行字有列外新名，该位置没有实际避色限制。任意将所有这类位置换成各自的列内名字，所得字仍不可行。在这些自由位置上，属于 $N$ 的多项式就在各轴至少三个值的完整子网格为零，因而代入原字也为零。

**定理 2。** 除了两行分别恒定且这两套三元表彼此不交的一个轨道外，恒有 $W=N$。例外轨道上 $\dim N=21$，$\dim W=19$。§2 写出在这个轨道要补的两个一次线性方程。特别地，对本图的逐变量二次多项式，允许一般多项式权重和只许常数权重之间的差别由该例外完全刻画。

### 1.1　为何有限域计算足以证明等式

写 $M$ 的行为所有真实 $A_f$ 的 27 项系数，写 $B$ 的行为所有 $E_y$ 在对偶基中的坐标。则 $MB^\mathsf T=0$ 是整系数真名多项式恒等式。记 $r,s$ 是给真名赋模素数值后这两矩阵的秩。有

$$
 r\le\operatorname{rank}_F M,\qquad s\le\operatorname{rank}_F B,
 \qquad \operatorname{rank}_F M+\operatorname{rank}_F B\le27.           \tag{2}
$$

模素数后非零的子式在整数多项式环里不可能为零，因此前两个下界成立。只要 $r+s=27$，三个不等式就全取等，得到 $W=N$。若 $r=27$，可直接结束该轨道，因非空 $Z$ 总会提供至少一个非零泛函。这里使用两个秩的下界，不从一次模域线性方程可解直接推出特征零下可解。

两份程序分别得到 206196 个轨道满足 $r+s=27$。余下一轨均得到 $r=19,s=6$，并单独核实六表支撑及六个禁字。

## 2　唯一差两维的情形

设两行的恒定三表分别为 $U,V_0$，$U\cap V_0=\varnothing$，$T=U\cup V_0$。每个内解恰用遍这六个真名。每行选出排列，两个排列独立就能得到全部内解。口色字不可行当且仅当三个口都是同一个属于 $T$ 的名字。理由是每行三张三元表各至多删一项，Hall 失败只能三张同为一套二元余表。因此六个对角点给出全部方程。它们线性无关，因为 $P(X_1,X_2,X_3)\mapsto P(t,t,t)$ 的像含 $1,t,\ldots,t^5$，六个不同点可独立插值。

写 $p(t)=\prod_{c\in T}(t-z_c)$，$\epsilon_c=1$ 当 $c\in U$，$\epsilon_c=-1$ 当 $c\in V_0$。定义

$$
 H_i(P)=\sum_{c\in T}\frac{\epsilon_c}{p'(z_c)}
                   \frac{\partial P}{\partial X_i}(z_c,z_c,z_c).
$$

$A_f$ 的六个线性因子分别使用 $T$ 中的六个真名。对 $c$ 对应的因子所在列求偏导并在全 $z_c$ 处取值，得到 $p'(z_c)$。其余列的偏导在该处为零。每列一上一下，故 $H_i(A_f)=0$。于是 $W\subseteq N\cap\ker H_1\cap\ker H_2$。

这两个额外条件在 $N$ 上独立。固定 $a\in U,b\in V_0$。对 $i=1,2$，取 $P_i=(X_i-X_3)R_i(X)$。把 $T\setminus\{a,b\}$ 的四个线性因子分给三个变量，在第 $i$ 个及第三个变量各放一个，在其余一个变量放两个，乘成 $R_i$。所得 $P_i$ 逐变量次数至多二，且在整条对角线上为零。$H_j(P_i)=0$ 当 $j\in\{1,2\}\setminus\{i\}$，而

$$
 H_i(P_i)=\frac1{z_a-z_b}-\frac1{z_b-z_a}
          =\frac2{z_a-z_b}\ne0.
$$

所以右侧交空间维数 $27-6-2=19$。§1 的秩下界给出

$$
 W=N\cap\ker H_1\cap\ker H_2.
$$

$\Delta_3$ 在对角线上连同一阶偏导都为零，故本轨道 $\Delta_3\in W$。也可以直接使用[旧手证 §4 的两行不交情形](LECC_U3_DIFF_K23.md)。

## 3　真名次数满足要求的行列式

在其他轨道已有 $W=N$，只需构造在 $Z$ 上消失的目标式。设 $T_0$ 把三维列向量往下移一格并在首格补零，$V_0(x)=(1,x,x^2)^\mathsf T$。给每个位置一套至多两个名字的集合 $S_i$，取

$$
 Q_S(X)=\det\left[
       \left(\prod_{a\in S_i}(I-z_aT_0)\right)V_0(X_i)
             \right]_{i=1}^3 .                                      \tag{3}
$$

这里方括号指列。矩阵 $T_0^d$ 在该列上产生第 $i$ 个变量降幂 $d$ 次的效果。按列多线性展开，最高项恰为 $\Delta_3$，$D^\rho\Delta_3$ 的系数为
$\prod_i(-1)^{\rho_i}e_{\rho_i}(z_{S_i})$，其中 $e_s$ 为初等对称函数，超过集合大小时取零。故真名次数满足 (1)。程序依次查以下条件。

1. $Z$ 中没有三名互异的字。取全部 $S_i$ 为空，直接用 $\Delta_3$。
2. $Z$ 在各个位置的投影至多有两个名字。令 $S_i$ 为对应投影。每列最后一项为 $X_i^{2-|S_i|}\prod_{a\in S_i}(X_i-z_a)$。在任何禁字上末行全零。
3. 各列可选一个名字 $s_i\in M_i$，在每个禁字 $y$ 上，忽略满足 $y_i=s_i$ 的位置后，余下至多一种不同名字。取 $S_i=\{s_i\}$。每列最后两项为 $(X_i-z_{s_i})(1,X_i)^\mathsf T$，在禁字上这两行秩至多一。

因此 $Q_S\in N=W$。这给出同一组常数权重和 (1) 的低次真名多项式。这里没有通过把权重通分而乘上额外真名因子来获得首项。若需显式权重，可以在实际 $M$ 中取一组线性无关的行形成基底，按 $Q_S$ 的系数向量解回即可。

反向，若某个禁字三名不同，$\Delta_3$ 在它上面非零，所以它本身不属于 $W$。因此直接取差积的判定也是充要的。§1 所述自由位置插值保证对任意列外新名同样成立。

## 4　有限覆盖如何复核

### 4.1　输入分类

固定上行三格、下行三格的次序。每个出现的真名对应一个非空六位支撑码，位 $i$ 表示该名在第 $i$ 张表里。六张三表按真名置换取商后，恰对应各位总出现次数都是三的支撑码多重集。一共 18 个表项，最多 18 种真名。再取换行及同步换列产生的 $2\cdot3!=12$ 个位置置换。两层归并都保留内解、禁字及取值方程。换列若改变 $\Delta_3$ 的符号，整体权重乘相同的符号即可。

[第一份程序](LECC_U3_DIFF_DELTA.cpp)按支撑码非增次序生成。若当前仍未占满三次的最高位为 $b$，下一码必须含它，否则后续更小的码永远补不到该位。枚举所有只用未满位、含 $b$ 并不超过前一码的选择。因此不重不漏。再对支撑码重数从高码到低码取字典序最大代表。

[第二份程序](LECC_U3_DIFF_DELTA_EVAL.cpp)逐张加入三元表。在已有表中支撑相同的真名可互换，每组只选其初段，另可用至多三个新名。按前缀归纳，这正给出全部改名轨道。第二次取商按支撑码从低码到高码取字典序最小的重数串。部分对称轨道的稳定子非平凡，不能直接把总数除以十二。两种生成思路与[早期六表覆盖](LECC_STAR_PORTS.md#k23)相通，本次检验的是 27 维常数张成和禁字泛函之间的等式。

### 4.2　秩与禁字的两种实现

第一份用模 8191 的单项式系数坐标。枚举每个格的三种选择，在 $3^6=729$ 个选择上筛同行、同列的互异条件。每列的三个系数按 $z_a z_b,-z_a-z_b,1$ 排列，三列作张量积。取值泛函用 $1,z_c,z_c^2$ 的张量积。高斯消元逐行归一化，核查了每个非零剩余类的乘法逆元。第二份用模 32749 的网格取值坐标。按两行各自所有互异代表的配对生成内解，用 $0,1,2$ 三点的张量网格评价 $A_f$。对偶取值在单个变量上用

$$
 ((t-1)(t-2),-2t(t-2),t(t-1)),
$$

即拉格朗日插值系数的两倍。总的常数倍 $2^3$ 不影响秩。第二份用交叉相乘消元，不需逆元表，并试除核实模数为素数。两份分别固定不同的互异真名数值。有限域计算只用于式 (2) 的两项下界。第二份中消元的有符号整数中间量小于 $2\cdot32749^2<2^{31}$，三因子连乘逐步取模。

若 $W$ 已证满秩，直接使用 $\Delta_3$。否则程序遍历了全部合法内解，对 $M_1\times M_2\times M_3$ 的每个格检验是否存在同时避开三项的同一份内解，至多 $6^3=216$ 格。没有这样的解才记入 $Z$。对 $Z$ 消元并检查 §3 的条件。两份程序对唯一缺两维的轨道还检查了支撑、禁字数量和每个禁字的对角性。两份程序各自运行所得总数与分项一致。

| 项目 | 轨道数 |
| --- | ---: |
| 仅按真名置换 | 2406208 |
| 再按换行和换列 | 206197 |
| 真实常数张成的维数为 27 | 196474 |
| 取值方程完整刻画常数张成 | 206196 |
| 无全异禁字且方程完整 | 200936 |
| 各列投影至多两名，需低次项 | 5245 |
| 每列忽略一名，需低次项 | 15 |
| 两行各自恒定且不交的例外，可直接取差积 | 1 |

所以 $200936+1=200937$ 个轨道允许直接取 $\Delta_3$。$5245+15=5260$ 个轨道不能直接取 $\Delta_3$，却都能使用 (3)。

### 4.3　编译方法

两份程序均使用 C++20，实际编译为 Clang 23.1.8，优化选项 `-O3`，启用 `-Wall -Wextra -Werror`。程序自带固定数值，不依赖额外输入。禁用断言时拒绝编译。

~~~sh
clang++ -std=c++20 -O3 -Wall -Wextra -Werror LECC_U3_DIFF_DELTA.cpp -o delta
clang++ -std=c++20 -O3 -Wall -Wextra -Werror LECC_U3_DIFF_DELTA_EVAL.cpp -o delta_eval
./delta
./delta_eval
~~~

## 5　范围和检索

本轮查 [Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20coloring)及[英式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20colouring)，修订 4749，兼查 GitHub、OpenAlex、Crossref 的 list edge coloring / colouring、K₂,₃、Vandermonde、Alon–Tarsi、Latin rectangles 和插值。arXiv API 的两种通用检索和两个专题组合检索返回 429，Crossref 部分查询亦为 429。单篇页面仍可访问。查 [Dvořák 的 Alon–Tarsi 实现](https://arxiv.org/abs/2301.06571)、[McDonald](https://arxiv.org/html/1508.01820v1)、[Yokoi](https://arxiv.org/html/1707.05417)、[逐色支撑源文件](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/main/paper/list_edge_colouring_colour_supports_v1.tex)和 Goldbach [条件归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/SubcubicExactConditionalEliminator.lean)、[离线接口](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean)。所查资料没有提供一般静态 LECC 证明。未据此判断首创性。

这里的张成等式针对 $K_{2,3}$ 及三元表。没有得到任意 $k$ 的 $K_{k-1,k}$ 全部逐边异表均有 (1)，也没有得到任意三口图都能提供这种证书。单独为了可迭代替换使用 (1) 的右侧，可沿用已有六表覆盖给出的多项式读回。本轮补全的是同一首项在真解常数张成中的存在和全部取值约束何时足够。

## 6　LECC_U3_DIFF_DELTA.cpp

SHA256

~~~text
F3289B5F973983E94877565710B5931FF99EE189444067F18F779ED5F4DDE2CF
~~~

实际运行输出

~~~text
mod 8191 values 3951 7106 5295 5478 7573 5960 7627 4562 4505 5948 5855 8000 6607 1084 7223 6592 6321 4212
labelled 2406208 classes 206197
rank 6 count 1 distinct 0 gap 0
rank 11 count 1 distinct 0 gap 0
rank 12 count 2 distinct 2 gap 0
rank 16 count 3 distinct 2 gap 0
rank 19 count 11 distinct 10 gap 1
rank 20 count 2 distinct 2 gap 0
rank 21 count 5 distinct 0 gap 0
rank 22 count 5 distinct 0 gap 0
rank 23 count 22 distinct 15 gap 0
rank 24 count 196 distinct 0 gap 0
rank 25 count 302 distinct 200 gap 0
rank 26 count 9173 distinct 5029 gap 0
rank 27 count 196474 distinct 0 gap 0
delta 200936 projections 5245 singles 15 exceptional 1
PASS
~~~

~~~cpp
// K_2,3: exact lower bounds for actual products and forbidden evaluations.
// The generic characteristic-zero argument and the one exception are in the report.
#ifdef NDEBUG
#error Enable assertions for this verifier.
#endif
#include <bit>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
using namespace std;
constexpr int p=8191;
using list3=array<int,3>;
using vec=array<int,27>;
static int inv[p], code[18], support_count[64], symmetry[12][64], perm[729][6];
static int assigned[6][3], size_now[6];
static int labelled, classes, bucket[28], with_distinct[28], gap[28], mode[4];
static int residue(int x){int t=x%p; return t<0?t+p:t;}
struct Basis {
    vec rows[27]{};
    int rank=0;
    int reduce(vec &v)const{
        for(int i=0;i<27;i++){
            int a=v[i];
            if(!a) continue;
            if(!rows[i][i]) return i;
            for(int j=i;j<27;j++) v[j]=(v[j]+p*p-a*rows[i][j])%p;
        }
        return 27;
    }
    void add(vec v){
        int i=reduce(v);
        if(i==27) return;
        int a=inv[v[i]];
        for(int j=i;j<27;j++) rows[i][j]=v[j]*a%p;
        rank++;
    }

};
static bool representative(){
    for(int h=1;h<12;h++)for(int m=63;m>0;m--){
        int v=support_count[symmetry[h][m]];
        if(v>support_count[m]) return false;
        if(v<support_count[m]) break;
    }
    return true;
}
static void setup(){
    inv[1]=1;
    for(int i=2;i<p;i++) inv[i]=p-(p/i)*inv[p%i]%p;
    for(int i=1;i<p;i++)assert(i*inv[i]%p==1);
    int h=0;
    list3 ord{0,1,2};
    do {
        for(int swap=0;swap<2;swap++){
            for(int m=1;m<64;m++)for(int i=0;i<6;i++)if(m>>i&1){
                int b=((i/3)^swap)*3+ord[i%3];
                symmetry[h][m]|=1<<b;
            }
            h++;
        }
    }while(next_permutation(ord.begin(),ord.end()));
    assert(h==12);

    bool seen[729]={};
    for(int n=0;n<729;n++){
        int z=(n*271)%729;
        assert(!seen[z]); seen[z]=true;
        for(int i=0;i<6;i++,z/=3) perm[n][i]=z%3;
    }
}
static void specialize(){
    uint32_t x=73951u;
    for(int i=0;i<18;i++){
        do{
            x=x*1664525u+1013904223u;
            code[i]=int(x%(p-1))+1;
        }while(find(code,code+i,code[i])!=code+i);
    }
}
static list3 used[729], bad[216];
static int countUsed;
static bool singles(int n,int a,int b,int c){
    // After discarding all positions equal to the chosen name there,
    // every remaining name must be the same.
    const list3 ignore{a,b,c};
    for(int m=0;m<n;m++){
        int seen=-1;
        for(int i=0;i<3;i++){
            int x=bad[m][i];
            if(x==ignore[i])continue;
            if(seen!=-1 && x!=seen)return false;
            seen=x;
        }
    }
    return true;
}
static Basis span(){
    countUsed=0;
    Basis basis;
    list3 C[3][3][3];
    for(int col=0;col<3;col++)for(int i=0;i<3;i++)for(int j=0;j<3;j++){
        int a=code[assigned[col][i]],b=code[assigned[col+3][j]];
        C[col][i][j]={a*b%p,residue(-a-b),1};
    }
    for(const auto &w:perm){
        int a=assigned[0][w[0]],b=assigned[1][w[1]],c=assigned[2][w[2]];
        if(a==b||a==c||b==c)continue;
        int d=assigned[3][w[3]],e=assigned[4][w[4]],f=assigned[5][w[5]];
        if(d==e||d==f||e==f||a==d||b==e||c==f)continue;
        vec coef{}; int h=0;
        for(int s:C[0][w[0]][w[3]]) for(int t:C[1][w[1]][w[4]]){
            int st=s*t%p;
            for(int u:C[2][w[2]][w[5]])coef[h++]=st*u%p;
        }
        used[countUsed++]={1<<a|1<<d,1<<b|1<<e,1<<c|1<<f};
        basis.add(coef);
        if(basis.rank==27)break;
    }
    return basis;
}
static void assess(){
    labelled++;
    if(!representative())return;
    classes++;
    Basis W=span(); int r=W.rank;
    bucket[r]++;
    if(r==27){mode[0]++;return;}
    int cols[3]={};
    for(int i=0;i<6;i++)for(int t:assigned[i])cols[i%3]|=1<<t;
    Basis Z;
    int bcount=0,dist=0;
    unsigned proj[3]={};
    for(int i=0;i<18;i++)if(cols[0]>>i&1)
    for(int j=0;j<18;j++)if(cols[1]>>j&1)
    for(int k=0;k<18;k++)if(cols[2]>>k&1){
        bool feasible=false;
        for(int m=0;m<countUsed;++m){
            auto v=used[m];
            if(((v[0]>>i|v[1]>>j|v[2]>>k)&1)==0){feasible=true;break;}
        }
        if(feasible)continue;
        assert(bcount<216);
        bad[bcount++]={i,j,k};
        proj[0]|=1u<<i; proj[1]|=1u<<j; proj[2]|=1u<<k;
        if(i!=j&&i!=k&&j!=k)dist++;
        vec e{};int z=0;
        for(int x:{1,code[i],code[i]*code[i]%p})
        for(int y:{1,code[j],code[j]*code[j]%p})
        for(int t:{1,code[k],code[k]*code[k]%p})e[z++]=(x*y%p)*t%p;
        Z.add(e);
    }
    assert(r+Z.rank<=27);
    if(dist) with_distinct[r]++;
    if(r+Z.rank<27){
        gap[r]++;
        assert(support_count[7]==3 && support_count[56]==3);
        assert(r==19 && Z.rank==6 && bcount==6);
        for(int m=0;m<bcount;m++)assert(bad[m][0]==bad[m][1]&&bad[m][1]==bad[m][2]);
        mode[3]++;
        return;
    }
    if(!dist){mode[0]++; return;}
    if(popcount(proj[0])<=2 && popcount(proj[1])<=2 && popcount(proj[2])<=2){
        mode[1]++;
        return;
    }
    for(int i=0;i<18;i++)if(cols[0]>>i&1)
    for(int j=0;j<18;j++)if(cols[1]>>j&1)
    for(int k=0;k<18;k++)if(cols[2]>>k&1){
        if(singles(bcount,i,j,k)){mode[2]++;return;}
    }
    assert(false && "missing determinant certificate");
}
// List the nonempty six-bit supports of true colors in nonincreasing order.
static void search(int depth,int last){
    int available=0;
    for(int c=0;c<6;c++) if(size_now[c]<3)available|=1<<c;
    if(!available){assess();return;}
    assert(depth<18);
    int high=1;while(2*high<=available) high*=2;
    for(int m=available;m>=high;m=(m-1)&available){
        if(m>last)continue;
        support_count[m]++;
        for(int c=0;c<6;c++) if(m>>c&1) assigned[c][size_now[c]++]=depth;
        search(depth+1,m);
        for(int c=0;c<6;c++) if(m>>c&1)size_now[c]--;
        support_count[m]--;
    }
}
int main(){
    setup(); specialize();
    printf("mod %d values",p);
    for(int v:code)printf(" %d",v);
    puts("");
    search(0,63);
    printf("labelled %d classes %d\n",labelled,classes);
    for(int i=0;i<=27;i++)if(bucket[i])
        printf("rank %d count %d distinct %d gap %d\n",i,bucket[i],with_distinct[i],gap[i]);
    printf("delta %d projections %d singles %d exceptional %d\n",
           mode[0],mode[1],mode[2],mode[3]);
    assert(labelled==2406208 && classes==206197);
    assert(mode[0]+mode[1]+mode[2]+mode[3]==classes && mode[3]==1);
    puts("PASS");
}
~~~

## 7　LECC_U3_DIFF_DELTA_EVAL.cpp

SHA256

~~~text
B0D83DF434C11EDE40BDCF93F424F05F0C84E4E63F1A9C6D52D3551854A22C3C
~~~

实际运行输出

~~~text
prime 32749 labelled 2406208 classes 206197
rank 6 count 1
rank 11 count 1
rank 12 count 2
rank 16 count 3
rank 19 count 11
rank 20 count 2
rank 21 count 5
rank 22 count 5
rank 23 count 22
rank 24 count 196
rank 25 count 302
rank 26 count 9173
rank 27 count 196474
delta 200936 projections 5245 singles 15 exceptional 1
PASS
~~~

~~~cpp
// A second K_2,3 check: build one list at a time and work in evaluation coordinates.
#ifdef NDEBUG
#error Enable assertions for this verifier.
#endif
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
constexpr int P=32749;
constexpr array<int,18> point{7073,20092,16376,30886,9685,9897,15273,6625,7479,
                            22567,31495,4834,29572,25495,30644,30419,7014,895};
using Triple=array<int,3>;
using Row=array<int,27>;
using Family=array<Triple,6>;
using Mask=array<int,18>;
static int seen_count,orbit_count,rank_count[28],cases[4];
static int move_mask[12][64];
static Family L;
static int mod(int t){int r=t%P;return r<0?r+P:r;}
static void initialize(){
    for(int i=2;i*i<=P;i++)assert(P%i);
    for(int i=0;i<18;i++){
        assert(2<point[i]&&point[i]<P);
        for(int j=0;j<i;j++)assert(point[i]!=point[j]);
    }
    int s=0;
    for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b)
    for(int flip:{0,1}){
        const int pi[3]={a,b,3-a-b};
        for(int m=0;m<64;m++)for(int v=0;v<6;v++)if(m&(1<<v)){
            int u=pi[v%3]+3*(flip?1-v/3:v/3);
            move_mask[s][m]|=1<<u;
        }
        ++s;
    }
    assert(s==12);
}
struct Rref {
    Row data[27]{};
    int rank=0;
    void insert(Row w){
        for(int i=26;i>=0;i--){
            int a=w[i],b=data[i][i];
            if(!a)continue;
            if(!b){data[i]=w;++rank;return;}
            for(int j=0;j<i;j++)w[j]=(b*w[j]-a*data[i][j]+P*P)%P;
        }
    }
};
static Row outer(const Triple &x,const Triple &y,const Triple &z){
    Row r{}; int n=0;
    for(int a:z)for(int b:y)for(int c:x)r[n++]=(a*b%P)*c%P;
    return r;
}
static Triple sample(int a,int b){
    // Quadratic with these two roots evaluated at 0, 1, 2.
    a=point[a]; b=point[b];
    return {a*b%P,(1-a)*(1-b)%P,(2-a)*(2-b)%P};
}
static Triple lagrange(int c){
    // Twice the three Lagrange weights at the color c.
    int t=point[c];
    return {(t-1)*(t-2)%P,mod(-2*t*(t-2)),t*(t-1)%P};
}
static vector<Triple> transversals(int offset){
    vector<Triple> v;
    for(int a:L[offset])for(int b:L[offset+1])for(int c:L[offset+2])
        if(a!=b&&a!=c&&b!=c)v.push_back({a,b,c});
    return v;
}
static bool repeated(const Triple &v){return v[0]==v[1]||v[0]==v[2]||v[1]==v[2];}
static bool single_ok(const vector<Triple> &bad,const Triple &omit){
    for(auto v:bad)for(int i=0;i<3;i++)for(int j=0;j<i;j++){
        if(v[i]!=v[j]&&v[i]!=omit[i]&&v[j]!=omit[j])return false;
    }
    return true;
}
static void verify(){
    ++orbit_count;
    auto top=transversals(0),bottom=transversals(3);
    const int m=int(top.size()),n=int(bottom.size());
    assert(m>0&&n>0);
    Rref W;
    vector<array<Triple,2>> real;
    for(int step=0;step<n*m;step++){
        Triple a=top[step%m],b=bottom[(step/m+step%m)%n];
        if(a[0]==b[0]||a[1]==b[1]||a[2]==b[2])continue;
        real.push_back({a,b});
        W.insert(outer(sample(a[0],b[0]),sample(a[1],b[1]),sample(a[2],b[2])));
        if(W.rank==27){++rank_count[27];++cases[0];return;}
    }
    ++rank_count[W.rank];
    array<vector<int>,3> col;
    for(int i=0;i<3;i++){
        for(int j:{i,i+3})for(int c:L[j])col[i].push_back(c);
        sort(col[i].begin(),col[i].end());
        col[i].erase(unique(col[i].begin(),col[i].end()),col[i].end());
    }
    Rref Z;
    vector<Triple> bad;
    for(int x:col[0])for(int y:col[1])for(int z:col[2]){
        Triple v{x,y,z};
        bool forb=true;
        for(auto &sol:real){
            bool ok=true;
            for(int i=0;i<3;i++)if(v[i]==sol[0][i]||v[i]==sol[1][i])ok=false;
            if(ok){forb=false;break;}
        }
        if(forb){
            bad.push_back(v);
            Z.insert(outer(lagrange(x),lagrange(y),lagrange(z)));
        }
    }
    if(W.rank+Z.rank!=27){
        assert(W.rank==19&&Z.rank==6&&bad.size()==6);
        assert(L[0]==L[1]&&L[0]==L[2]&&L[3]==L[4]&&L[3]==L[5]);
        for(int a:L[0])for(int b:L[3])assert(a!=b);
        for(auto v:bad)assert(v[0]==v[1]&&v[0]==v[2]);
        cases[3]++;
    }else if(all_of(bad.begin(),bad.end(),repeated)){
        cases[0]++;
    }else{
        bool project=true;
        for(int i=0;i<3;i++){
            array<bool,18> used{};
            for(auto v:bad)used[v[i]]=true;
            if(count(used.begin(),used.end(),true)>2)project=false;
        }
        if(project){cases[1]++;return;}
        for(int x:col[0])for(int y:col[1])for(int z:col[2]){
            if(single_ok(bad,{x,y,z})){cases[2]++;return;}
        }
        assert(false&&"no candidate polynomial");
    }
}
static void complete(const Mask &t,int n){
    ++seen_count;
    // Minimize the multiplicities indexed by masks in INCREASING order.
    array<int,64> count{};
    for(int i=0;i<n;i++)++count[t[i]];
    for(int j=1;j<12;j++){
        for(int m=1;m<64;m++){
            int u=count[move_mask[j][m]];
            if(u==count[m])continue;
            if(u<count[m])return;
            break;
        }
    }
    verify();
}
static void add_list(int i,int n,Mask t){
    if(i==6){complete(t,n);return;}
    // Equal incidence on all earlier lists means interchangeable labels.
    // Choose an initial segment in each class, including fresh labels.
    int before[18]={};
    assert(n+3<=18);
    for(int a=0;a<n+3;a++)for(int b=0;b<a;b++)if(t[a]==t[b])before[a]|=1<<b;
    for(int a=0;a<=n;a++)if(!before[a])
    for(int b=a+1;b<=n+1;b++)if((before[b]&~(1<<a))==0)
    for(int c=b+1;c<=n+2;c++)if((before[c]&~((1<<a)|(1<<b)))==0){
        L[i]={a,b,c};
        Mask next=t;
        for(int v:L[i])next[v]|=1<<i;
        add_list(i+1,max(n,c+1),next);
    }
}
int main(){
    initialize();
    add_list(0,0,Mask{});
    printf("prime %d labelled %d classes %d\n",P,seen_count,orbit_count);
    for(int i=0;i<28;i++)if(rank_count[i])printf("rank %d count %d\n",i,rank_count[i]);
    printf("delta %d projections %d singles %d exceptional %d\n",
           cases[0],cases[1],cases[2],cases[3]);
    assert(seen_count==2406208&&orbit_count==206197&&cases[3]==1);
    assert(cases[0]+cases[1]+cases[2]+cases[3]==orbit_count);
    puts("PASS");
}
~~~
