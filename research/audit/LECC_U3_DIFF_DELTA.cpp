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
