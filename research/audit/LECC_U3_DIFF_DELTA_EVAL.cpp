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
