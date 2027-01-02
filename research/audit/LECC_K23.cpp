// Three boundary requests at K_{2,3}. Each colour is one bit.
// All input lists have size 3. Representatives use ordered colours
// grouped by their incidence pattern on the lists already chosen.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std;
using U = unsigned;
using T = array<U,3>;
struct Bits {
    U b;
    Bits begin() const {return {b};}
    Bits end() const {return {0};}
    bool operator!=(const Bits& o) const {return b!=o.b;}
    void operator++(){b&=b-1;}
    U operator*() const {return b & -b;}
};
static U a[6];
static long long stats[10];
constexpr U D = 1u<<20;
static vector<T> bad;
static bool blocked(const U x, const U y, U &z){
    // Only a colour in every possible pair on the last column can block.
    for(U s:Bits{a[0]&~x}) for(U t:Bits{a[1]&~(y|s)})
    for(U u:Bits{a[3]&~(x|s)}) for(U v:Bits{a[4]&~(y|t|u)}){
        for(U m:Bits{a[2]&~(s|t)}) for(U n:Bits{a[5]&~(u|v|m)}){
            z &= m | n;
            if(!z) return false;
        }
    }
    return true;
}
static bool pairTest(const T& removed){
    for(auto c:bad) {
        U used=0;
        for(int i=0;i<3;++i) if(removed[i]!=c[i]) used |= c[i];
        if(popcount(used)>=2) return false;
    }
    return true;
}
static void assess(){
    ++stats[0];
    U q[3]={};
    bool distinct=false;
    bad.clear();
    for(U x:Bits{a[0]|a[3]|D}) for(U y:Bits{a[1]|a[4]|(D<<1)}) {
        U z=a[2]|a[5]|(D<<2);
        if(!blocked(x,y,z)) continue;
        for(U c:Bits{z}) {
            bad.push_back({x,y,c});
            q[0]|=x;q[1]|=y;q[2]|=c;
            distinct |= x!=y && y!=c && x!=c;
        }
    }
    if(bad.empty()){++stats[1]; return;}
    if(!distinct){++stats[2]; return;}
    if(all_of(q,q+3,[](U x){return x<D && popcount(x)<3;})){++stats[3]; return;}
    for(U x:Bits{(q[0]&(D-1))|1u}) for(U y:Bits{(q[1]&(D-1))|1u})
    for(U z:Bits{(q[2]&(D-1))|1u})
    if(pairTest({x,y,z})){
        ++stats[4];
        return;
    }
    ++stats[5];
    for(U e:a)fprintf(stderr,"%u ",e);
    for(auto c:bad)fprintf(stderr,"%d:%d:%d,",countr_zero(c[0]),countr_zero(c[1]),countr_zero(c[2]));
    fprintf(stderr,"\n");
}
static void gen(int i, int n){
    if(i==6){assess();return;}
    // Any class of colours with identical old memberships can use an
    // initial segment, and at most three entirely new colours are needed.
    U prev[22]={};
    for(int x=0;x<n+3;++x) for(int y=0;y<x;++y){
        bool same=true;
        for(int j=0;j<i;++j) if(((a[j]>>x)^(a[j]>>y))&1u){same=false;break;}
        if(same)prev[x]|=1u<<y;
    }
    for(int x=0;x<=n;++x) if(prev[x]==0)
    for(int y=x+1;y<=n+1;++y) if((prev[y]&~(1u<<x))==0)
    for(int z=y+1;z<=n+2;++z) if((prev[z]&~((1u<<x)|(1u<<y)))==0){
        a[i]=(1u<<x)|(1u<<y)|(1u<<z);
        gen(i+1,max(n,z+1));
    }
}
int main(){
    gen(0,0);
    for(int j=0;j<6;++j)printf("%d %lld\n",j,stats[j]);
    return stats[5]!=0 || stats[0]!=2406208;
}
