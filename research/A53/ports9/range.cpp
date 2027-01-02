// C++17. Exact six-pole search via a fixed all-zero extension.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>
#include <map>
#include <bitset>
using namespace std;
constexpr int K=11,N=6+2*K;
using Links=array<int,N>;
struct Family {
    Links next; array<int,3> mask;
#ifdef MINIMAL
    bitset<160> adjacency;
#endif
};
int a[K], b[K], m, n;
long long patterns, orders, trials, passes, checked, rejected;
const int core[6]={1,2,4,6,8,9};
void link(Links& g,int u,int v) {g[u]=v;g[v]=u;}
int base(int i) {return 6+2*i;}
// Paths from L to R. Group 3 is a disjoint union of alternating cycles,
// with its permutation describing successors, including fixed points.
void generate(int t,int x[],bool first,Family f,vector<Family>& F) {
    if(t==4){
#ifdef MINIMAL
        // Reverse all six paths together by swapping L and R.
        if(first)for(int i=0;i<3;i++){
            vector<int> col;
            for(int v=f.next[i];v>=6;v=f.next[v^1])col.push_back(b[(v-6)/2]);
            vector<int> rev(col.rbegin(),col.rend());
            if(col>rev)return;
            if(col<rev)break;
        }
        // Contract each internal zero edge, keeping terminals distinct.
        auto id=[](int v){return v<6?v:6+(v-6)/2;};
        for(int v=0;v<n;v++)if(v<f.next[v]){
            int i=id(v),j=id(f.next[v]);
            if(i==j)return;
            int h=j*(j-1)/2+i;
            if(f.adjacency[h])return;
            f.adjacency.set(h);
        }
#endif
        F.push_back(f);return;
    }
    vector<int> z;
    for(int i=0;i<m;i++) if(x[i]==t) z.push_back(i);
    auto order=z;
    do {
        if(t<3) {
            if(first) {
                // Identical (row,column) labels can be named by order in A.
                int last[4]={-1,-1,-1,-1};bool ok=true;
                for(int i:order){int& u=last[b[i]];if(u>i)ok=false;u=i;}
                if(!ok)continue;
            }
            int v=t; f.mask[t]=0;
            for(int i:order){link(f.next,v,base(i)); v=base(i)+1;f.mask[t]|=1<<i;}
            link(f.next,v,t+3);
        } else {
            for(int j=0;j<(int)z.size();j++)
                link(f.next,base(z[j])+1,base(order[j]));
        }
        generate(t+1,x,first,f,F);
    }while(next_permutation(order.begin(),order.end()));
}
inline int flip(int v,int s){return v<6?v:v^((s>>((v-6)/2))&1);}
// Flip one zero/one path i. Follow color two, then the NEW zero.
// The two remaining L's must reach the opposite R's. The s bits
// exchange the endpoint names of matching edges in the second family.
bool cross(const Family& A,const Family& B,int i,int s) {
    for(int h=1;h<=2;h++) {
        int v=(i+h)%3;
        for(;;) {
            v=flip(B.next[flip(v,s)],s);
            if(v<6 && v%3!=i)break;
            if(v<6 || ((A.mask[i]>>((v-6)/2))&1))v=A.next[v];
            else v^=1;
        }
        if(v!=(i+3-h)%3+3)return false;
    }
    return true;
}
// A missing half-edge is represented by -1 at its terminal.
// Each traversal swaps one whole path in the current coloring.
struct State {
    Links g[3];
    int walk(int u,int p,int q,bool change){
        int last=-1;
        while(true){
            int v=g[p][u];
            if(change){g[q][u]=v;g[p][u]=last;}
            if(v==-1)return u;
            last=u;u=v;swap(p,q);
        }
    }
};
bool further(const Family& A,const Family& B,int s) {
    State f{};
    for(int v=0;v<n;v++) {
        f.g[0][v]=(v<6?-1:v^1);
        f.g[1][v]=A.next[v];f.g[2][v]=flip(B.next[flip(v,s)],s);
    }
    for(int i=0;i<3;i++)for(int p=1;p<=2;p++) {
        int q=3-p;
        State g=f;
        if(g.walk(i,p,0,true)!=i+3)abort();
        for(int r=1;r<=2;r++) {
            int j=(i+r)%3,k=3-i-j;
            State h=g;
            if(h.walk(j,q,0,true)!=k+3)return false;
            // Current left i,j,k have p,q,0; right i,j,k have p,0,q.
            if(h.walk(i,0,p,false)!=k || h.walk(i,q,p,false)!=j)return false;
        }
    }
    return true;
}
struct Edge{int x,y;};
Edge E[N*2];int used[N],l;
bool good(){
    int x[3],y[3];
    for(int i=0;i<3;i++) {x[i]=7^used[i];y[i]=7^used[i+3];}
    if(x[0]==x[1]||x[1]==x[2]||x[2]==x[0])
        return equal(x,x+3,y);
    return (y[0]|y[1]|y[2])==7&&!equal(x,x+3,y);
}
// True as soon as any extra word extends.
bool extra(int k){
    if(k==l) return !good();
    int p=-1,d=0,best=4;
    for(int j=k;j<l;j++){
        int mask=7&~(used[E[j].x]|used[E[j].y]);
        if(!mask)return false;
        int v=__builtin_popcount((unsigned)mask);
        if(v<best){best=v;p=j;d=mask;if(v==1)break;}
    }
    swap(E[p],E[k]); auto [u,v]=E[k];bool r=false;
    for(;d && !r;d&=d-1){
        int c=d&-d;used[u]|=c;used[v]|=c;
        r=extra(k+1);
        used[u]^=c;used[v]^=c;
    }
    swap(E[p],E[k]);return r;
}
bool disprove(const Family& A,const Family& B,int s){
    l=0;
    for(int i=0;i<m;i++)E[l++]={base(i),base(i)+1};
    for(int v=0;v<n;v++){
        int u=A.next[v],w=flip(B.next[flip(v,s)],s);
        if(v<u)E[l++]={v,u};
        if(v<w)E[l++]={v,w};
    }
    assert(2*l==3*n-6);
    // Color permutations fix the first two edges at terminal L0.
    assert(E[m].x==0 && E[m+1].x==0);
    swap(E[0],E[m]);swap(E[1],E[m+1]);
    used[0]=3;used[E[0].y]|=1;used[E[1].y]|=2;
    bool r=extra(2);
    used[0]=used[E[0].y]=used[E[1].y]=0;
    return r;
}
// For a fixed row, cross only sees opposite paths between visits to
// that row (contract the intervening zero links). Cache the sign masks.
struct Test{
    int i; bool transposed; int ny;
    vector<int> r1,r2;
    vector<uint64_t> table;
    Test(int row,bool tr,vector<Family>& X,vector<Family>& Y,const vector<int>& signs):i(row),transposed(tr){
        int d=X.front().mask[i];
        vector<int> rep[2];
        for(int side:{0,1}){
            map<Links,int> ranks;
            auto& F=side?Y:X;
            for(int j=0;j<(int)F.size();j++){
                Links key{};
                for(int v=0;v<n;v++){
                    if(v<6?(side==0 && v%3!=i):!(d&(1<<((v-6)/2))))continue;
                    int u=F[j].next[v];
                    if(side)while(u>=6 && !(d&(1<<((u-6)/2))))u=F[j].next[u^1];
                    key[v]=u;
                }
                auto q=ranks.emplace(key,(int)ranks.size());
                if(q.second)rep[side].push_back(j);
                (side?r2:r1).push_back(q.first->second);
            }
        }
        ny=(int)rep[1].size(); int stride=(signs.size()+63)/64;
        for(int& j:r1)j*=ny*stride;
        for(int& j:r2)j*=stride;
        unsigned char memo[1<<K];
        for(int x:rep[0])for(int y:rep[1]){
            size_t start=table.size(); table.resize(start+stride,0);
            for(int j=0;j<(int)signs.size();j++){
                assert(j==signs[j]);
                int r=j&d;
                if(r==j)memo[r]=cross(X[x],Y[y],i,r);
                if(memo[r])table[start+j/64]|=uint64_t(1)<<(j%64);
            }
        }
    }
    const uint64_t* get(int x,int y)const{
        if(transposed)swap(x,y);
        return table.data()+r1[x]+r2[y];
    }
};
void inspect(){
    // Simultaneous S3 on L_i,R_i, and color interchange 1 <-> 2.
    int w[16]={};
    for(int i=0;i<m;i++)w[4*a[i]+b[i]]++;
    int p[]={0,1,2,3};
    do{
        int u[16]={},v[16]={};
        for(int i=0;i<4;i++)for(int j=0;j<4;j++){
            u[4*i+j]=w[4*p[i]+p[j]];
            v[4*i+j]=w[4*p[j]+p[i]];
        }
        if(lexicographical_compare(u,u+16,w,w+16)||lexicographical_compare(v,v+16,w,w+16))return;
    }while(next_permutation(p,p+3));
    patterns++;
    vector<Family> X,Y;
    generate(0,a,true,Family{},X);generate(0,b,false,Family{},Y);
    if(X.empty()||Y.empty())return;
    vector<int> signs;
    for(int s=0;s<(1<<m);s++)signs.push_back(s);
    orders+=(long long)X.size()*Y.size();
#ifdef DIRECT
    trials+=(long long)X.size()*Y.size()*signs.size();
    for(const auto& A:X)for(const auto& B:Y)for(int s:signs){
        bool ok=true;
        for(int i=0;i<3;i++){
            if(!cross(A,B,i,s)||!cross(B,A,i,s)){ok=false;break;}
        }
        if(!ok)continue;
        passes++;checked++;
        if(disprove(A,B,s)){rejected++;continue;}
        printf("CANDIDATE n=%d sign=%d\n",n,s);
        for(int i=0;i<l;i++)printf("%d %d\n",E[i].x,E[i].y);
        exit(0);
    }
#else
    vector<Test> tests;
    for(int i=0;i<3;i++){
        tests.emplace_back(i,false,X,Y,signs);
        tests.emplace_back(i,true,Y,X,signs);
    }
    for(int x=0;x<(int)X.size();x++) for(int y=0;y<(int)Y.size();y++){
#ifdef MINIMAL
        if((X[x].adjacency&Y[y].adjacency).any())continue;
#endif
        trials+=signs.size();
        int nt=(int)tests.size();const uint64_t* q[6];
        for(int i=0;i<nt;i++)q[i]=tests[i].get(x,y);
        auto& A=X[x]; auto& B=Y[y];
        for(int j=0;j<(int)signs.size();j+=64){
            uint64_t z=~uint64_t(0);
            for(int i=0;i<nt;i++)z&=q[i][j/64];
            for(;z;z&=z-1){
                int s=signs[j+__builtin_ctzll(z)];
                passes++;
                if(!further(A,B,s))continue;
                checked++;
                if(disprove(A,B,s)){rejected++;continue;}
                printf("CANDIDATE n=%d sign=%d\n",n,s);
                for(int i=0;i<l;i++)printf("%d %d\n",E[i].x,E[i].y);
                exit(0);
            }
        }
    }
#endif
}
void rec(int i,int low) {
    if(i==m){inspect();return;}
    for(int z=low;z<16;z++){
        a[i]=z/4;b[i]=z%4; rec(i+1,z);
    }
}
int main(int argc,char** argv){
    int limit=argc>=2?atoi(argv[1]):10;
    int start=argc>=3?atoi(argv[2]):6;
    if(limit>K||limit<start||start<6)return 1;
    for(int i=0;i<6;i++){a[i]=core[i]/4;b[i]=core[i]%4;}
    for(m=start;m<=limit;m++){
        patterns=orders=trials=passes=checked=rejected=0;n=6+2*m;
        auto t=clock();rec(6,0);
        printf("n=%d matrices=%lld orders=%lld trials=%lld cross=%lld checked=%lld extra=%lld sec=%.3f\n",
                n,patterns,orders,trials,passes,checked,rejected,double(clock()-t)/CLOCKS_PER_SEC);fflush(stdout);
    }
}
