// C++17. Rooted Class-1 cubic loopless multigraphs through six vertices,
// plus all rooted simple ones on eight. No bound on the actual palette.
// The closing edge is 01. A bit in a support denotes one labelled edge.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using Edges = vector<int>; // 10*u+v, u<v

int low(int a){ return a & -a; }
int idx(int a){ int i=0; while((a>>i)!=1) ++i; return i; }
vector<Edges> matchings(int mask){
    if(!mask) return {{}};
    int a=low(mask);
    vector<Edges> out;
    for(int b=mask^a;b;b-=low(b))
        for(auto z:matchings(mask^a^low(b))){
            z.push_back(10*idx(a)+idx(low(b))); out.push_back(z);
        }
    return out;
}
set<Edges> graphs(int n){
    Edges base;
    for(int i=2;i<n;i+=2) base.push_back(10*i+i+1);
    auto m=matchings((1<<n)-1);
    set<Edges> out;
    for(auto a:m) for(auto b:m){
        if(a>b) continue;
        auto e=base;
        e.insert(e.end(),a.begin(),a.end());e.insert(e.end(),b.begin(),b.end());
        if(n==8){
            set<int> simple(e.begin(),e.end());
            if(simple.count(1) || simple.size()!=e.size()) continue;
        }
        int vis=1;
        for(int i=0;i<n;i++) for(int f:e){
            int ends=(1<<(f/10))|(1<<(f%10));
            if(vis&ends) vis|=ends;
        }
        if(vis!=(1<<n)-1) continue;
        vector<int> p(n); iota(p.begin(),p.end(),0);
        sort(e.begin(),e.end()); auto best=e;
        do{
            if(p[0]+p[1]!=1) continue;
            Edges g;
            for(int f:e){
                int u=p[f/10],v=p[f%10];
                g.push_back(10*min(u,v)+max(u,v));
            }
            sort(g.begin(),g.end());best=min(best,g);
        }while(next_permutation(p.begin(),p.end()));
        out.insert(best);
    }
    return out;
}

struct Filter {
    int m,all,arms=0,nb[2048]{};
    vector<int> match[2048];
    unordered_map<int,bool> cache;
    explicit Filter(const Edges &g):m(int(g.size())),all((1<<m)-1){
        for(int i=0;i<m;i++){
            int u=g[i]/10,v=g[i]%10;
            if(u<2) arms|=1<<i;
            for(int j=0;j<m;j++)if(i!=j && (g[j]/10==u||g[j]/10==v||g[j]%10==u||g[j]%10==v))
                nb[1<<i]|=1<<j;
        }
        match[0]={0};
        for(int s=1;s<=all;s++){
            nb[s]=nb[low(s)]|nb[s^low(s)];
            for(int r=s;r;r=(r-1)&s)
                if(!(r&nb[r]) && !(s&~(r|nb[r]))) match[s].push_back(r);
        }
    }
    // A sufficient test for arbitrary remaining lists of sizes 1,2,3.
    // U is the remaining set, b and d record >=2 and >=3 available.
    bool universal(int U,int b,int d){
        b&=U; d&=U;
        while(U){
            if(U&~b){
                int f=low(U&~b),h=nb[f]&U;
                if(h&~b)return false;
                U^=f;b&=~h|d;d&=~h;continue;
            }
            int free=0;
            for(int t=U;t;t-=low(t)){
                int f=low(t),h=U&nb[f];
                if(__builtin_popcount(h)<2+bool(d&f)){free=f;break;}
            }
            if(!free)break;
            U^=free; b&=U;d&=U;
        }
        if(!U)return true;
        // No singleton remains, so b == U. Nonempty subcalls decrease |U|.
        int key=U|(d<<11);
        if(auto it=cache.find(key);it!=cache.end())return it->second;
        for(int s=U;s;s=(s-1)&U){
            bool ok=false;
            for(int r:match[s])if(universal(U^r,U&(~s|d),d&~s)){ok=true;break;}
            if(!ok)return cache[key]=false;
        }
        return cache[key]=true;
    }
    bool one(int s,int t){
        // The first named colour is prescribed on both ports.
        for(int r:match[s&~arms]) for(int w:match[t&~r])
            if(universal(all^r^w,all&~(s&t),all&~(s|t)))return true;
        return false;
    }
    int run(){
        int misses=0;
        for(int s=0;s<=all;s++) for(int t=0;t<=s;t++)
            if(!one(s,t)&&!one(t,s)){ ++misses; cout<<"("<<s<<","<<t<<") "; assert(s==207 && t==63); }
        return misses;
    }
};
int main(){
    for(int n:{2,4,6,8}){
        auto gs=graphs(n); assert(gs.size()==(n==2?1u:n==4?3u:n==6?12u:14u)); cout<<"n="<<n<<" graphs="<<gs.size()<<endl;
        for(const auto &g:gs){
            for(int e:g) cout<<e/10<<e%10<<" ";
            Filter f(g); int z=f.run(); assert(z==int(g==Edges{2,3,14,15,24,24,35,35})); cout<<"misses="<<z<<endl;
        }
    }
}

