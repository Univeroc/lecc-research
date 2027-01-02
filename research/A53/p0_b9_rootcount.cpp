#include <unordered_map>
// P0 B=9. Local vertex arrangements, ordinary cycle switches and matching completions.
// Compile with clang++ -std=c++20 -O3 -DNDEBUG. Read P0_B9_PATTERNS.txt on stdin.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <map>
#include <vector>
#include <set>
using namespace std;
using U=uint64_t;
using A=array<int,3>;
constexpr int X=1,Y=2,Z=4,P=7,a=8,b=16,W=10;
int n, row[12], L[12], m[3], masks[3], total[3], used[2];
int bit(int e){return 1<<e;}
int pc(int s){return popcount((unsigned)s);}
int low(int s){return countr_zero((unsigned)s);}
#define EACH(t,M) for(int z_##t=(M),t;z_##t && ((t=low(z_##t)),1);z_##t&=z_##t-1)
U edge(int e,int f){if(e>f)swap(e,f); return U(1)<<(f*(f-1)/2+e);}
struct Vert {
 int k=0,v[22]={},nbr[11]={},repeat[11]={};
 U E=0;
 void add(int i,int j){
   if (i==k) ++k;
   EACH(e,v[i]){
      if(nbr[e]&bit(j)) repeat[e]|=bit(j), repeat[j]|=bit(e);
      nbr[e]|=bit(j);nbr[j]|=bit(e); E|=edge(e,j);
   }
   v[i]|=bit(j);
 }
};
template<typename F> bool extend(const Vert &g,int j,int forbidden,const F& next){
 // Choose two distinct existing vertices (at most one edge per row), or fresh ones.
 // Repeated vertex signatures are interchangeable.
 int k=g.k;
 for(int u=0;u<=k;++u){
   if(g.v[u]&forbidden)continue;
   bool dup=false;
   for(int t=0;t<u;++t)if(g.v[t]==g.v[u])dup=true;
   if(dup)continue;
   Vert h=g;h.add(u,j);
   for(int v=u+1;v<=h.k;++v){
     if(h.v[v]&forbidden)continue;
     bool dup2=false;
     for(int t=u+1;t<v;++t)if(h.v[t]==h.v[v])dup2=true;
     if(dup2)continue;
     Vert q=h;q.add(v,j);
     if(next(q))return true;
   }
 }
 return false;
}
vector<Vert> graphs;
void build(const Vert&g,int e){
 if(e==n){graphs.push_back(g);return;}
 extend(g,e,masks[row[e]],[&](const Vert&q){build(q,e+1);return false;});
}
struct Test{int c,rep[2],T[12];};
vector<Test> tests[3]; vector<U> must;
void prepare(){
 must.clear(); for(auto& v:tests)v.clear();
 for(int i=0;i<3;++i)for(int c:{X,Y,Z}){
   if((!i&&c==Z)||(i&&c==X))continue;
   int bad=0;
   EACH(e,masks[i])if(!(c&L[e]))bad|=bit(e);
   for(int t=bad;;t=(t-1)&bad){
     int s=bad^t;
     if((t&~used[0])==0 && (s&~used[1])==0){
       tests[i].push_back({c,{t,s},{}});
     }
     if(!t)break;
   }
 }
 A perm={X,Y,Z};
 do{
   if(perm[0]==Z)continue;
   int bad=0;
   for(int e=0;e<n;++e)if(!(L[e]&perm[row[e]]))bad|=bit(e);
   for(int t=bad;;t=(t-1)&bad){
     int s=bad^t;
     if((t&~used[0])==0 && (s&~used[1])==0){
       U M=0; for(int r:{t,s})EACH(e,r)EACH(f,r)if(e<f&&row[e]!=row[f])M|=edge(e,f);
       must.push_back(M);
     }
     if(!t)break;
   }
 }while(next_permutation(perm.begin(),perm.end()));
 sort(must.begin(),must.end(),[](U x,U y){return popcount(x)<popcount(y);});
}
bool direct(const Vert&g){
 A base={X,Y,Z};
 do{
   if(base[0]==Z)continue;
   int bad=0;
   for(int e=0;e<n;++e)if(!(L[e]&base[row[e]]))bad|=bit(e);
   int chosen[12]={};
   auto rec=[&](auto&& self,int todo)->bool {
     if(!todo)return true;
     int e=low(todo), left=todo^bit(e);
     int opts=L[e]&24;
     for(int q=opts;q;q&=q-1){
       int color=q&-q;
       bool conflict=false;
       EACH(f,g.nbr[e]&(bit(n)-1))if(chosen[f]==color){conflict=true;break;}
       if(conflict)continue;
       chosen[e]=color;
       if(self(self,left))return true;
       chosen[e]=0;
     }
     return false;
   };
   if(rec(rec,bad))return true;
 }while(next_permutation(base.begin(),base.end()));
 return false;
}

bool support(const Vert&g){
 for(int set:used){
   while(set){
     int c=set&-set, seen=0;
     while(c){
       int e=low(c); c^=bit(e); set^=bit(e); seen|=L[e];
       c|=set&g.nbr[e];
     }
     if((seen&P)!=P)return false;
   }
 }
 return true;
}
bool singletons(const Vert&g){
 for(int i=0;i<3;++i)for(auto&t:tests[i]){
   bool small=false;
   t.T[W]=P^t.c;
   EACH(f,((bit(n)-1)^masks[i])){
     int s=L[f]&~t.c;
     if(t.rep[0]&g.nbr[f])s&=~a;
     if(t.rep[1]&g.nbr[f])s&=~b;
     t.T[f]=s;
     small|=pc(s)<2;
   }
   if(!small)return false;
 }
 return true;
}

int perm[6][8];
void init_perm(){
  array<int,3> p{1,2,4};int id=0;
  do{for(int M=0;M<8;++M)for(int j=0;j<3;++j)if(M&bit(j))perm[id][M]|=p[j];++id;}while(next_permutation(p.begin(),p.end()));
}
struct Out {
 const Vert&g;
 int K, occ[22]={}, edgeV[10][2]={},opp[10]={};
 int channels;
 unordered_map<int,int> memo;
 Out(const Vert &G):g(G){
   K=g.k;
   int cnt[10]={};
   for(int v=0;v<g.k;++v){
     occ[v]=7;
     EACH(e,g.v[v]){
       occ[v]^=bit(row[e]);
       edgeV[e][cnt[e]++]=v;
     }
   }
 }
 bool fill(int*D,int R){
    if(!R)return true;
    int e=-1,best=4;
    EACH(f,R)if(pc(D[f])<best){best=pc(D[f]);e=f;}
    if(!best)return false;
    int left=R^bit(e),tmp[10];
    for(int h=D[e];h;h&=h-1){
      copy(D,D+n,tmp);
      EACH(f,g.nbr[e]&left)tmp[f]&=~(h&-h);
      if(fill(tmp,left))return true;
    }
    return false;
 }
 bool ok(int flips,int root){
   for(auto &p:perm)if(p[root]!=Z){
     int D[10]; bool possible=true;
     for(int j=0;j<n;++j){
       int u=edgeV[j][0],v=edgeV[j][1];
       D[j]=L[j]&~p[(occ[u]^((flips&bit(u))?channels:0))|(occ[v]^((flips&bit(v))?channels:0))];
       if(!D[j]){possible=false;break;}
     }
     if(possible&&fill(D,bit(n)-1))return true;
   }
   return false;
 }
 bool can(int flips,int root){
   if(!flips && root==1)return false; // initial case already checked
   int h=flips*8+root;
   auto it=memo.find(h);
   if(it!=memo.end())return it->second;
   return memo[h]=ok(flips,root);
 }
 // need one bad pairing. A path containing the root toggles its ordinary label, all other paths leave it alone.
 int subset[1<<9]={};
 bool bad(int R,int k){
   if(!R)return true;
   int x=R&-R;
   EACH(j,R^x){
     int p=x|bit(j);
     bool viable=true;
     for(int t=0;t<k;++t){
       int changed=(subset[t]^p);
       subset[k+t]=changed;
       if(can(changed,1)){viable=false;break;}
     }
     if(viable && bad(R^p,k*2))return true;
   }
   return false;
 }
 bool attack(int choice){
   memo.clear();channels=choice;
   int A=0;
   for(int v=0;v<K;++v)if(pc(occ[v]&choice)==1)A|=bit(v);
   subset[0]=0;
   if(bad(A,1))return false;
   if(choice&1){
     // for a root path, masks w and w|p have two different root labels
     EACH(i,A)EACH(j,A)if(j>i){
       int p=bit(i)|bit(j);
       if(!can(p,choice^1) && bad_root(A^p,1,p))return false;
     }
   }
   return true;
 }
 bool bad_root(int R,int k,int path){
   if(!R)return true;
   int x=R&-R;
   EACH(j,R^x){
     int p=x|bit(j);bool viable=true;
     for(int t=0;t<k;++t){
       int changed=subset[t]^p;
       subset[k+t]=changed;
       if(can(changed,1)||can(changed|path,channels^1)){viable=false;break;}
     }
     if(viable&&bad_root(R^p,k*2,path))return true;
   }
   return false;
 }
};

// Consecutive marked pieces in a pair of rows; gap codes W and W+1 are P minus the fixed colour.
using Word=vector<int>;
using Cycles=vector<Word>;
int area[11],J1,J2; 
bool add_double_path(const Vert&g,int v,int done,int len,int D){ 
 EACH(e,g.v[v]&~bit(n)){
   int w=area[e]^v;
   if(bit(w)&done)continue;
   if(D&bit(e)){
     if(add_double_path(g,w,done|bit(w),len+1,D))return true;
   }else if(len%2==1 && (L[e]&b))return true;
 }
 return false;
}
bool sandwich(const Vert&g){
 int D=used[0]&used[1],rest=D;
 bool reduce=false;
 while(rest){
   int all=0,Q=rest&-rest;
   while(Q){
     int e=low(Q);Q^=bit(e);rest^=bit(e);Q|=g.nbr[e]&rest;all|=L[e]&P;
   }
   if(all!=P)reduce=true;
 }
 if(!reduce)return true;
 fill(area,area+n,0);
 for(int v=0;v<g.k;++v)EACH(e,g.v[v])area[e]^=v;
 for(int v=0;v<g.k;++v)EACH(e,g.v[v]&used[0]&~D)
   if(add_double_path(g,v,bit(v)|bit(area[e]^v),0,D))return true;
 return false;
}
struct Plan{int c,S[12];};
vector<Plan> plans[3];
void setplans(const Vert& g,int i){
 auto& out=plans[i];out.clear();
 int rem=(bit(n)-1)^masks[i];
 for(int c:{X,Y,Z}){
   if(i==0&&c==Z)continue;
   int need=0;
   EACH(e,masks[i])if(!(L[e]&c))need|=bit(e);
   // Increasing number of exceptions, including non-mandatory external colours
   int may=masks[i]^need;
   for(int x=0;x<=pc(may);x++)for(int opt=may;;opt=(opt-1)&may){
     if(pc(opt)==x){
       int rep=need|opt;
       for(int ra=rep;;ra=(ra-1)&rep){
         int rb=rep^ra;
         if(!(ra&~used[0]) && !(rb&~used[1])){
           Plan t={};t.c=c;t.S[W]=P^c;t.S[W+1]=P^c;
           EACH(f,rem){
             int adj=g.nbr[f]&rep;
             int del=(adj&ra?a:0)|(adj&rb?b:0);
             if(pc(adj)+pc(g.repeat[f]&adj)<2)del|=c;
             t.S[f]=L[f]&~del;
           }
           out.push_back(t);
         }
         if(!ra)break;
       }
     }
     if(!opt)break;
   }
 }
}
int advance_set(int s,int T){return !s?0:((s&(s-1))?T:(T&~s));}
bool feasible(const Plan&t,const Word&w){
 int d=(int)w.size(), r=0;
 for(;r<d && w[r]!=n;++r){}
 if(r<d){
   int first=(r+1)%d;
   int A=t.S[w[first]],B=A&~X,C=A&~Y;
   for(int k=(first+1)%d;k!=r;k=(k+1)%d){
     int l=t.S[w[k]];
     A=advance_set(A,l); B=advance_set(B,l); C=advance_set(C,l);
   }
   if(t.c!=X && (B||(A&~X)))return true;
   if(t.c!=Y && (C&~Y))return true;
   return false;
 }
 for(int l=t.S[w[0]];l;l&=l-1){
   int start=l&-l,s=start;
   for(int j=1;j<d && s;++j)s=advance_set(s,t.S[w[j]]);
   if(s&~start)return true;
 }
 return false;
}
bool stopped(int i,const Cycles&C){
 for(auto&t:plans[i]){
   bool good=true;
   for(auto& w:C)if(!feasible(t,w)){good=false;break;}
   if(good)return false;
 }
 return true;
}
bool goodrows(int i,const Cycles&C){
 // A switch on any cycle not containing r must retain the eight-cell lower bounds.
 int A=(i==0?1:0),B=(i==2?1:2);
 int D[3][3]={};
 for(int e=0;e<n;++e)for(int c=0;c<3;++c)D[row[e]][c]+=!(L[e]&bit(c));
 bool okx=false;
 for(auto &w:C){
   bool root=false,are=false,bre=false,ab=false,ba=false;
   int dif[3]={};
   for(int e:w){
     if(e==n){root=true;continue;}
     if(e>=W)continue;
     for(int c=0;c<3;++c)if(!(L[e]&bit(c)))dif[c]+=(row[e]==A?1:-1);
     if(!(L[e]&X)){
       if(row[e]==A)are=true;else bre=true;
     }
   }
   if(!root){
     for(int c=0;c<3;++c){
       if(D[A][c]-dif[c]<(A==0&&c==2?0:1)||D[B][c]+dif[c]<1)return false;
     }
     okx|=(are&&bre);
   }else{
     // Switch the root cycle, then rename the two matchings so the root remains in row 0.
     for(int c=0;c<3;++c){
       if(D[B][c]+dif[c] < (c==2?0:1) || D[A][c]-dif[c] < 1)return false;
     }
     int r=find(w.begin(),w.end(),n)-w.begin(),d=w.size();
     are=bre=false;
     for(int k=1;k<d;++k){
       int e=w[(r+k)%d];
       if(e>=W || L[e]&X)continue;
       if(row[e]==A){ba|=bre;are=true;}else{ab|=are;bre=true;}
     }
     okx|=ab&&ba;
   }
 }
 return !i||okx;
}
struct PairSearch{
 int i;
 Word pieces[12];
 Cycles C;
 int cnt=0;
 static void gap(Word&w,int e,int f){w.push_back(W);if(row[e]!=row[f])w.push_back(W+1);}
 bool next(int unused){
   if(!unused)return goodrows(i,C)&&stopped(i,C);
   int p=low(unused);
   return extend_cycle(pieces[p],unused^bit(p));
 }
 bool extend_cycle(Word w,int unused){
   int tail=w.back();
   int len=w.size();
   gap(w,tail,w.front());
   C.push_back(w);
   if(next(unused))return true;
   C.pop_back();
   EACH(j,unused){
     const Word&z=pieces[j];
     for(int flip=0;flip<(z.size()>1?2:1);++flip){
       w.resize(len);
       gap(w,tail,flip?z.back():z.front());
       if(flip)w.insert(w.end(),z.rbegin(),z.rend());
       else w.insert(w.end(),z.begin(),z.end());
       if(extend_cycle(w,unused^bit(j)))return true;
     }
   }
   return false;
 }
 bool possible(const Vert&g,int I){
   i=I; setplans(g,i);
   int R=(bit(n)-1)^masks[i];
   if(i)R|=bit(n);
   int todo=R;
   while(todo){
     int start=low(todo);bool closed=true;
     EACH(j,todo)if(pc(g.nbr[j]&R)+pc(g.repeat[j]&R)<2){closed=false;start=j;break;}
     int e=start;Word w;
     for(;;){
       w.push_back(e);todo^=bit(e);
       int next=g.nbr[e]&todo;
       if(!next)break;
       e=low(next);
     }
     if(closed)C.push_back(w);
     else pieces[cnt++]=w;
   }
   return next(bit(cnt)-1);
 }
};
bool possible(const Vert&g,int i){PairSearch p;return p.possible(g,i);}
long long tally[10],rowsleft[10];
int main(int argc,char**argv){
 init_perm();string s;map<A,vector<string>> bysize;
 while(getline(cin,s)){
   if(s.find('|')==string::npos )continue;
   istringstream ss(s);string t;int i=0; A sz={};
   while(ss>>t)if(t=="|")++i;else ++sz[i];
   bysize[sz].push_back(s);
 }
 long long all[10]={};
 for(auto&[sz,lines]:bysize){
   n=0; for(int i=0;i<3;++i){masks[i]=0;m[i]=sz[i];for(int j=0;j<m[i];++j){row[n]=i;masks[i]|=bit(n++);}}
   row[n]=0;L[n]=P;graphs.clear();build(Vert{},0);
   cerr<<"shape "<<sz[0]<<sz[1]<<sz[2]<<" graphs "<<graphs.size()<<" patterns "<<lines.size()<<"\n";
   for(string line:lines){
     int e=0;istringstream ss(line);string t;
     used[0]=used[1]=0;fill(total,total+3,0);
     while(ss>>t)if(t!="|"){
       int l=0;for(char c:t)l|=bit(string("xyzab").find(c));
       L[e]=l;
       for(int k=0;k<3;++k)total[k]+=!(l&bit(k));
       for(int k=0;k<2;++k)if(l&(a<<k))used[k]|=bit(e);
       ++e;
     }
     prepare(); fill(tally,tally+10,0);
     for(const Vert&g:graphs){
       ++tally[0];
       if(direct(g))continue;
       ++tally[1];
       if(!support(g))continue;
       ++tally[2];
       if(!singletons(g))continue;
       ++tally[3];
       Out t(g); t.channels=0;
       if(t.ok(0,1)||t.attack(6)||t.attack(3)||t.attack(5))continue;
       ++tally[4];
       if(!possible(g,0))continue;
       ++tally[5];
       extend(g,n,masks[0],[&](const Vert&h){
         ++tally[9]; if(!possible(h,1))return false;
         ++tally[6];
         if(!possible(h,2))return false;
         ++tally[7];
         cout<<"CASE ";for(int j=0;j<n;++j)cout<<row[j]<<":"<<L[j]<<",";
         cout<<" "<<h.k;for(int j=0;j<h.k;++j)cout<<" "<<h.v[j];cout<<"\n";
         return false;
       });
     }
     cout<<line;
     for(int j=0;j<10;++j){cout<<" "<<tally[j];all[j]+=tally[j];rowsleft[j]+=(tally[j]!=0);}
     cout<<"\n";
   }
   cout.flush();
 }
 for(int j=0;j<10;++j)cerr<<j<<" topology="<<all[j]<<" patterns="<<rowsleft[j]<<"\n";
}
