// Static cubic list test over F_3; see LECC_SIGNED_PRODUCTS.md.
// Nonbipartite, admits 3 ordinary colors, signed total zero. No list enumeration.
// Each output is: graph6 decompositions rank_nu rank_D rank_mixed rank_all
// i j a b s t reason merged has_zero_row (zero-based edge indices).
// Input is a stream of graph6 lines (up to 16 vertices, simple graphs).
#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
#include <stdexcept>
#include <map>
#include <numeric>

namespace {
using namespace std;
constexpr int MAXN=16, MAXM=3*MAXN/2, MAXD=MAXM*(MAXM+1)/2;
constexpr int WIDTH=(MAXD+63)/64;
using bits=uint64_t;
void check(bool c, const char* msg){ if(!c) throw runtime_error(msg); }
int mod3(int a){ return (a%3+3)%3; }
struct Row {
  array<bits, WIDTH> a{},b{};
  int get(int i) const{
    const auto t=bits(1)<<(i&63);
    return bool(t&a[i>>6])+2*bool(t&b[i>>6]);
  }
  void set(int i,int x){
    const auto t=bits(1)<<(i&63);
    auto& u=a[i>>6]; auto& v=b[i>>6];
    u&=~t;v&=~t;
    if(x==1)u|=t;
    if(x==2)v|=t;
  }
  void increment(int i,int x){set(i,mod3(get(i)+x));}
  int first()const{
    for(int h=0;h<WIDTH;++h)
      if(a[h]|b[h])return h*64+__builtin_ctzll(a[h]|b[h]);
    return -1;
  }
  void scale2(){a.swap(b);}
  void add(const Row& r,bool reverse){
    for(int h=0;h<WIDTH;++h){
      bits x=a[h],y=b[h],u=reverse?r.b[h]:r.a[h],v=reverse?r.a[h]:r.b[h];
      bits z=~(x|y),w=~(u|v);
      a[h]=(z&u)|(x&w)|(y&v);
      b[h]=(z&v)|(y&w)|(x&u);
    }
  }
};
struct Basis {
  array<Row,MAXD> p{};
  array<bool,MAXD> used{};
  int rank=0;
  int reduce(Row& r)const{
    for(;;){
      int i=r.first();
      if(i<0 || !used[i])return i;
      r.add(p[i], r.get(i)==1);
    }
  }
  Row signature(Row r)const{
    for(int i=0;i<MAXD;++i)
      if(used[i] && r.get(i)) r.add(p[i], r.get(i)==1);
    return r;
  }
  void insert(Row r){
    int i=reduce(r);
    if(i<0)return;
    if(r.get(i)==2)r.scale2();
    p[i]=r;used[i]=true;++rank;
  }
  bool contains(Row r)const{return reduce(r)<0;}
};
struct Graph {
  int n=0,m=0,d=0;
  array<int,MAXM> u{},v{},c{};
  array<array<int,3>,MAXN> inc{};
  array<int,MAXN> deg{},mask{};
  array<array<int,MAXM>,MAXM> pos{},N{};
  array<array<int,MAXD>,MAXD> D{};
  int decomps=0,C=0;
  explicit Graph(const string& s){
    n=s.at(0)-63;
    check(n>=4 && n<=MAXN && n%2==0,"graph order");
    check(int(s.size())==1+(n*(n-1)/2+5)/6,"graph6 length");
    int t=0;
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
      t=j*(j-1)/2+i;
      if((s[1+t/6]-63)>>(5-t%6)&1){
        check(m<MAXM&&deg[i]<3&&deg[j]<3,"not cubic");
        u[m]=i;v[m]=j;
        inc[i][deg[i]++]=m;inc[j][deg[j]++]=m;++m;
      }
    }
    check(m==3*n/2,"not cubic");
    for(int i=0;i<m;++i)for(int j=i;j<m;++j)
      pos[i][j]=pos[j][i]=d++;
  }
  bool bip()const{
    array<int,MAXN> col{};
    col[0]=1;
    for(int j=0;j<n;++j)for(int i=0;i<m;++i){
      int& a=col[u[i]];int& b=col[v[i]];
      if(a && b && a==b)return false;
      if(a)b=-a;else a=-b;
    }
    check(find(col.begin(),col.begin()+n,0)==col.begin()+n,"disconnected");
    return true;
  }
  void paint(int e,int a){
    c[e]=a; mask[u[e]]|=1<<a;mask[v[e]]|=1<<a;
  }
  void ordinary(int todo){
    if(todo==0){
      int sign=1;
      for(int i=0;i<n;++i)for(int j=0;j<3;++j)for(int k=j+1;k<3;++k)
        if(c[inc[i][j]]>c[inc[i][k]])sign=-sign;
      ++decomps;C+=sign;
      for(int i=0;i<m;++i)for(int j=0;j<m;++j)if(c[i]==c[j])N[i][j]+=sign;
      return;
    }
    int best=-1,allow=0,bd=4;
    for(int j=0;j<m;++j)if(c[j]<0){
      int opts=7&~(mask[u[j]]|mask[v[j]]);
      int h=__builtin_popcount(unsigned(opts));
      if(!h)return;
      if(h<bd){allow=opts;bd=h;best=j;if(h==1)break;}
    }
    while(allow){
      int a=__builtin_ctz(unsigned(allow));
      allow&=allow-1;
      paint(best,a);
      ordinary(todo-1);
      mask[u[best]]^=1<<a;mask[v[best]]^=1<<a;c[best]=-1;
    }
  }
  struct Plan{
    array<int,3> row{};
    int earlier=0;
  };
  array<Plan,MAXN> plans{};
  static constexpr int perms[6][3]={{0,1,2},{1,2,0},{2,0,1},{2,1,0},{0,2,1},{1,0,2}};
  array<int,MAXM> old{};
  void visit(int step,int sign,int lo,int hi,int a,int b,int x,int y){
    if(step==n){
      if(lo==2&&hi==2)D[pos[a][b]][pos[x][y]]+=sign;
      return;
    }
    const auto& p=plans[step];
    for(int j=0;j<6;++j){
      int l=lo,h=hi,A=a,B=b,X=x,Y=y;
      bool ok=true;
      for(int i=0;i<p.earlier;++i){
        int e=p.row[i],r=old[e]+perms[j][i];
        if(r==2)continue;
        if(r==3 && h<2){ if(h++==0)X=e;else Y=e;continue; }
        if(r<2 && l+2-r<=2){
          if(l==0)A=e;
          l+=2-r;
          if(l==2)B=e;
          continue;
        }
        ok=false;break;
      }
      if(!ok)continue;
      for(int i=p.earlier;i<3;++i)old[p.row[i]]=perms[j][i];
      visit(step+1,j<3?sign:-sign,l,h,A,B,X,Y);
    }
  }
  // Track endpoint sums 0,1,2,3. A sum 0 is the repeated low mark.
  // Terms with sum 4 do not enter the mod 3 matrix, by the triple formula.
  void count(){
    int sign=n%4?-1:1;
    array<bool,MAXN> seen{};
    for(int step=0;step<n;++step){
      int best=-1,score=-1;
      for(int i=0;i<n;++i)if(!seen[i]){
        int x=0;
        for(int e:inc[i])x+=seen[u[e]+v[e]-i];
        if(x>score){score=x;best=i;}
      }
      Plan& p=plans[step];p.earlier=score;
      int cur=0;
      for(int j=1;j>=0;--j)for(int e:inc[best])
        if(int(seen[u[e]+v[e]-best])==j)p.row[cur++]=e;
      for(int j=0;j<3;++j)for(int k=j+1;k<3;++k)if(p.row[j]>p.row[k])sign=-sign;
      seen[best]=true;
    }
    visit(0,sign,0,0,-1,-1,-1,-1);
    for(int i=0;i<m;++i)for(int j=0;j<m;++j)for(int l=i+1;l<m;++l)for(int k=j+1;k<m;++k)
      check(D[pos[i][l]][pos[j][k]]==D[pos[j][k]][pos[i][l]],"reciprocity");
  }
  Row unit(int i,int j)const {
    Row r;
    r.set(pos[i][j],1);
    return r;
  }
  pair<int,int> firstProduct(const Basis& b)const{
    for(int i=0;i<m;++i)for(int j=i;j<m;++j)
      if(b.contains(unit(i,j)))return {i,j};
    return {-1,-1};
  }
  int test(int step,Basis& b){
    for(int i=0;i<m;++i)for(int j=(step==0?i+1:i);j<(step==0?m:i+1);++j){
      Row r;
      for(int l=0;l<d;++l)r.set(l,mod3(D[pos[i][j]][l]));
      b.insert(r);
    }
    return b.rank;
  }
  int closure(Basis& b, int& joined){
    int it=0;
    array<int,MAXM> cls;
    iota(cls.begin(),cls.end(),0);
    auto join=[&](int x,int y){
        int a=cls[x],d=cls[y];
        if(a==d)return;
        ++joined;
        for(int k=0;k<m;++k){
          Row r=unit(x,k);
          r.increment(pos[y][k],-1);
          b.insert(r);
        }
        for(int k=0;k<m;++k)if(cls[k]==a)cls[k]=d;
    };
    for(;;){
      ++it;
      map<array<bits,2*WIDTH>,tuple<int,int,int>> seen;
      int prev=joined;
      // A signature computed before a later merge continues to represent
      // the same product modulo the enlarged space. Classes record actual
      // consequences, not assumed equalities.
      for(int i=0;i<m;++i)for(int j=i;j<m;++j){
        Row z=b.signature(unit(i,j));
        int u=z.first();
        if(u<0)return 10*it+1;
        int ph=z.get(u);
        if(ph==2)z.scale2();
        array<bits,2*WIDTH> key;
        copy(z.a.begin(),z.a.end(),key.begin());
        copy(z.b.begin(),z.b.end(),key.begin()+WIDTH);
        auto [p,inserted]=seen.emplace(key,make_tuple(i,j,ph));
        if(inserted)continue;
        auto [x,y,q]=p->second;
        if(ph!=q)return 10*it+2;
        if(cls[i]==cls[j] || cls[x]==cls[y]){
          join(i,j);join(i,x);join(i,y);
        }else if(cls[i]==cls[x]||cls[i]==cls[y]||cls[j]==cls[x]||cls[j]==cls[y]){
          if(cls[i]==cls[x])join(j,y);
          else if(cls[i]==cls[y])join(j,x);
          else if(cls[j]==cls[x])join(i,y);
          else join(i,x);
        }
      }
      if(prev==joined)return 0;
    }
  }
  bool run(const string& s,bool dump){
    if(bip())return false;
    c.fill(-1);
    for(int i=0;i<3;++i)paint(inc[0][i],i);
    ordinary(m-3);
    if(!decomps||C)return false;
    count();
    Basis b,lin;
    for(int i=0;i<m;++i){
      Row w;
      for(int j=0;j<m;++j)w.set(j,mod3(N[i][j]));
      lin.insert(w);
      for(int k=0;k<m;++k){
        Row r;for(int j=0;j<m;++j)r.set(pos[j][k],mod3(N[i][j]));
        b.insert(r);
      }
    }
    int r1=test(0,b);
    auto p=firstProduct(b);
    int r2=test(1,b);
    auto t=firstProduct(b);
    Basis q;
    test(0,q);test(1,q);
    auto h=firstProduct(q);
    int zero=0;
    for(int i=0;i<m;++i){
      int empty=1;
      for(int j=0;j<m;++j)if(mod3(N[i][j]))empty=0;
      zero+=empty;
    }
    int joined=0;int reason=t.first>=0?1:closure(b,joined);
    cout<<s<<" "<<decomps<<" "<<lin.rank<<" "<<q.rank<<" "<<r1<<" "<<r2
        <<" "<<p.first<<" "<<p.second<<" "<<t.first<<" "<<t.second
        <<" "<<h.first<<" "<<h.second<<" "<<reason<<" "<<joined<<" "<<zero<<"\n";
    if(dump){
      for(int i=0;i<m;++i)for(int j=i;j<m;++j)
        for(int g=0;g<m;++g)for(int z=g+1;z<m;++z)
          if(int x=D[pos[i][j]][pos[g][z]])cout<<"D "<<i<<" "<<j<<" "<<g<<" "<<z<<" "<<x<<"\n";
    }
    return true;
  }
};
}
int main(int argc,char** argv){
  string line;
  bool dump=argc==2 && string(argv[1])=="--dump";
  while(cin>>line){
    Graph g(line);
    g.run(line,dump);
  }
  return 0;
}
