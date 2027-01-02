#include <iostream>
#include <vector>
#include <array>
using namespace std;
int main(){
 vector<pair<int,int>> E={{0,1},{1,2},{2,3},{0,3},{4,5},{5,6},{6,7},{4,7},{0,4},{1,5},{2,6},{3,7}};
 vector<pair<int,int>> F;
 for(int v=0;v<8;v++){
  vector<int> es;
  for(int i=0;i<(int)E.size();i++)if(E[i].first==v||E[i].second==v)es.push_back(i);
  for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)F.push_back({es[i],es[j]});
 }
 vector<int> pw(12,1);for(int i=1;i<12;i++)pw[i]=pw[i-1]*3;
 auto calc=[&](int mask,const char*name){
  const int N=531441;
  vector<long long> p(N,0); vector<int> active{0};p[0]=1;
  for(auto [i,j]:F){
   vector<long long> q(N,0);vector<int> next; next.reserve(min(N,(int)active.size()*2));
   for(int key:active){
    long long c=p[key]; if(!c)continue;
    int ei=(key/pw[i])%3;
    if(ei<2 || (mask>>i&1)){
      int ni=ei<2?key+pw[i]:key;
      if(q[ni]==0)next.push_back(ni);q[ni]+=c;
    }
    int ej=(key/pw[j])%3;
    if(ej<2 || (mask>>j&1)){
      int nj=ej<2?key+pw[j]:key;
      if(q[nj]==0)next.push_back(nj);q[nj]-=c;
    }
   }
   p.swap(q);active.swap(next);
  }
  int nz=0;long long maxabs=0;int first=-1;long long fc=0;
  for(int key:active)if(p[key]){nz++;if(llabs(p[key])>maxabs)maxabs=llabs(p[key]);if(first<0){first=key;fc=p[key];}}
  cout<<name<<" mask="<<mask<<" factors="<<F.size()<<" nonzero_terms="<<nz<<" maxabs="<<maxabs<<" first="<<first<<":"<<fc<<endl;
 };
 int full=(1<<0)|(1<<1)|(1<<2)|(1<<3)|(1<<4)|(1<<5)|(1<<6)|(1<<7);
 int top=(1<<0)|(1<<1)|(1<<2)|(1<<3);
 int bottom=(1<<4)|(1<<5)|(1<<6)|(1<<7);
 calc(full,"S_a=S_b");calc(top,"top_component");calc(bottom,"bottom_component");
}
