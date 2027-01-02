#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <bit>
#include <string>
#include <cstdint>
using namespace std;
using B=uint64_t;
int v(int t,int i){return t>>(2*i)&3;}
int num(int i,int j,int k){return i+4*j+16*k;}
B bit(int i){return B(1)<<i;}
int domain(int s,int i){return s==0?(i==0?6:7):15^(1<<(s-1));}
struct Item{ B mask; int s,n; string enc; };
vector<Item> data1[64];
bool add(int s,B m,int n,const string &a,const string &b={},const string &c={}){
 auto &L=data1[s];
 for(auto &e:L) if((m&e.mask)==e.mask)return false;
 erase_if(L,[&](auto &e){return (m&e.mask)==m;});
 L.push_back({m,s,n, n==1?to_string(s):"("+a+","+b+","+c+")"});
 for(int r=0;r<3;r++){
  int d=0;
  for(B u=m;u;u&=u-1) d|=1<<v(countr_zero(u),r);
  if(popcount((unsigned)d)<2) {
   cout<<"n="<<n<<" s="<<s<<" mask="<<m<<" r="<<r<<" d="<<d<<" "<<L.back().enc<<endl;
   exit(0);
  }
 }
 return true;
}
B join(B a,B b,B c){
 // first child external 0, second external 1, third external 2
 B ans=0;
 for(;a;a&=a-1){
  int x=countr_zero(a);
  B p=b&(B(0xffff)<<(x&48));
  for(;p;p&=p-1){
   int y=countr_zero(p);
   B q = c>>((y&3)|(x&12))&0x0001000100010001ULL;
   ans|=q<<((x&3)|(y&12));
  }
 }
 return ans;
}
int main(){
 for(int s=0;s<64;s++){
  B m=0;
  for(int t=0;t<64;t++){
   int i=v(t,0),j=v(t,1),k=v(t,2);
   if(i==j||i==k||j==k||(!(s&60)&&j&&k)) continue;
   bool ok=1;
   for(int r=0;r<3;r++) if(!(domain(v(s,r),r)>>v(t,r)&1))ok=0;
   if(ok)m|=bit(t);
  }
  add(s,m,1,to_string(s));
 }
 for(int n=3;n<60;n+=2){
  int ct=0;long long ops=0;
  vector<Item> copy1[64];
  for(int i=0;i<64;i++) copy1[i]=data1[i];
  for(int s=0;s<64;s++)for(int t=0;t<64;t++){
   int i=(t&60)|(s&3),j=(t&51)|(s&12),k=(t&15)|(s&48);
   for(auto &a:copy1[i])for(auto &b:copy1[j])for(auto &c:copy1[k]){
    if(a.n+b.n+c.n!=n)continue;
    ops++;
    ct+=add(s,join(a.mask,b.mask,c.mask),n,a.enc,b.enc,c.enc);
   }
  }
  int total=0,mx=0;
  for(auto &z:data1) total+=z.size(),mx=max(mx,(int)z.size());
  cout<<n<<" new="<<ct<<" total="<<total<<" mx="<<mx<<" ops="<<ops<<endl;
  if(n==3||n==5) for(auto &z:data1[0])cout<<z.mask<<" "<<popcount(z.mask)<<" "<<z.enc<<endl;
  if(!ct) {bool more=0;for(auto &l:data1)for(auto &z:l)if(3*z.n>n)more=1;if(!more)break;}
 }
}
