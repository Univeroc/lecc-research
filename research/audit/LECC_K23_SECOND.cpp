// Second check. Do not use the row-by-row list generator or the
// last-column blocking test in LECC_K23.cpp. Here the generators are
// multisets of colour supports, and we union the boxes of extensions.
#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
using Row=array<int,3>;
using Grid=array<uint64_t,7>;
static int A[6][3],n[6];
static long long countByType[7],total;
static void check(){
    ++total;
    int pos[3][24]={},len[3]={};
    Row values[7]={};
    // 0 in each coordinate is a different colour from outside that column.
    for(int i=0;i<3;++i){
        values[0][i]=20+i;
        for(int row:{i,i+3})for(int t:A[row]){
            if(pos[i][t]==0) {++len[i];pos[i][t]=len[i];values[len[i]][i]=t;}
        }
    }
    Grid all={};
    for(int x=0;x<=len[0];++x)for(int y=0;y<=len[1];++y)
        for(int z=0;z<=len[2];++z)all[x]|=1ull<<(8*y+z);
    Grid covered={};
    Row left[27],right[27]; int nl=0,nr=0;
    for(int r:{0,3}) for(int x:A[r])for(int y:A[r+1])for(int z:A[r+2])
        if(x!=y && y!=z && x!=z) {
            if(r==0)left[nl++]={x,y,z};else right[nr++]={x,y,z};
        }
    for(int l=0;l<nl;++l)for(int r=0;r<nr;++r){
        auto h=left[l],j=right[r];if(h[0]==j[0]||h[1]==j[1]||h[2]==j[2])continue;
        uint64_t ys=(255ull<<(8*pos[1][h[1]])) | (255ull<<(8*pos[1][j[1]]));
        uint64_t zs=(0x0101010101010101ull<<pos[2][h[2]]) |
                    (0x0101010101010101ull<<pos[2][j[2]]);
        uint64_t box=all[0]&~(ys|zs);
        for(int x=0;x<=len[0];++x)
            if(values[x][0]!=h[0]&&values[x][0]!=j[0])covered[x]|=box;
        if(covered==all){++countByType[0];return;}
    }
    Row B[343];int nb=0;bool different=false;
    bool projection[3][7]={};
    for(int x=0;x<=len[0];++x)for(int y=0;y<=len[1];++y)for(int z=0;z<=len[2];++z)
        if(!(covered[x] & (1ull<<(8*y+z)))){
            projection[0][x]=projection[1][y]=projection[2][z]=true;
            int f=values[x][0],g=values[y][1],h=values[z][2];
            B[nb++]={f,g,h};
            if(f!=g && g!=h && f!=h)different=true;
        }
    if(!different){++countByType[1];return;}
    bool small=true;
    for(auto& p:projection) if(p[0] || count(begin(p),end(p),true)>2)small=false;
    if(small){++countByType[2];return;}
    Row extra[2]={};
    for(int s=0;s<2;++s){
        int occ[20]={};
        for(int i=3*s;i<3*s+3;++i)for(int c:A[i])++occ[c];
        if(count(begin(occ),end(occ),3)<2)abort();
        for(int i=0;i<3;++i)for(int c:A[3*s+i])if(occ[c]!=3)extra[s][i]=c+1;
    }
    int type=0;
    if(extra[0][0]==0 || extra[1][0]==0)type=3;
    else if(extra[0]==extra[1])type=4;
    else abort();
    Row h=extra[extra[0][0]==0 ? 1:0];
    for(int p=0;p<nb;++p){
        if(type==3 && B[p][0]==B[p][1] && B[p][1]==B[p][2])continue;
        for(int i=0;i<3;++i)for(int j=0;j<i;++j)
            if(B[p][i]+1!=h[i] && B[p][j]+1!=h[j] && B[p][i]!=B[p][j])abort();
    }
    ++countByType[type];
}
// Codes of the (nonempty) supports of successive colours decrease
// weakly. Bit i marks list i. Every list must be filled exactly.
static void partition(int bound, int colour){
    int space=0;
    for(int j=0;j<6;++j)if(n[j]<3)space|=1<<j;
    if(!space){check();return;}
    int first=1;
    while(2*first<=space)first*=2;
    for(int m=space;m>=first;m=(m-1)&space)if(m<=bound){
        for(int j=0;j<6;++j)if(m>>j&1)A[j][n[j]++]=colour;
        partition(m,colour+1);
        for(int j=0;j<6;++j)if(m>>j&1)--n[j];
    }
}
int main(){
    partition(63,0);
    printf("Total: %lld\n",total);
    for(int i=0;i<5;++i)printf("%d: %lld\n",i,countByType[i]);
    return (total!=2406208 || countByType[0]+countByType[1]+countByType[2]+
            countByType[3]+countByType[4]!=total);
}
