/* C99. Colors in P are 1,2,4. Bit 8 marks an edge using an external color.
   At a leaf, peel the external subgraph in reverse greedy order, until any
   residual can be inherited from the witness. No outer color names needed. */
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
typedef unsigned int ui;
#define M 30
#define N 21
static int n,m,row,limit,loose,tight;
static ui a[M],b[M],domain[M],use[N],value[M],mask[M],*out,hit[M],pref[M],ad[M],frozen;
static int deg[N],inc[N][3],d[M];
static const ui target[3]={2,1,2};
static inline void emit(void){
    for(int e=0;e<m;e++)out[row*m+e]=mask[e];
    row++;
}
static void leaf(ui S){
    ui rest=S;
    for(int e=0;e<m;e++)mask[e]=(value[e]==8?128:value[e]);
    while(rest){
        ui temp=rest;
        int e=-1, best=9;
        while(temp){
            int i=__builtin_ctz(temp);
            temp&=temp-1;
            int k=__builtin_popcount(rest&ad[i]);
            if(k<d[i] && k<best){e=i;best=k;if(k==0)break;}
        }
        if(e<0)break;
        mask[e]=8u<<best;rest^=1u<<e;
    }
    if(rest&~frozen)return;
    for(int v=0;v<3;v++) if(use[v]!=7){loose++;emit();return;}
    tight++;
    for(int v=0;v<3 && row<limit;v++)for(int i=0;i<2 && row<limit;i++){
        int e=inc[v][i],u=v,t=0;
        ui c=target[v];
        while(1){
            if(!(domain[e]&c))break;
            mask[e]|=c; hit[t++]=e;
            u=a[e]+b[e]-u;
            int f=-1;
            for(int j=0;j<deg[u];j++)if(value[inc[u][j]]==c){f=inc[u][j];break;}
            if(f<0){if(u>v)emit();break;}
            c=value[e];e=f;
        }
        while(t){e=hit[--t];mask[e]=value[e];}
    }
}
static void dfs(int left,ui S){
    if(left==0){leaf(S);return;}
    int min=99,best=-1;
    ui choices=0;
    for(int e=0;e<m;e++)if(!value[e]){
        ui avail=domain[e]&~(use[a[e]]|use[b[e]]);
        if(!avail)return;
        int k=__builtin_popcount(avail);
        if(k<min){best=e;min=k;choices=avail;if(k==1)break;}
    }
    int i=a[best],j=b[best];
    while(choices && row<limit){
        ui c=choices&-choices;
        if(choices&pref[best])c=pref[best];
        choices^=c;value[best]=c;
        if(c==8)dfs(left-1,S|(1u<<best));
        else {
            use[i]|=c; use[j]|=c;
            dfs(left-1,S);
            use[i]^=c; use[j]^=c;
        }
        value[best]=0;
    }
}
EXPORT void init(int nn,ui *ends){
    n=nn;m=(n-1)*3/2;
    for(int v=0;v<n;v++){deg[v]=0;use[v]=(v<3)?target[v]:0;}
    for(int e=0;e<m;e++){
        int i=a[e]=ends[2*e], j=b[e]=ends[2*e+1];
        inc[i][deg[i]++]=e;inc[j][deg[j]++]=e;
    }
    for(int e=0;e<m;e++){
        ad[e]=0;
        for(int f=0;f<m;f++)if(f!=e && (a[e]==a[f]||a[e]==b[f]||b[e]==a[f]||b[e]==b[f]))ad[e]|=1u<<f;
    }
}
EXPORT int check(ui *ds,ui *pf,ui *res,int cap,ui *info){
    frozen=0;
    for(int e=0;e<m;e++){
        d[e]=3-__builtin_popcount(ds[e]&7);
        domain[e]=ds[e]|(d[e]?8:0);pref[e]=pf[e];
        if(pf[e]==8)frozen|=1u<<e;
    }
    loose=tight=row=0;limit=cap;out=res;
    dfs(m,0);
    info[0]=loose;info[1]=tight;
    return row;
}
