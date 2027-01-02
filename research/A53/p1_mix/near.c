/* Exact separation oracle. Color set = bits 0..q-1, q<=15.
   Input lists as masks, outputs sets of required (edge,color) entries.
   No compiler-specific headers needed. */
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
typedef unsigned int ui;
#define M 45
#define N 31
static int n,m,row,limit,loose,tight,fail,steps,ind,seed;
static ui a[M],b[M],domain[M],use[N],value[M],mask[M],*out,hit[M],pref[M];
static int deg[N],inc[N][3];
static const ui target[3]={2,1,2};
static inline void emit(void){
    
    row++;
}
static void leaf(void){
    int e,u,f,v;
    for(e=0;e<m;e++) mask[e]=value[e];
    for(v=0;v<3;v++) if(use[v]!=7){loose++;emit();return;}
    tight++; int before=row;
    for(v=0;v<3 && row<limit;v++)for(int i=0;i<2 && row<limit;i++){
        e=inc[v][i]; u=v;
        ui c=target[v];
        int t=0;
        while(1){
            if(!(domain[e]&c))break;
            mask[e]|=c; hit[t++]=e;
            u=a[e]+b[e]-u;
            f=-1;
            for(int j=0;j<deg[u];j++)if(value[inc[u][j]]==c){f=inc[u][j];break;}
            if(f<0){if(u>v)emit();break;}
            c=value[e];e=f;
        }
        while(t){e=hit[--t];mask[e]=value[e];}
    }
    if(row==before)fail++; if(row==before+1)steps++;
}
static void dfs(int left){
    if(left==0){leaf();return;}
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
        choices^=c;value[best]=c;use[i]|=c;use[j]|=c;
        dfs(left-1);
        value[best]=0;use[i]^=c;use[j]^=c;
    }
}
EXPORT void init(int nn,ui *ends){
    n=nn;m=(n-1)*3/2;
    for(int v=0;v<n;v++){deg[v]=0;use[v]=(v<3)?target[v]:0;}
    for(int e=0;e<m;e++){
        int i=a[e]=ends[2*e], j=b[e]=ends[2*e+1];
        inc[i][deg[i]++]=e;inc[j][deg[j]++]=e;
    }
}

EXPORT void evaluate(ui *ds,ui *info){
    for(int e=0;e<m;e++){domain[e]=ds[e];pref[e]=0;}
    loose=tight=fail=steps=row=0;limit=2000000000;
    dfs(m);
    info[0]=tight;info[1]=fail;info[2]=row;info[3]=steps;
}
