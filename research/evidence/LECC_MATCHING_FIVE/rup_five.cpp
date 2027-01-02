// Optional accelerator for check_matching_five.py, build as a shared library.
// Input: zero-terminated clauses, first 'base' are axioms, last empty.
#include <vector>
#include <algorithm>
#include <cstdlib>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
extern "C" API int verify(int n,int len,const int *data,int base){
    if(n<=0 || n>10000 || len<1 || base<0 || data[len-1]!=0) return 0;
    std::vector<std::vector<int>> cls,watch(2*n+1);
    std::vector<int> units,q,val(2*n+1,0);
    bool impossible=false;
    auto conflict=[&](const std::vector<int>& c)->bool{
        if(impossible) return true;
        std::fill(val.begin(),val.end(),0);
        q.clear();
        auto assign=[&](int v)->bool{
            if(val[n+v]) return val[n+v]>0;
            val[n+v]=1;val[n-v]=-1;
            q.push_back(v);
            return true;
        };
        for(int v: units) if(!assign(v)) return true;
        for(int v: c) if(!assign(-v)) return true;
        for(size_t i=0;i<q.size();++i){
            int f=-q[i];
            auto &w=watch[n+f];
            for(size_t j=0;j<w.size();){
                auto &d=cls[w[j]];
                if(d[0]==f) std::swap(d[0],d[1]);
                if(d[1]!=f) std::abort();
                if(val[n+d[0]]>0){ ++j; continue; }
                size_t k=2;
                while(k<d.size() && val[n+d[k]]<0) ++k;
                if(k<d.size()){
                    std::swap(d[1],d[k]);
                    watch[n+d[1]].push_back(w[j]);
                    w[j]=w.back();w.pop_back();
                }else{
                    if(!assign(d[0])) return true;
                    ++j;
                }
            }
        }
        return false;
    };
    int ix=0;
    std::vector<int> c;
    for(int i=0;i<len;++i){
        int v=data[i];
        if(v < -n || v > n) return 0;
        if(v){
            if(std::find(c.begin(),c.end(),v)==c.end()) c.push_back(v);
        }else{
            if(ix>=base && !conflict(c)) return -(ix-base+1);
            if(i==len-1) return ix>=base && c.empty();
            if(c.empty()) impossible=true;
            else if(c.size()==1) units.push_back(c[0]);
            else{
                watch[n+c[0]].push_back((int)cls.size());
                watch[n+c[1]].push_back((int)cls.size());
                cls.push_back(c);
            }
            c.clear(); ++ix;
        }
    }
    return 0;
}

