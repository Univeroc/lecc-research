// Optional independent implementation of the four support families.
// C++17. Up to eleven internal vertices and fifteen internal edges.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;

struct Terms {
    unsigned test, inc;
    int sign;
};
struct Filter {
    int m,n;
    unsigned full;
    int left[15],right[15],port[2],limit[15];
    vector<uint8_t> allowed;
    vector<unsigned> matches;
    void generate(int i,unsigned mask,unsigned vs) {
        if(i==m){matches.push_back(mask);return;}
        generate(i+1,mask,vs);
        unsigned ends=(1u<<left[i])|(1u<<right[i]);
        if(!(vs&ends))generate(i+1,mask|(1u<<i),vs|ends);
    }
    void eliminate(unsigned mask) {
        const unsigned active=full^mask;
        unsigned sub=active;
        while(!allowed[mask|sub]){
            if(!sub)return;
            sub=(sub-1)&active;
        }
        vector<vector<int>> stars(n);
        int capacity=0;
        for(int i=0;i<m;++i) if(active>>i&1){
            stars[left[i]].push_back(i);
            stars[right[i]].push_back(i);
            capacity+=limit[i];
        }
        vector<pair<int,vector<Terms>>> factors;
        for(const auto &row: stars) {
            int k=int(row.size());
            if(k<2)continue;
            int degree=k*(k-1)/2;
            capacity-=degree;
            vector<int> perm={0,1,2};
            perm.resize(k);
            vector<Terms> terms;
            do{
                unsigned test=0,inc=0;
                int sign=1;
                for(int i=0;i<k;++i) {
                    int j=row[i],p=perm[i];
                    if(p>limit[j]) {sign=0;break;}
                    if(p) {
                        // The current value is already bounded by limit[j].
                        // For an increment by 1 at a limit-2 edge, its high
                        // bit must be zero. All other positive increments
                        // require a current value of zero.
                        test|=(p==1 && limit[j]==2?2u:3u)<<(2*j);
                        inc|=unsigned(p)<<(2*j);
                    }
                    for(int r=0;r<i;++r)if(perm[r]>p)sign=-sign;
                }
                if(sign)terms.push_back({test,inc,sign});
            }while(next_permutation(perm.begin(),perm.end()));
            if(terms.empty())return;
            int score=int(terms.size());
            factors.push_back({score,std::move(terms)});
        }
        if(capacity<0)return;
        sort(factors.begin(),factors.end(),[](auto const& a,auto const& b){
            return a.first < b.first;
        });
        unordered_map<unsigned,int64_t> dp,ndp;
        dp[0]=1;
        for(auto const &factor:factors){
            ndp.clear();
            for(auto [x,c]:dp) if(c)
                for(auto [test,inc,sign]:factor.second) if(!(x&test))
                    ndp[x+inc]+=sign*c;
            dp.swap(ndp);
            if(dp.empty())return;
        }
        for(auto [x,c]:dp) if(c){
            unsigned free=0;
            for(int i=0;i<m;++i)
                if((active>>i&1) && int(x>>(2*i)&3)<limit[i])free|=1u<<i;
            unsigned t=free;
            for(;;) {
                allowed[t|mask]=0;
                if(!t)break;
                t=(t-1)&free;
            }
        }
    }
    void family(unsigned pos) {
        unsigned used=0;
        for(int i=0;i<m;++i)limit[i]=2;
        for(int p=0;p<2;++p) {
            int v=port[p];
            if(pos>>p&1)used|=1u<<v;
            else for(int i=0;i<m;++i)if(left[i]==v||right[i]==v)--limit[i];
        }
        allowed.assign(1u<<m,1);
        matches.clear();
        generate(0,0,used);
        for(unsigned mask:matches)eliminate(mask);
        unsigned count=0;
        for(uint8_t b:allowed)count+=b;
        cout<<count;
        for(unsigned i=0;i<=full;++i)if(allowed[i])cout<<' '<<i;
        cout<<'\n';
    }
    void run(){
        while(cin>>m>>port[0]>>port[1]){
            if(m<1||m>15)throw runtime_error("edge count");
            n=0;full=(1u<<m)-1;
            for(int i=0;i<m;++i){
                if(!(cin>>left[i]>>right[i]))throw runtime_error("truncated record");
                n=max(n,1+max(left[i],right[i]));
                if(min(left[i],right[i])<0 || n>11 || left[i]==right[i])
                    throw runtime_error("invalid endpoints");
            }
            vector<int> degree(n);
            for(int i=0;i<m;++i){++degree[left[i]];++degree[right[i]];}
            for(int v:port)++degree.at(v);
            if(*max_element(degree.begin(),degree.end())>3)throw runtime_error("invalid degree");
            for(unsigned pos=0;pos<4;++pos)family(pos);
            cout.flush();
        }
    }
};

int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    Filter f;
    f.run();
}
