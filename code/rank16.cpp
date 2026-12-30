// Finite certificate only. C++17. No packages, files, input or parallel workers.
// Rooted types are sorted multisets. Collapse every one-edge rerooting by DSU.
// Binary reduction is online, with a sparse list of nonzero word offsets for
// short pivots. The two families are generated on actual unweighted trees.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

using Word=std::uint64_t;
using Vec=std::vector<int>;
constexpr int N=16;
const auto moment=std::chrono::steady_clock::now();
void guard() {
    if (std::chrono::steady_clock::now()-moment > std::chrono::seconds(13))
        throw std::runtime_error("No certificate on timeout");
}
struct Tree { int size; Word code; Vec children; };
std::vector<Tree> trees;
std::array<Vec,N+1> ids;
std::unordered_map<Word,int> lookup;
// A bracket pair is 1 ... 0. Ids of smaller orders precede larger ones.
Word pack(const Vec& pieces) {
    Word x=1;
    for (int v:pieces)
        x=(x<<(2*trees[v].size)) | trees[v].code;
    return x<<1;
}
void generate(int n,int mass,int first,int stop,Vec& bag) {
    if (mass==0) {
        int pos=int(trees.size());
        Word code=pack(bag);
        if(!lookup.emplace(code,pos).second) throw std::logic_error("duplicate type");
        trees.push_back({n,code,bag});
        ids[n].push_back(pos);
        return;
    }
    for(int v=first;v<stop && trees[v].size<=mass;++v) {
        bag.push_back(v);
        generate(n,mass-trees[v].size,v,stop,bag);
        bag.pop_back();
    }
}
int make(Vec v) {
    std::sort(v.begin(),v.end());
    return lookup.at(pack(v));
}
int plant(int a) { return lookup.at((Word(1)<<(2*trees[a].size+1)) | (trees[a].code<<1)); }
int attach(int a,int b) {
    Vec v=trees[a].children;
    v.push_back(b);
    return make(std::move(v));
}
int merge(int a,int b,int c=0) {
    Vec v=trees[a].children;
    for(int u:{b,c})
        v.insert(v.end(),trees[u].children.begin(),trees[u].children.end());
    return make(std::move(v));
}
int path(int a,int b,int c) {
    Vec v=trees[b].children;
    v.push_back(a);v.push_back(c);
    return make(std::move(v));
}
struct DSU {
    Vec p;
    explicit DSU(int n):p(n) {std::iota(p.begin(),p.end(),0);}
    int top(int v) {
        while(p[v]!=v) { p[v]=p[p[v]];v=p[v]; }
        return v;
    }
    void unite(int i,int j) {
        i=top(i);j=top(j);
        if(i!=j)p[std::max(i,j)]=std::min(i,j);
    }
};
// Independent cut audit over F2. A partition is encoded by the sum of
// 17^(j-1) over its parts j. No digit can exceed 16. On total mass <=16
// the value is at most 17^15 < 2^64. The root component is kept separate.
using CutRow=std::array<Word,4>;
using Open=std::vector<std::pair<Word,int>>;
std::array<Word,N+1> codePart{};
std::vector<Open> memo;
const Open& opened(int t){
    Open& ans=memo[t];
    if(!ans.empty())return ans;
    if(t==0){
        ans.emplace_back(0,1);
        return ans;
    }
    Vec prefix=trees[t].children;
    int j=prefix.back();
    prefix.pop_back();
    int remainder=lookup.at(pack(prefix));
    const Open& L=opened(remainder);
    const Open& R=opened(j);
    Open all;
    all.reserve(2*L.size()*R.size());
    for(auto [a,i]:L)for(auto [b,k]:R){
        // Retain or delete exactly the one child edge.
        all.emplace_back(a+b,i+k);
        all.emplace_back(a+b+codePart[k],i);
    }
    std::sort(all.begin(),all.end());
    for(size_t a=0;a<all.size();){
        size_t b=a+1;
        while(b<all.size() && all[a]==all[b])++b;
        if((b-a)%2)ans.push_back(all[a]);
        a=b;
    }
    assert(!ans.empty());
    return ans;
}
std::vector<CutRow> images;
int cutrank(const Vec& units){
    guard();
    if(codePart[1]==0){
        codePart[1]=1;
        for(int j=2;j<=N;++j)codePart[j]=codePart[j-1]*17;
    }
    memo.resize(trees.size());
    std::unordered_map<Word,int> cols;
    std::array<CutRow,256> basis{};
    int rank=0;
    images.assign(units.size(),CutRow{});
    for(int i=0;i<int(units.size());++i) {
        if(i%256==0)guard();
        CutRow r{};
        for(auto [p,j]:opened(units[i])){
            const Word a=p+codePart[j];
            const int index=cols.emplace(a,int(cols.size())).first->second;
            assert(index<256);
            r[index/64]^=Word(1)<<(index%64);
        }
        images[i]=r;
        for(int w=3;w>=0;){
            if(!r[w]){--w;continue;}
            int j=64*w+63-__builtin_clzll(r[w]);
            if(!basis[j][w]){basis[j]=r;++rank;break;}
            for(int k=0;k<=w;++k)r[k]^=basis[j][k];
        }
    }
    return rank;
}
struct Pivot {
    std::vector<Word> data;
    std::vector<std::pair<int,Word>> shortRow;
};
struct Rank {
    int dim=0, tests=0;
    std::vector<Pivot> piv;
    std::vector<Word> v;
    explicit Rank(int n):piv(n),v((n+63)/64){}
    template<size_t L>
    void add(const std::array<int,L>& line,const Vec& index) {
        if(!(++tests%256)) guard();
        int w=0;
        CutRow closure{};
        // The preceding call cleared v completely.
        for(int i:line) {
            int j=index.at(i);
            assert(j>=0);
            for(int z=0;z<4;++z)closure[z]^=images[j][z];
            v[j/64]^=Word(1)<<(j%64);
            w=std::max(w,j/64);
        }
        if(closure!=CutRow{})throw std::logic_error("nonzero cut image");
        for(;;) {
            while(w>=0 && !v[w])--w;
            if(w<0)return;
            const int pos=w*64+63-__builtin_clzll(v[w]);
            auto& row=piv[pos];
            if(!row.shortRow.empty()) {
                for(auto [i,x]:row.shortRow)v[i]^=x;
            } else if(!row.data.empty()) {
                for(int i=0;i<=w;++i)v[i]^=row.data[i];
            } else {
                ++dim;
                int cnt=0;
                for(int i=0;i<=w;++i)cnt+=v[i]!=0;
                if(cnt<=12) {
                    for(int i=0;i<=w;++i)if(v[i])row.shortRow.emplace_back(i,v[i]);
                } else row.data.assign(v.begin(),v.begin()+w+1);
                std::fill(v.begin(),v.begin()+w+1,0);
                return;
            }
        }
    }
};
int partitions(int n) {
    int p[N+1]={1};
    for(int i=1;i<=n;++i)for(int j=i;j<=n;++j)p[j]+=p[j-i];
    return p[n];
}
std::array<int,2> h(int a){return {plant(a),attach(a,0)};}
int main() {
    static_assert(N<=30);
    const int known[N+1]={0,1,1,1,2,3,6,11,23,47,106,235,551,1301,3159,7741,19320};
    lookup.reserve(400000);trees.reserve(400000);
    std::cout<<"n rooted unrooted six_rows J_rank B_rows combined_rank measured_cut_rank defect\n";
    for(int n=1;n<=N;++n) {
        Vec bag;
        generate(n,n-1,0,int(trees.size()),bag);
        guard();
        DSU eq(int(trees.size()));
        // Forget roots by moving across each edge, not by computing centroid codes.
        for(int i=1;2*i<=n;++i)
            for(int a:ids[i]) for(int b:ids[n-i])
                if(a<b)eq.unite(attach(a,b),attach(b,a));
        Vec index(trees.size(),-1),freq;
        for(int t:ids[n]) {
            int v=eq.top(t);
            if(index[v]<0){index[v]=int(freq.size());freq.push_back(0);}
            index[t]=index[v];
        }
        if(int(freq.size())!=known[n])throw std::logic_error("type count");
        std::vector<std::array<int,6>> rows;
        for(int i=2;i<=n-4;++i)for(int j=2;j<=n-i-2;++j)
            for(int a:ids[i])for(int b:ids[j])for(int c:ids[n-i-j])if(a<c){
                int ab=merge(a,b),bc=merge(b,c);
                std::array<int,6> row={path(c,a,b),path(a,c,b),path(c,0,ab),
                                       path(0,c,ab),path(bc,0,a),path(bc,a,0)};
                rows.push_back(row);
                for(int t:row)++freq.at(index[t]);
            }
        Vec perm(freq.size()),slot(freq.size());
        std::iota(perm.begin(),perm.end(),0);
        std::stable_sort(perm.begin(),perm.end(),[&](int u,int v){return freq[u]>freq[v];});
        for(int i=0;i<int(perm.size());++i)slot[perm[i]]=i;
        for(int t:ids[n])index[t]=slot[index[t]];
        Vec reps(freq.size(),-1);
        for(int t:ids[n])if(eq.top(t)==t)reps[index[t]]=t;
        const int measured=cutrank(reps);
        Rank matrix(int(freq.size()));
        for(auto& row:rows)matrix.add(row,index);
        int sixrank=matrix.dim;
        int bcount=0;
        // |a|+|b|+|c|+1=n. Terms with a or b singleton vanish identically.
        for(int i=2;i<=n-4;++i)for(int j=2;j<=n-i-2;++j)
            for(int a:ids[i])for(int b:ids[j])if(a<b)
                for(int c:ids[n-i-j-1]){
                    std::array<int,16> row{};
                    int k=0;
                    for(int x:h(a))for(int y:h(b)){
                        for(int t:h(y))row[k++]=merge(c,x,t);
                        for(int t:h(x))row[k++]=merge(c,t,y);
                    }
                    assert(k==16);
                    matrix.add(row,index);
                    ++bcount;
                }
        int rk=measured;
        if(rk!=partitions(n)-n+1)throw std::logic_error("cut rank");
        std::cout<<n<<" "<<ids[n].size()<<" "<<freq.size()<<" "<<rows.size()<<" "
                 <<sixrank<<" "<<bcount<<" "<<matrix.dim<<" "<<rk<<" "
                 <<int(freq.size())-rk-sixrank<<std::endl;
        if(matrix.dim+rk!=int(freq.size()))throw std::logic_error("combined rank");
        guard();
    }
    std::cout<<"PASS\n";
}

