"""Small-profile check and fixed-row test from LECC_KELSHI_GAPS.md. Python 3.10+, no library dependency.

Edges have integer IDs 0,...,n-1. ends[e] is a pair of distinct integer vertices.
row[e] is an ordinary 3-edge-colouring (labels 0,1,2). A is the support of a.
blocks is a list of actual candidate sets P_K. Output None concerns ONLY the
fixed-row class in the text. Enumerating the input blocks is not part of solve.
"""
from collections import defaultdict, deque
from itertools import product, combinations

def independent(ends, M):
    return len({v for e in M for v in ends[e]}) == 2 * len(M)

def layout(ends,row,A,i):
    assert set(row) <= {0,1,2} and i in {0,1,2}
    assert all(u!=v for u,v in ends) and len({frozenset(t) for t in ends})==len(ends)
    assert len(ends)==len(row)
    for k in range(3):
        assert independent(ends,{e for e,h in enumerate(row) if h==k})
    base={e for e in A if row[e]==i}
    used={v for e in base for v in ends[e]}
    rem={e for e in A if not used.intersection(ends[e])}
    adj=defaultdict(list)
    for e in sorted(rem):
        for v in ends[e]:adj[v].append(e)
    assert all(len(S)<=2 for S in adj.values())
    opts=[]; paths=[]; short=[]
    for start in sorted(adj,key=lambda v:(len(adj[v]),v)):
        if not any(e in rem for e in adj[start]):continue
        v=start; path=[]
        while True:
            e=next((x for x in adj[v] if x in rem),None)
            if e is None:break
            path.append(e); rem.remove(e)
            x,y=ends[e]; v=x if v==y else y
        if start==v or len(path)%2==1:
            if start==v:assert len(path)%2==0
            base.update(path[::2])
        else:
            d=len(path)//2
            if d==1:short.append(len(opts))
            positions=(0,1) if d==1 else range(1,d)
            opts.append({t:set(path[:2*t:2]+path[2*t+1::2]) for t in positions})
            paths.append(path)
    assert not rem and independent(ends,base)
    return base,opts,paths,short

def assign(domains,bans):
    """One slot is in at most one forbidden pair. Assign distinct resources."""
    dual={}
    for pair in bans:
        u,v=sorted(pair)
        if u[1] not in domains[u[0]] or v[1] not in domains[v[0]]:continue
        if u in dual or v in dual:
            raise ValueError("A slot has multiple partners; check the input hypotheses")
        dual[u]=v;dual[v]=u
    def resource(x):return min(x,dual.get(x,x))
    options=[{resource((j,t)):t for t in sorted(D)} for j,D in enumerate(domains)]
    owner={}; chosen={}
    for start in range(len(domains)):
        todo=deque([start]); seen={start}; parent={}; last=None
        while todo and last is None:
            v=todo.popleft()
            for r in options[v]:
                if r in parent:continue
                parent[r]=v
                if r not in owner:
                    last=r;break
                w=owner[r]
                if w not in seen:
                    seen.add(w);todo.append(w)
        if last is None:return None
        while last is not None:
            v=parent[last]; prev=chosen.get(v)
            chosen[v]=last;owner[last]=v;last=prev
    result=[options[j][chosen[j]] for j in range(len(domains))]
    assert not any(all(result[j]==t for j,t in pair) for pair in bans)
    return result

def solve(ends,row,A,blocks,i):
    """Return a matching or None within the specified fixed-row class."""
    base,opts,paths,short=layout(ends,row,A,i)
    blocks=[set(B) for B in blocks]
    assert all(B<=set(A) for B in blocks)
    for decision in product(*(opts[j] for j in short)):
        fixed=base.copy()
        domains=[set(opt) for opt in opts]
        for j,t in zip(short,decision):
            fixed.update(opts[j][t]);domains[j]={t}
        bans=set();large=[];impossible=False
        for B in blocks:
            if B & fixed:continue
            bad={j:frozenset(t for t,M in opt.items() if not M & B)
                 for j,opt in enumerate(opts) if j not in short}
            if any(not S for S in bad.values()):continue
            bad={j:S for j,S in bad.items() if len(S)<len(opts[j])}
            if not bad:
                impossible=True;break
            if len(bad)==1:
                j,S=next(iter(bad.items()));domains[j].difference_update(S)
            elif len(B)>=5:
                large.append(list(bad.items()))
            else:
                if len(bad)!=2 or any(len(S)!=1 for S in bad.values()):
                    raise ValueError("Small-block shape failed; check the input hypotheses")
                bans.add(frozenset((j,next(iter(S))) for j,S in bad.items()))
        if impossible:continue
        for choices in product(*large):
            D=[S.copy() for S in domains]
            for j,S in choices:D[j].difference_update(S)
            if not all(D):continue
            val=assign(D,bans)
            if val is not None:
                M=base.copy()
                for j,t in enumerate(val):M.update(opts[j][t])
                assert independent(ends,M) and all(M & B for B in blocks)
                return M
    return None

def direct(ends,row,A,blocks,i):
    """Direct product over every choice in the same matching class."""
    base,opts,paths,short=layout(ends,row,A,i)
    for pieces in product(*(list(O.values()) for O in opts)):
        M=base.union(*pieces)
        assert independent(ends,M)
        if all(M & B for B in blocks):return M
    return None

def colourable(ends,L,E):
    """Exact backtracking for a single small induced edge-set with given lists."""
    adj={e:{f for f in E if f!=e and set(ends[e])&set(ends[f])} for e in E}
    c={}
    def rec():
        if len(c)==len(E):return True
        options={e:L[e]-{c[f] for f in adj[e] if f in c} for e in E if e not in c}
        e=min(options,key=lambda e:len(options[e]))
        for a in options[e]:
            c[e]=a
            if rec():return True
            del c[e]
        return False
    return rec()

def build(lengths,pairs,unary=(),locked=False,star=False):
    """A slot (j,t) means edges 2t and 2t+1 on path j, numbered from 1.
    A private outer arm pair adjacent to two forced 0-row edges is 'closed'.
    The two edges at every slot have one common missing true colour.
    """
    ends=[];row=[];L=[];blocks=[];Klist=[];slots={};num=0
    def vertex():
        nonlocal num
        num+=1;return num
    def edge(x,y,r,miss=4):
        e=len(ends);ends.append((x,y));row.append(r);L.append({1,2,3,4}-{miss})
        return e
    for j,n in enumerate(lengths):
        v=[vertex() for _ in range(n+1)]
        E=[edge(v[k-1],v[k],1+(k-1)%2,1) for k in range(1,n+1)]
        for t in range(1,n//2):slots[j,t]=(v[2*t],E[2*t-1],E[2*t])
    def closed():
        u,v,w=vertex(),vertex(),vertex()
        a=edge(u,v,2,1);b=edge(v,w,1,1)
        edge(u,vertex(),0,3);edge(w,vertex(),0,3)
        return v,a,b
    def join(X,Y):
        c,a,b=X;d,f,g=Y
        mid=edge(c,d,0)
        for e in (f,g):L[e]={1,3,4}
        blocks.append({a,b,f,g});Klist.append({a,b,f,g,mid})
    for s,t in pairs:join(slots[s],slots[t])
    for s in unary:join(slots[s],closed())
    if locked:join(closed(),closed())
    if star:
        v=vertex()
        E={edge(v,vertex(),r,1) for r in range(3)}
        blocks.append(E);Klist.append(E)
    A={e for e in range(len(ends)) if 4 in L[e]}
    T=[S-{4} for S in L]
    for B,K in zip(blocks,Klist):
        assert B==K&A and not colourable(ends,T,K)
        assert all(colourable(ends,T,K-{e}) for e in K)
    # There is an unrestricted solution: give the entire ordinary row 1 colour 4.
    # Every other edge still has at least two colours, on paths and even cycles.
    assert all(4 in L[e] for e in range(len(ends)) if row[e]==1)
    assert colourable(ends,L,set(range(len(ends))))
    return ends,row,A,blocks

def graph_instance(n,links,extra=None):
    degree=[0]*n;pairs=[]
    for j,k in links:
        degree[j]+=1;degree[k]+=1
        pairs.append(((j,degree[j]),(k,degree[k])))
    return build([2*(d+1+int(extra==j)) for j,d in enumerate(degree)],pairs)

def test():
    cases=0;tests=0
    def check(data,expected):
        nonlocal cases,tests
        ends,row,A,B=data
        for i in range(3):
            yes=solve(ends,row,A,B,i) is not None
            assert yes==(direct(ends,row,A,B,i) is not None)
            if i==0:assert yes==expected
            tests+=1
        cases+=1
    check(build([],[],locked=True),False)
    check(build([4],[],[(0,1)]),False)
    check(build([6],[],[(0,1)]),True)
    check(build([6,2,3],[],[(0,1)],star=True),True)
    check(graph_instance(2,[(0,1),(0,1)]),True)
    for n in range(2,10):
        chain=[(j,j+1) for j in range(n-1)]
        check(graph_instance(n,chain),False)
        check(graph_instance(n,chain,n-1),True)
        check(graph_instance(n,chain+[(n-1,0)]),True)
        check(graph_instance(n,[(0,j) for j in range(1,n)]),False)
    print('real fixtures',cases,'row checks',tests)
    # A genuine shared-candidate example: adjacent trivalent stars, all lists 234.
    # Extra edges extend the two outer endpoints.
    ends=[(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(4,7)]
    row=[0,1,2,2,1,2,1]; A=set(range(7))
    B=[{0,1,2},{0,3,4}]
    T=[{2,3} for _ in A]
    for K in B:
        assert not colourable(ends,T,K) and all(colourable(ends,T,K-{e}) for e in K)
    assert colourable(ends,[{2,3,4} for _ in A],A)
    for i in range(3):assert (solve(ends,row,A,B,i) is not None)==(direct(ends,row,A,B,i) is not None)
    print('shared-candidate fixture',1,'row checks',3)
    # All matchings on the slot set, for every ordered domain size vector
    # of sum <=7; this comparison uses no graph or list hypothesis.
    def all_bans(pool):
        if not pool:
            yield ()
            return
        x,*others=pool
        yield from all_bans(others)
        for j,y in enumerate(others):
            if y[0]==x[0]:continue
            for b in all_bans(others[:j]+others[j+1:]):
                yield (frozenset((x,y)),)+b
    def vectors(n):
        if n==0:yield ()
        for d in range(1,n+1):
            for v in vectors(n-d):yield (d,)+v
    count=0
    for n in range(1,8):
        for sizes in vectors(n):
            D=[set(range(d)) for d in sizes]
            pool=[(j,t) for j,S in enumerate(D) for t in sorted(S)]
            for ban in all_bans(pool):
                ans=assign(D,ban)
                brute=any(not any(all(vals[j]==t for j,t in B) for B in ban)
                          for vals in product(*D))
                assert (ans is not None)==brute
                count+=1
    print('abstract resource tests',count)
    # Check shape projection of arbitrary large constraints separately.
    # These are not asserted to be T-critical sets.
    ends,row,A,B=build([2,6,6],[])
    largecases=0
    for S in combinations(sorted(A),5):
        for T in [{0,3,6,8,10},{1,2,4,9,11}]:
            blocks=[set(S),T]
            ans=solve(ends,row,A,blocks,0)
            assert (ans is not None)==(direct(ends,row,A,blocks,0) is not None)
            largecases+=1
    print('abstract large-constraint tests',largecases)
    # Check the six row permutations criterion used in the proof.
    def permute_words():
        from itertools import permutations
        for length in [3,4]:
            for rows in product(range(3),repeat=length):
                for missing in product(range(3),repeat=length):
                    fail=not any(all(p[x]!=m for x,m in zip(rows,missing))
                                 for p in permutations(range(3)))
                    h=[{m for r,m in zip(rows,missing) if r==u} for u in range(3)]
                    hall=(any(len(S)==3 for S in h)
                         or any(len(S&T)==2 for S,T in combinations(h,2))
                         or bool(set.intersection(*h)))
                    assert hall==fail
                    yield 1
    print('row pattern tests',sum(permute_words()))
def check_small_profiles():
    """Only a count check of necessary conditions, not a proof of those conditions.
    A coordinate 3 denotes either 3 or 4 in a one-row block.
    """
    from collections import Counter
    from itertools import permutations, combinations_with_replacement
    types=sorted({a for w in ((3,0,0),(3,1,0),(2,2,0),(1,1,1),(2,1,1))
                  for a in permutations(w)})
    def filter_profile(S):
        h=sum(w.count(0)==2 for w in S)
        if h>2:return "three single-row"
        for i in range(3):
            missed=[w for w in S if w[i]==0]
            singles=[w for w in S if w[i]==1]
            d=len(missed);u=len(singles)
            if not d or d+u<3:return "row count"
            if d==1:
                if 2 not in missed[0]:return "one missed, wrong shape"
                if u==2:
                    for J in singles:
                        if 3 in J:
                            q=J.index(3)
                            if not any(L[i]==2 and L[q]>0 for L in S):
                                return "equation (3)"
            if d==2:
                if any(w.count(0)==2 for w in missed) and u<2:
                    return "leaf exchange"
                if any(x==y==3 for x,y in zip(*missed)):
                    return "same main row"
        return "survivor"
    expected=tuple(sorted(((1,1,1),(1,1,1),(0,2,2),(2,0,2),(2,2,0))))
    for m in range(1,6):
        tally=Counter();left=[]
        for S in combinations_with_replacement(types,m):
            status=filter_profile(S)
            tally[status]+=1
            if status=="survivor":left.append(S)
        assert left==([expected] if m==5 else [])
        print("row profiles",m,sum(tally.values()),"remaining before section 6",len(left))
    print("remaining profile",expected)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    check_small_profiles()
    test()
