"""Forward verification of the supervisor's three fixed inputs, Python 3.10+.
Default: embedded data, no imports from the project. --compare: original reverse code.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Keep assertions enabled.")

DATA = """id,u,v,missing,ordinary_row,list_color
1,1,21,1,1,2
2,1,2,1,2,3
3,2,22,1,1,2
4,2,3,1,3,4
5,3,23,1,1,2
6,3,4,1,2,3
7,4,24,1,1,2
8,4,1,1,3,4
9,5,19,2,1,3
10,5,6,2,2,1
11,6,20,2,1,3
12,6,7,2,3,4
13,7,23,2,2,3
14,7,8,2,1,1
15,8,24,2,2,3
16,8,5,2,3,4
17,9,19,3,2,4
18,9,10,3,1,1
19,10,20,3,2,4
20,10,11,3,3,2
21,11,21,3,2,4
22,11,12,3,1,1
23,12,22,3,2,4
24,12,9,3,3,2
25,13,20,4,3,1
26,13,14,4,2,2
27,14,19,4,3,1
28,14,15,4,1,3
29,15,21,4,3,1
30,15,16,4,2,2
31,16,22,4,3,1
32,16,17,4,1,3
33,17,23,4,3,1
34,17,18,4,2,2
35,18,24,4,3,1
36,18,13,4,1,3"""
records = [tuple(map(int, s.split(','))) for s in DATA.splitlines()[1:]]
assert [r[0] for r in records] == list(range(1, 37))
closed = [(u,v,c) for _,u,v,c,_,_ in records]
V = set(range(1,25))
Q = {1,2,3,4}

def controls():
    # Same labelling as the supervisor. Edge positions below are one-based.
    paths, rings = [], []
    for i in range(1,5):
        first = 4*i-3
        paths.extend((x,x+1,i) for x in range(first,first+3))
        for h in range(2):
            for d in range(1,4):
                x = first + (1+h if d==3 else 3*h)
                paths.append((x,17+4*h+(i-1+d)%4,i))
    for i in range(4):
        u = 6*i+1
        v = (u+5)%24+1
        rings.extend((u+j,u+(j+1)%6,i+1) for j in range(6))
        ports = (3,1,2) if u==1 else (0,1,2)
        inner = (0,4,5) if v==1 else (3,4,5)
        rings.extend((u+s,v+t,1+(i-1)%4) for s,t in zip(ports,inner))
    return paths,rings

def setup(data):
    global E, ends, miss, inc, near, lists
    E = set(range(1,37))
    assert len(data)==36
    ends = {i:frozenset((u,v)) for i,(u,v,m) in enumerate(data,1)}
    assert all(len(p)==2 and p<=V for p in ends.values()) and len(set(ends.values()))==36
    miss = {i:m for i,(u,v,m) in enumerate(data,1)}
    assert set(miss.values()) == Q
    lists = {e:Q-{miss[e]} for e in E}
    inc = {v:{e for e in E if v in ends[e]} for v in V}
    assert all(len(es)==3 for es in inc.values())
    near = {e:set.union(*(inc[v] for v in ends[e]))-{e} for e in E}

def verify(col, domains):
    assert set(col)==E and all(col[e] in domains[e] for e in E)
    assert all(len({col[e] for e in s})==3 for s in inc.values())

def colourings(domains, fixed):
    # Exact search; no constraint on uncommitted occurrences of the main colour.
    col = dict(fixed)
    assert all(col[e] in domains[e] and all(col.get(f)!=col[e] for f in near[e]) for e in col)
    def dfs(left):
        if not left:
            verify(col,domains)
            yield col.copy()
            return
        options = {e:domains[e]-{col[f] for f in near[e] if f in col} for e in left}
        e = min(left,key=lambda i:(len(options[i]),i))
        for c in sorted(options[e]):
            col[e] = c
            yield from dfs(left-{e})
            del col[e]
    yield from dfs(E-col.keys())

ordinary = {e:{1,2,3} for e in range(1,37)}
def rows():
    # At vertex 1 each decomposition admits exactly one normalization.
    normalized = dict(zip(sorted(inc[1]),(1,2,3)))
    seen = set()
    decomp = set()
    for z in colourings(ordinary,normalized):
        triple = tuple(tuple(e for e in sorted(E) if z[e]==r) for r in (1,2,3))
        assert triple not in decomp
        decomp.add(triple)
        seen.update(triple)
    return sorted(seen),len(decomp)

def walk(seed,neighbors):
    found = {seed}
    while True:
        old = len(found)
        found.update(set().union(*(neighbors(x) for x in found)))
        if len(found)==old:
            return found

def check_graph():
    verify({e:r for e,_,_,_,r,_ in records},ordinary)
    verify({e:c for e,_,_,_,_,c in records},lists)
    index = {pair:e for e,pair in ends.items()}
    odd = [19,5,6,7,23,17,16,15,14]
    assert len(odd)==len(set(odd)) and len(odd)%2
    assert all(frozenset(p) in index for p in zip(odd,odd[1:]+odd[:1]))
    def component(x,gone):
        return walk(x,lambda v:set().union(*(ends[e] for e in inc[v]-gone)))
    tests = separated = 0
    for k in range(4):
        for cut in combinations(E,k):
            gone = set(cut)
            tests += 1
            A = component(1,gone)
            if A!=V:
                separated += 1
                assert sorted([len(A),24-len(A)])==[1,23] and k==3
                assert component(min(V-A),gone)==V-A
    assert (tests,separated)==(7807,24)
    blocks = {a:{e for e in E if miss[e]==a} for a in Q}
    types = {v:{miss[e] for e in inc[v]} for v in V}
    assert sum(len(t)-1 for t in types.values())==12
    assert sum(miss[e]!=miss[f] for v in V for e,f in combinations(inc[v],2))==18
    for a,B in blocks.items():
        assert walk(min(B),lambda e:near[e]&B)==B
        I = {v for v in V if inc[v]<=B}
        W = {v for v in V if inc[v]&B}-I
        assert len(I)==len(W)>=4
        assert all(sum(ends[e]<=I for e in inc[v])==2 for v in I)
        assert all(len(inc[v]&B)==1 and set.union(*(lists[e] for e in inc[v]-B))==Q for v in W)
        # Every two edges missing a at v include an edge going to an isolate.
        for v in V:
            for e,f in combinations(inc[v]&B,2):
                assert ((ends[e]|ends[f])-{v})&I
    for a,b in combinations(sorted(Q),2):
        assert any({a,b}<=s for s in types.values()) and len(Q-{a,b})==2
        # Generate a length-five path instead of relying on preselected bridges.
        def bridges(vs,labels):
            if not labels:
                yield vs
                return
            v = vs[-1]
            for e in inc[v]&blocks[labels[0]]:
                w, = ends[e]-{v}
                if w not in vs:
                    yield from bridges(vs+[w],labels[1:])
        p = next(p for k in sorted(Q-{a,b}) for x in sorted(V)
                 for p in bridges([x],[a,k,k,k,b]))
        assert len(p)==len(set(p))==6
        print("H",a,b,p)
    print("closed graph: witnesses, cuts, K, D1-D3 and last-step obstruction OK")

# Bit j of a Python integer refers to initial vacancy mask j, 0 <= j < 4096.
N = 1<<12
ALL = (1<<N)-1
IN = [sum(1<<j for j in range(N) if j>>i&1) for i in range(12)]
def forward(M,a):
    owner = {v:i for i,e in enumerate(M) for v in ends[e]}
    initial = ALL
    for i,e in enumerate(M):
        if miss[e]==a:
            initial &= IN[i]
    options = []
    for i,e in enumerate(M):
        for v in ends[e]:
            hit,allowed = 0,IN[i]
            for f in inc[v]-{e}:
                w, = ends[f]-{v}
                k = owner[w]
                assert k!=i
                hit |= 1<<k
                if miss[f]!=a:
                    allowed &= IN[k]
            options.append((1<<i,hit,allowed))
    # dp[d] holds exactly the initial J for which d has already been deleted.
    dp = [0]*N
    dp[0] = initial
    win = 0
    for d,group in enumerate(dp):
        if not group:
            continue
        if (group>>d)&1:
            win |= 1<<d
        for bit,hit,allowed in options:
            if not (d & (bit|hit)):
                dp[d|bit] |= group & allowed
    return initial,win

def actual(M,a):
    F = {e for e in M if miss[e]!=a}
    def fits(S):
        return next(colourings(lists,{e:a for e in S}),None) is not None
    if fits(F):
        return [],0
    minimal = []
    count = 0
    for k in range(len(F)+1):
        for t in combinations(sorted(F),k):
            S = set(t)
            if any(B<=S for B in minimal):
                count += 1
            elif not fits(S):
                minimal.append(S)
                count += 1
    print("infeasible full row",M,"colour",a,"promises",sorted(F),
          "cores",[sorted(s) for s in minimal],"failures",count)
    return minimal,count

def small_certificates():
    # x,y,z are the three free spoke pairs, repeated on opposite sides below.
    from itertools import product
    for t_values,expected in [((2,3),{"223311","331122"}),
            ((4,),{"131322","213321","223311","232322","233323","331122"})]:
        found = set()
        for s,t,u,v,w,h in product((2,3),t_values,(1,3),(1,3),(1,2),(1,2)):
            pairs = [(v,h),(u,w),(s,h),(t,w),(t,v),(s,u)]
            if any(x==y for x,y in pairs):
                continue
            for word in product(*({1,2,3}-{x,y} for x,y in pairs)):
                state = 0
                seen = {0}
                for c in word:
                    state ^= c
                    seen.add(state)
                if state==0:
                    found.add(''.join(map(str,word)))
                    assert seen=={0,1,2,3}
        assert found==expected
        print("parity-filtered spoke words",sorted(found))

def compare_module():
    import importlib.util
    source = Path(__file__).resolve().parent.parent/'audit'/'check_suspect.py'
    spec = importlib.util.spec_from_file_location("original",source)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def main():
    other = compare_module() if "--compare" in sys.argv else None
    controls_data = controls()
    if other:
        test,r,c = other.closed()
        assert list(test)==closed and r==[t[4] for t in records] and c==[t[5] for t in records]
        assert list(other.path_control())==controls_data[0]
        assert list(other.ring_control()[0])==controls_data[1]
    for name,data,expected in zip(("closed","paths","rings"),(closed,*controls_data),
            ((91,106,262144,{}),(36,56,125952,{0:44}),(78,95,253824,{3:13,4:13,5:5}))):
        setup(data)
        if name=="closed":
            check_graph()
            small_certificates()
        R,n = rows()
        if other:
            inc0 = other.incs(data)
            rows0 = {tuple(sorted(e+1 for e in m)) for m in other.perfect(data,inc0,V)
                     if other.complement(data,inc0,m)}
            assert set(R)==rows0
        totals,passed,bad = Counter(),Counter(),Counter()
        fullbad = Counter()
        cores = set()
        for M in R:
            for a in sorted(Q):
                ini,win = forward(M,a)
                totals[a] += ini.bit_count()
                if other:
                    m = tuple(e-1 for e in M)
                    C,_ = other.complement(data,inc0,m)
                    old = other.reverse(data,m,C,a)
                    assert ini.bit_count()==sum(old.values())
                    assert win.bit_count()==sum(v for (k,s),v in old.items() if s=='pass')
                    if name=="closed":
                        assert all(s=='no_last' for k,s in old)
                h = sum(miss[e]==a for e in M)
                while win:
                    j = (win&-win).bit_length()-1
                    passed[j.bit_count()-h] += 1
                    win &= win-1
                    if name=="closed":
                        raise AssertionError(("unexpected win",M,a,j))
                if name=="closed":
                    core,count = actual(M,a)
                    if count:
                        bad[a] += count
                        fullbad[a] += 1
                        cores.update(tuple(sorted(s)) for s in core)
        print(name,"decompositions",n,"rows",len(R),"choices",4*len(R),
              "all",sum(totals.values()),"by colour",dict(totals),
              "passes by number released",dict(sorted(passed.items())))
        assert (n,len(R),sum(totals.values()),dict(passed))==expected
        if name=="closed":
            assert bad=={4:13} and fullbad=={4:2}
            assert cores=={(3,8,10,18),(5,8,10,18),(2,6,10,14,18,22)}
            print("true extension, no release",4*len(R)-sum(fullbad.values()),
                  "all releases",sum(totals.values())-sum(bad.values()))
    print("PASS", "with comparison" if other else "standalone")

if __name__=="__main__":
    main()
