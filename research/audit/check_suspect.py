"""Check three fixed static 3-list inputs. Python >=3.10, standard library.
Run from repo root: python -B audit/check_suspect.py
An edge record is (u, v, missing true colour) with vertices numbered 1..24.
"""
from collections import Counter
from itertools import combinations

if not __debug__:
    raise SystemExit("Run without -O, the checks use assertions.")
V = set(range(1,25))
Q = {1,2,3,4}

def closed():
    # The two contacts omitted by small block i are the pair indexed by i.
    E, rank, sol = [], [], []
    for i, contacts in enumerate(((21,22,23,24), (19,20,23,24),
                                  (19,20,21,22), (20,19,21,22,23,24)),1):
        start = 4*i-3
        sides = sorted(Q-{i, i%4+1})
        for k, t in enumerate(contacts):
            v = start+k
            j = (t-19)//2 + 1
            r = 3 if i==4 else 1+sorted({1,2,3}-{j}).index(i)
            E.extend([(v, t, i), (v, start+(k+1)%len(contacts), i)])
            rank.extend([r, (2 if k%2==0 else 1) if i==4 else
                         (3-r if k%2==0 else 3)])
            sol.extend([i%4+1, sides[k%2]])
    return tuple(E), rank, sol

def path_control():
    # ENUMERATION/JOINT.md sec.2
    E = []
    for i in range(1,5):
        b = 4*i-3
        E += [(v,v+1,i) for v in range(b,b+3)]
        for h in range(2):
            for delta in (1,2,3):
                x = b+3*h if delta<3 else b+1+h
                E.append((x,17+(i+delta-1)%4+4*h,i))
    return tuple(E)

def ring_control():
    # ATG/RELEASE_COST.md sec.4 with t=1
    E, row = [], []
    for b in range(4):
        for j in range(6):
            E.append((6*b+j+1,6*b+(j+1)%6+1,b+1))
            row.append(3-j%3-(j+1)%3)
        for r in range(3):
            c=(b+1)%4
            u=6*b+r+3*(b==0 and r==0)
            v=6*c+r+3*(not (c==0 and r==0))
            E.append((u+1,v+1,(b-1)%4+1))
            row.append(r)
    return tuple(E),row

def incs(E):
    inc = {v:[] for v in V}
    assert len(E)==36 and len({tuple(sorted((x,y))) for x,y,_ in E})==36
    for e,(x,y,i) in enumerate(E):
        assert x!=y and i in Q
        inc[x].append(e)
        inc[y].append(e)
    assert all(len(es)==3 for es in inc.values())
    return inc

def other(E,e,v):
    return E[e][0]^E[e][1]^v

def witness(E,inc,col,actual):
    assert len(col)==len(E)
    for e,(_,_,i) in enumerate(E):
        assert col[e] in (Q-{i} if actual else {1,2,3})
    assert all(len({col[e] for e in es})==3 for es in inc.values())

def check_closed(E,rank,sol):
    inc=incs(E)
    witness(E,inc,rank,False)
    witness(E,inc,sol,True)
    def walk(v, allowed):
        seen={v}
        todo=[v]
        while todo:
            x=todo.pop()
            for e in inc[x]:
                if not allowed(e): continue
                y=other(E,e,x)
                if y not in seen:
                    todo.append(y)
                    seen.add(y)
        return seen

    ids={frozenset((u,v)):e for e,(u,v,i) in enumerate(E)}
    def path(vs):
        return [ids[frozenset((v,w))] for v,w in zip(vs,vs[1:])]
    odd=[19,5,6,7,23,17,16,15,14,19]
    assert len(set(odd[:-1]))==len(odd)-1 and len(path(odd))%2
    trials=0
    disconnected=0
    for size in range(4):
        for cut in combinations(range(len(E)),size):
            trials+=1
            A=walk(1,lambda e:e not in cut)
            if A==V: continue
            B=walk(min(V-A),lambda e:e not in cut)
            assert A|B==V and sorted((len(A),len(B)))==[1,23] and size==3
            disconnected+=1
    assert (trials,disconnected)==(7807,24)
    print("closed: cuts",trials,"disconnected",disconnected,"ordinary/list witnesses OK")
    verts={}
    for i in sorted(Q):
        # K: vertices isolated in the support of i.
        Z={v for v in V if all(E[e][2]==i for e in inc[v])}
        assert Z and all(sum(other(E,e,v) in Z for e in inc[v])==2 for v in Z)
        # Recover actual same-list block. Check full three-row forcing for D3.
        verts[i]={x for u,v,w in E if w==i for x in (u,v)}
        assert walk(min(Z),lambda e:E[e][2]==i)==verts[i]
        contacts=verts[i]-Z
        assert len(contacts)>2
        for t in contacts:
            outside=[Q-{E[e][2]} for e in inc[t] if E[e][2]!=i]
            assert len(outside)==2 and set.union(*outside)==Q
        print("  missing",i,"isolated",sorted(Z),"contacts",sorted(contacts))
    for a,b in combinations(sorted(Q),2):
        # D1: all blocks pairwise meet. Each colour has one connected support
        # in the block graph, and the two difference symbols occur together.
        assert verts[a]&verts[b]
        assert len({i for i in Q if {a,b} <= Q-{i}})==2
        # D2: the two connected single-choice blocks joined by three double edges.
        j=min({1,2,3}-{a,b})
        k,=Q-{a,b,j}
        t,s=17+2*j,18+2*j
        def tip(v,i):
            e,=[e for e in inc[v] if E[e][2]==i]
            return other(E,e,v)
        vs=[tip(t,a),t,tip(t,k),tip(s,k),s,tip(s,b)]
        assert len(set(vs))==6 and [E[e][2] for e in path(vs)]==[a,k,k,k,b]
        print("  H",a,b,"bridge",vs)
    print("edge order: u,v,missing,row,solution")
    for (u,v,i),r,c in zip(E,rank,sol):
        print(u,v,i,r,c,sep=",")

def perfect(E,inc,free):
    if not free:
        yield ()
        return
    v=min(free)
    for e in inc[v]:
        w=other(E,e,v)
        if w in free:
            for rest in perfect(E,inc,free-{v,w}):
                yield (e,)+rest

def complement(E,inc,M):
    # Valid row iff the 2-factor of remaining edges has even cycles only.
    C={v:[e for e in inc[v] if e not in M] for v in V}
    assert all(len(es)==2 for es in C.values())
    side={}
    cycles=0
    for v in sorted(V):
        if v in side: continue
        side[v]=0
        cycles+=1
        todo=[v]
        while todo:
            x=todo.pop()
            for e in C[x]:
                y=other(E,e,x)
                if y in side:
                    if side[x]==side[y]: return None
                else:
                    side[y]=1-side[x]
                    todo.append(y)
    return C,cycles

def reverse(E,M,C,a):
    # Edges of M have bit positions 0..11. For each end, need a released
    # neighbour if its incident cycle edge contains a. At a final step the
    # two neighbouring row edges must both be outside the pending set.
    at={v:1<<i for i,e in enumerate(M) for v in E[e][:2]}
    forced=sum(1<<i for i,e in enumerate(M) if E[e][2]==a)
    options=[]
    for i,e in enumerate(M):
        ends=[]
        for v in E[e][:2]:
            touches=need=0
            for f in C[v]:
                q=at[other(E,f,v)]
                touches |= q
                if E[f][2]!=a: need |= q
            assert not (touches & (1<<i))
            ends.append((touches,need))
        options.append(ends)
    optional=((1<<len(M))-1)^forced
    rel=optional
    counts=Counter()
    while True:
        J=forced|rel
        S=J
        while S:
            todo=S
            while todo:
                bit=todo & -todo
                todo ^= bit
                (x,u),(y,v)=options[bit.bit_length()-1]
                if not ((x&S) or (u&~J)) or not ((y&S) or (v&~J)):
                    S ^= bit
                    break
            else:
                break
        counts[rel.bit_count(), 'pass' if S==0 else 'no_last' if S==J else 'partial']+=1
        if rel==0: break
        rel=(rel-1)&optional
    assert sum(counts.values())==2**optional.bit_count()
    return counts

def census(name,E,fixed=None):
    inc=incs(E)
    n=good=weighted=0
    total=Counter()
    by_colour=Counter()
    ref=Counter()
    for M in perfect(E,inc,V):
        n+=1
        out=complement(E,inc,M)
        if out is None: continue
        C,cycles=out
        good+=1
        weighted+=2**cycles
        for a in sorted(Q):
            ans=reverse(E,M,C,a)
            total.update(ans)
            by_colour[a]+=sum(ans.values())
            if fixed and len({fixed[e] for e in M})==1: ref.update(ans)
    assert weighted%6==0
    print(name,"perfect",n,"valid rows",good,"unordered decompositions",weighted//6,
          "row-colour choices",4*good,"all releases",sum(total.values()))
    print("  by colour",sorted(by_colour.items()))
    print("  released/pass/partial/no_last")
    for k in sorted({k for k,outcome in total}):
        print(" ",k,*(total[k,s] for s in ('pass','partial','no_last')))
    print("  pass",sum(v for (k,s),v in total.items() if s=='pass'),"zero release pass",total[0,'pass'])
    if name=='closed':
        assert good and all(s=='no_last' for k,s in total)
    if name=='paths': assert total[0,'pass']>=4
    if fixed:
        assert sum(v for (k,s),v in ref.items() if k==0)==12
        print("  supplied decomposition only",sum(ref.values()),"pass",
              sum(v for (k,s),v in ref.items() if s=='pass'),"zero release pass",ref[0,'pass'])

if __name__=="__main__":
    E,rank,sol=closed()
    check_closed(E,rank,sol)
    census("closed",E,rank)
    census("paths",path_control())
    census("rings",*ring_control())
