"""Static list-edge-colouring. Python 3.10+ standard library.
Input edge ID is the row index. F is given (never inferred from a solution).
"""
from collections import defaultdict, Counter
from itertools import product, permutations, combinations
from math import sqrt
from random import Random

def check(ok):
    if not ok:
        raise AssertionError("certificate mismatch")

def ends(rows,i):
    return rows[i][:2]

def adj(rows,ids):
    incident=defaultdict(list)
    for i in sorted(ids):
        u,v,L=rows[i]
        check(u!=v and len(set(L))==len(L)==3)
        incident[u].append(i);incident[v].append(i)
    return incident

def verify(rows,col,lists=True):
    check(len(rows)==len(col))
    for i,(u,v,L) in enumerate(rows):
        if lists:check(col[i] in L)
    for a in adj(rows,range(len(rows))).values():
        check(len({col[i] for i in a})==len(a))

def other(rows,i,u):
    a,b=ends(rows,i);check(u in (a,b))
    return b if u==a else a

def groups(V,nb):
    todo=set(V)
    while todo:
        a=min(todo);todo.remove(a)
        order=[a];par={}
        for u in order:
            for v,e in nb[u]:
                if v in todo:
                    todo.remove(v);par[v]=e;order.append(v)
        yield order,par

# A test is (ordered variables, forbidden words).
def allowed(C,v,x):
    seq,bad=C[v]
    return tuple(x[e] for e in seq) not in bad

def finish(C,x,order,parent):
    for u in reversed(order):
        e=parent[u]
        for x[e] in (0,1):
            if allowed(C,u,x):break
        else:raise AssertionError("not co-independent")

def join(C):
    """Solve the first or the second reduced system. Report odd blocks."""
    uses=defaultdict(list);nb=defaultdict(list);private=defaultdict(list)
    for v,(seq,bad) in C.items():
        check(len(seq)==len(set(seq))>=2 and len(bad)<=2)
        if len(bad)==2:check(all(len(set(p))==2 for p in zip(*bad)))
        for e in seq:uses[e].append(v)
    for e,vs in uses.items():
        if len(vs)==1:private[vs[0]].append(e)
        else:
            check(len(vs)==2)
            v,w=vs
            nb[v].append((w,e));nb[w].append((v,e))
    x={e:0 for e in uses};fail=[]
    for order,_ in groups(C,nb):
        V=set(order)
        h=next((v for v in order if private[v]),None)
        if h is not None:
            par={h:private[h][0]};q=[h]
            for u in q:
                for v,e in nb[u]:
                    if v not in par:par[v]=e;q.append(v)
            finish(C,x,q,par)
            continue
        binary=all(len(nb[u])==2 for u in order)
        if binary:
            roots=[min(order,key=lambda v:len(C[v][1]))]
        else:
            roots=[v for v in order if len(nb[v])>=3]
        for r in roots:
            chunks=[];free=[]
            for vertices,_ in groups(V-{r},nb):
                I=[(u,e) for u in vertices for v,e in nb[u] if v==r]
                root,pivot=I[0];free.extend(e for _,e in I[1:])
                par={root:pivot};q=[root]
                for u in q:
                    for v,e in nb[u]:
                        if v!=r and v not in par:par[v]=e;q.append(v)
                check(set(q)==set(vertices))
                chunks.append((q,par))
            if free:break
        check(free)
        # When free has size one and the root is not binary, fixed one-edge
        # branches must not change between trials. finish is deterministic.
        for test in product((0,1),repeat=min(2,len(free))):
            for e,b in zip(free,test):x[e]=b
            for q,par in chunks:finish(C,x,q,par)
            if allowed(C,r,x):break
        else:
            check(binary and all(len(C[v][1])==2 for v in order))
            fail.append(order)
    omitted={v for a in fail for v in a}
    check(all(allowed(C,v,x) for v in C if v not in omitted))
    return x,fail

def solve(rows,F):
    F=set(F)
    inc=adj(rows,range(len(rows)));incF=adj(rows,F)
    check(all(len(z)==3 for z in inc.values()) and all(len(z)==1 for z in incF.values()))
    check(all(4 in rows[e][2] for e in F))
    U=set(incF);X=set(inc)-U
    check(all(u in U or v in U for u,v,L in rows))
    col=[None]*len(rows)
    for e in F:col[e]=4
    arms={e for u in X for e in inc[u]}
    rest=set(range(len(rows)))-F-arms
    inside=adj(rows,rest)
    check(all(len(inside[u]) in (1,2) for u in U))
    choices={i:sorted(set(rows[i][2])-{4}) for i in rest}
    wires=[];which={}
    for start in sorted(U):
        if len(inside[start])!=1 or start in which:continue
        u=start;edges=[];options=[];prev=None
        while True:
            e=next((e for e in inside[u] if e in rest),None)
            if e is None:break
            edges.append(e);rest.remove(e)
            p=choices[e][:2]
            if prev is not None and any(i==j for i,j in zip(p,prev)):p.reverse()
            check(prev is None or all(i!=j for i,j in zip(p,prev)))
            prev=p;options.append(p);u=other(rows,e,u)
        check(edges)
        which[start]=(len(wires),options[0]);which[u]=(len(wires),options[-1])
        wires.append((edges,options))
    # Independently solve the detached cycles by trying possible first colours.
    cycle_count=0
    while rest:
        cycle_count+=1
        start=rows[min(rest)][0];u=start;es=[]
        while True:
            e=next((e for e in inside[u] if e in rest),None)
            if e is None:break
            rest.remove(e);es.append(e);u=other(rows,e,u)
        check(u==start)
        for a in choices[es[0]]:
            links=[{a:None}]
            for e in es[1:]:
                links.append({b:c for b in choices[e] for c in links[-1] if b!=c})
            b=next((b for b in links[-1] if b!=a),None)
            if b is not None:
                for e,t in reversed(list(zip(es,links))):
                    col[e]=b;b=t[b]
                break
        else:raise ValueError("uncolourable detached cycle")
    first={};third={};ports={};count=Counter()
    for v in sorted(X):
        good=[];ports[v]=[]
        for e in inc[v]:
            w,p=which[other(rows,e,v)];count[w]+=1
            L=set(rows[e][2])-{4};ports[v].append((e,L,w,p))
            if len(L)==3:good.append((w,p))
            else:third[v]=(w,p,L)
        check(len(good)>=2 and len(set(t[2] for t in ports[v]))==3)
        seq=tuple(w for w,_ in good)
        common=set.intersection(*(set(p) for w,p in good))
        bad={tuple(p.index(z) for w,p in good) for z in common}
        first[v]=seq,bad
    check(all(count[i]==2 for i in range(len(wires))))
    _,cycles=join(first)
    second=first.copy();virtual=0;ori={};local={}
    for j,Q in enumerate(cycles):
        block={};auto=False
        for v in Q:
            del second[v]
            w,p,D=third[v]
            P=next(set(a) for _,L,_,a in ports[v] if len(L)==3)
            ori[v]=P
            T=P&D
            check(T)
            if len(T)>1 or not T<=set(p):auto=True;continue
            badbit=p.index(next(iter(T)))
            if block.setdefault(w,badbit)!=badbit:auto=True
        if auto:continue
        if len(block)==1:
            w,b=next(iter(block.items()))
            check(sum(1 for v in Q if third[v][0]==w)==2)
            # Its two ends lie inside this same circuit.
            local[w]=1-b
        else:
            virtual+=1
            # Integer vertex IDs, virtual IDs follow the original graph.
            second[max(inc)+1+j]=tuple(block),{tuple(block.values())}
    bits,left=join(second);check(not left)
    check(not (set(local)&set(bits)))
    bits.update(local)
    for i in range(len(wires)):bits.setdefault(i,0)
    for Q in cycles:
        for v in Q:
            w,p,D=third[v]
            available=ori[v]&(D-{p[bits[w]]})
            if available:
                t=min(available);break
        else:raise AssertionError("second system lost a repair")
        for _,L,w,p in ports[v]:
            if len(L)==3:bits[w]=p.index(t)
        known=set(first[v][0]);todo=set(Q)-{v}
        while todo:
            u=next(q for q in sorted(todo) if known.intersection(first[q][0]))
            todo.remove(u)
            for w in first[u][0]:
                if w not in known:
                    known.add(w)
                    for bits[w] in (0,1):
                        if allowed(first,u,bits):break
            check(allowed(first,u,bits))
    for i,(es,opt) in enumerate(wires):
        for e,p in zip(es,opt):col[e]=p[bits[i]]
    for v in X:
        domains=[L-{p[bits[w]]} for _,L,w,p in ports[v]]
        matching=next(s for s in permutations((1,2,3)) if all(z in D for z,D in zip(s,domains)))
        for (e,_,_,_),z in zip(ports[v],matching):col[e]=z
    verify(rows,col);check(all(col[e]==4 for e in F))
    return col,(len(X),len(wires),len(cycles),virtual,cycle_count)

def stress(m,extra=0):
    # J on 2m clusters. Slot r of i goes to slot r of map_r(i).
    check(m>=2 and m%2==0 and extra%2==0)
    N=2*m
    def mate(i,r):
        return [(i^1), (i-1 if i%2==0 else (i+1)%N)%N, (i+m)%N][r]
    rows=[];F=[];ordinary=[];slot={};X=3*N
    def put(u,v,S,r,isF=False):
        if isF:F.append(len(rows))
        rows.append((u,v,tuple(map(int,S))));ordinary.append(r%3+1)
    for i,r in product(range(N),range(3)):
        for t in range(3):
            s=slot[i,r,t]=X+len(slot)
            L='123' if r!=t else ('134' if i%2==0 else '234')
            put(3*i+r,s,L,t)
    # The path corresponding to a pair of arms has ordinary colour t+1.
    paths=[]
    for (i,r,t),s in slot.items():
        dest=(mate(i,r),r,t) if r==t else (i,3-r-t,t)
        if s<slot[dest]:paths.append((s,slot[dest],t))
        f=(mate(i,(t+1)%3),r,t) if r==t else (mate(i,2),r,t)
        if s<slot[f]:put(s,slot[f],('134','234','124')[t],t+2,True)
    # Increase lengths by 2h, adding a parallel precoloured edge to each
    # alternate new internal pair. Only the base construction is simple.
    n=X+len(slot)
    for s,b,t in paths:
        x=s
        for _ in range(extra//2):
            put(x,n,'124',t+1);put(n,n+1,'124',t)
            put(n,n+1,'234',t+2,True);x=n+1;n+=2
        put(x,b,'124',t+1)
    verify(rows,ordinary,False)
    check(len(rows)==3*n//2)
    if not extra:check(len({tuple(sorted((u,v))) for u,v,_ in rows})==len(rows))
    return rows,F

def brute(rows,F=None,ordinary=False):
    used=defaultdict(set);col=[None]*len(rows)
    def rec(left):
        if not left:return tuple(col)
        def dom(i):
            u,v,L=rows[i]
            D={1,2,3} if ordinary else set(L)
            if F is not None and i in F:D&={4}
            return D-used[u]-used[v]
        i=min(left,key=lambda j:(len(dom(j)),j))
        u,v,_=rows[i]
        for c in sorted(dom(i)):
            col[i]=c;used[u].add(c);used[v].add(c)
            z=rec(left-{i})
            if z:return z
            used[u].remove(c);used[v].remove(c)
        return None
    return rec(set(range(len(rows))))

def short_loop():
    data=[(0,1,'123'),(0,2,'123'),(1,2,'124'),(0,3,'134'),
          (4,5,'123'),(4,6,'123'),(5,6,'124'),(4,7,'234'),(3,7,'124'),
          (1,5,'124'),(2,7,'124'),(6,3,'124')]
    rows=[(u,v,tuple(map(int,l))) for u,v,l in data];F={9,10,11}
    o=brute(rows,ordinary=True);a=brute(rows);b=brute(rows,F)
    check(o and a and not b);verify(rows,o,False);verify(rows,a)
    print("loop case ordinary",o,"lists",a,"fixed 4",b)

def compare_join():
    # Every allowed local failure set on three small graphs against brute force.
    graphs=[[[0,1],[1,2],[0,2]], [[0,1,2],[0,1,2]],
            [[0,1,2],[0,1],[2,3,4],[3,4]]]
    for seqs in graphs:
        def menus(seq):
            words=list(product((0,1),repeat=len(seq)))
            return [set()]+[{w} for w in words]+[{w,tuple(1-b for b in w)} for w in words if w[0]==0]
        n=1+max(max(s) for s in seqs)
        total=bad=0
        for sel in product(*(menus(s) for s in seqs)):
            C={i:(tuple(s),f) for i,(s,f) in enumerate(zip(seqs,sel))}
            x,blocks=join(C)
            exists=any(all(allowed(C,v,y) for v in C) for y in product((0,1),repeat=n))
            check(exists==(not blocks))
            total+=1;bad+=not exists
        print("join",seqs,total,"infeasible",bad)

def no_common_perfect(m):
    rows,F=stress(m)
    X=6*m
    # One centre misses 4 completely. At the specified outer vertices
    # every incident edge misses the specified colour (1,2,3 respectively).
    inc=adj(rows,range(len(rows)))
    special={0:4, X+9:1, X+2*9+4:2, X+3*9+8:3}
    for v,z in special.items():
        for e in inc[v]:
            u,w,_=rows[e]
            rows[e]=(u,w,tuple(t for t in (1,2,3,4) if t!=z))
    for v,z in special.items():
        check(all(z not in rows[e][2] for e in inc[v]))
    _,info=solve(rows,F)
    print("no common perfect",m,"witnesses",special,"stats",info)

def two_centres():
    # All arm lists and one-edge paths permitted by the theorem on a
    # two-centre graph. Edges in the prescribed matching have list 124.
    palettes=list(combinations((1,2,3,4),3))
    menus=[[(1,2,3)]*3]
    for r,L in product(range(3),palettes[1:]):
        a=menus[0].copy();a[r]=L;menus.append(a)
    stats=Counter()
    for a,b in product(menus,repeat=2):
        fixed=[(0,i+2,a[i]) for i in range(3)]+[(1,i+5,b[i]) for i in range(3)]
        fixed+=[(i+2,5+(i+1)%3,(1,2,4)) for i in range(3)]
        for ms in product(palettes,repeat=3):
            rows=fixed+[(i+2,i+5,ms[i]) for i in range(3)]
            _,info=solve(rows,{6,7,8})
            stats[info[2]]+=1
    check(sum(stats.values())==6400)
    print("two centres",sorted(stats.items()))

def random_wires():
    # Randomly pair three ports per centre, with no wire returning to
    # its own centre. Length and the two-state transfer vary independently.
    rng=Random(311);total=0;counts=Counter()
    pal=list(combinations((1,2,3,4),3))
    for _ in range(360):
        h=rng.choice([2,4,6,8,10,12])
        slots=list(range(h,4*h))
        while True:
            rng.shuffle(slots)
            if all(a//3!=b//3 for a,b in zip([u-h for u in slots[::2]],[v-h for v in slots[1::2]])):break
        rows=[]
        for i in range(h):
            t=rng.randrange(4)
            for j in range(3):
                rows.append((i,h+3*i+j,rng.choice(pal[1:]) if t==j else pal[0]))
        for u,v in zip(slots[::2],slots[1::2]):
            length=rng.randint(1,6)
            for j in range(length-1):
                w=h+len(slots);slots.append(w)
                rows.append((u,w,rng.choice(pal)));u=w
            rows.append((u,v,rng.choice(pal)))
        # Two copies, with corresponding wire vertices joined in F.
        n=h+len(slots)
        rows=rows+[(u+n,v+n,L) for u,v,L in rows]
        F=set(range(len(rows),len(rows)+len(slots)))
        rows+=[(u,u+n,rng.choice(pal[1:])) for u in slots]
        _,info=solve(rows,F);total+=1;counts[info[2]]+=1
    print("random wire lengths",total,sorted(counts.items()))

def compare_lists():
    # Stress arbitrary lists at ports and actual wire colour pairs.
    rng=Random(76);stats=Counter()
    for _ in range(300):
        rows,F=stress(2);part=set(F);data=[]
        for i,(u,v,L) in enumerate(rows):
            if i in part:L=tuple(sorted([4]+rng.sample([1,2,3],2)))
            elif u<12:
                if set(L)!={1,2,3} and rng.randrange(4):L=tuple(sorted([4]+rng.sample([1,2,3],2)))
                else:L=(1,2,3)
            else:L=tuple(sorted(rng.sample([1,2,3,4],3)))
            data.append((u,v,L))
        _,info=solve(data,F)
        stats[info[2]]+=1
    print('random',sorted(stats.items()))
    # Isolated even cycle and an odd cycle with a third colour. One F
    # edge between each corresponding pair, making a triangular prism.
    for n in (3,4,5):
        rows=[];F=[]
        for i in range(n):
            for j in (0,n):rows.append((i+j,(i+1)%n+j,(1,2,3) if i==0 else (1,2,4)))
            F.append(len(rows));rows.append((i,i+n,(2,3,4)))
        _,info=solve(rows,F);check(info[-1]==2)
    print('detached cycles',6)

if __name__=='__main__':
    check(2*sqrt(2)>2)
    compare_join()
    short_loop()
    for m,h in [(2,0),(4,0),(8,0),(16,0),(4,4)]:
        rows,F=stress(m,h)
        c,s=solve(rows,F)
        check(s==(6*m,9*m,2*m,2*m,0))
        print("stress",m,h,"V",len(adj(rows,range(len(rows)))),"E",len(rows),
              "centres/wires/repairs/virtual/detached",s)
    compare_lists()
    no_common_perfect(8)
    two_centres()
    random_wires()
