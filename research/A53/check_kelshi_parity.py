"""Python 3.11, standard library. Run without -O."""
from itertools import product,combinations
from collections import Counter
H="01 12 23 34 45 56 67 70".split()
W="AB BC CD DE EF FG GH HI IJ JA".split()
ports="1A 2B 3C 5H 6F 7E".split()
M=['04']+ports+['DI','GJ']
E=H+W+M
L=dict(zip(E,"124 124 124 134 134 134 124 124 234 234 234 124 124 234 123 234 123 234 123 124 124 124 124 134 124 124 124".split()))
G=set(''.join(E))
def solve(ids,pins,holes=0):
    used={x:set()for x in G}
    def rec(todo,cost,cur):
        if not todo:
            if not cost: yield cur.copy()
            return
        def options(f):
            return ({pins[f]} if f in pins else set(L[f]))-used[f[0]]-used[f[1]]
        j=min(todo,key=lambda f:(f not in pins,len(options(f)),f))
        u,v=j
        for col in sorted(options(j)):
            used[u].add(col);used[v].add(col)
            cur[j]=col
            yield from rec(todo-{j},cost,cur)
            used[u].remove(col);used[v].remove(col)
        if cost and j not in pins:
            cur[j]='-'
            yield from rec(todo-{j},cost-1,cur)
    yield from rec(set(ids),holes,{})

def matmul(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]

def trace_cycle(rows,pins):
    U=[[int(i==j) for j in range(3)] for i in range(3)]
    for i,c in enumerate(pins):
        V=[[int(len({x,y,c})==3) for y in rows[i]] for x in rows[i-1]]
        U=matmul(U,V)
    return sum(U[k][k] for k in range(3))

def old_example():
    fixed='2B 6F DI GJ 01 34 5H 7E'.split()
    inside=Counter(z['1A']+z['3C'] for z in solve(H+ports+['04'],dict.fromkeys(fixed,'4')))
    assert inside=={'12':4,'21':4}
    for e,wanted in [('DI',[12,8,0]),('GJ',[12,24,0])]:
        for c,n in zip("124",wanted):
            F=dict.fromkeys(fixed,'4')
            F[e]=c
            outside={}
            for x,y in product('12',repeat=2):
                p=['4']*10
                p[0],p[2]=x,y
                for v in e:
                    p[ord(v)-65]=c
                outside[x+y]=trace_cycle([L[f] for f in W],p)
            rec=Counter(s['1A']+s['3C'] for s in solve(W+ports+['DI','GJ'],F)
                        if '4' not in s['1A']+s['3C'])
            assert rec==Counter(outside)
            full=list(solve(E,F))
            assert sum(inside[k]*outside[k] for k in inside)==len(full)==n
            if not n:
                assert next(solve(E,F,1),None) is not None
            print(e,c,[outside[k] for k in ('11','12','21','22')],n)

def family(q):
    # Vertex indices 0..6q-1 on the outside, then q disjoint 8-vertex blocks.
    es,ls,rows,z=[],[],[],[]
    def add(u,v,l,r,c):
        es.append((u,v));ls.append(l);rows.append(r);z.append(c)
    for k in range(q):
        for j in range(6):
            t=6*k+j
            gap=2+k%2
            l='123' if j==gap else '124'
            color='413212'[j] if gap==2 else '412312'[j]
            add(t,(t+1)%(6*q),l,1+j%2,color)
    for k in range(q):
        u=6*q+8*k
        for j,l in enumerate('124 124 124 134 134 234 234 124'.split()):
            add(u+j,u+(j+1)%8,l,1+j%2,'42141321'[j])
        add(u,u+4,'123',0,'2')
        v=6*k
        t=6*((k-1)%q)
        for j,b,l,c in [(1,v,'124','1'),(3,v+1,'124','2'),
                        (2,t+2,'124','4'),(5,t+3,'134','4'),
                        (6,v+4,'234','4'),(7,v+5,'124','4')]:
            add(u+j,b,l,0,c)
    return es,ls,rows,z

def check_graph(q):
    es,ls,rows,z=family(q)
    assert len(set(map(frozenset,es)))==len(es)==21*q
    assert set(u for f in es for u in f)==set(range(14*q))
    for v in range(14*q):
        ids=[i for i,e in enumerate(es) if v in e]
        assert len(ids)==3 and {rows[i] for i in ids}=={0,1,2}
        assert len({z[i] for i in ids})==3
    assert all(c in l for c,l in zip(z,ls))
    for r in range(3):
        assert not set.intersection(*(set(l) for a,l in zip(rows,ls) if a==r))
    if q<=3:
        # A graph has a nontrivial cut of size <=3 only if some deletion
        # of two edges disconnects it or leaves a nontrivial bridge.
        for a,b in combinations(range(len(es)),2):
            adj=[[] for _ in range(14*q)]
            for j,(u,v) in enumerate(es):
                if j!=a and j!=b:
                    adj[u].append(v);adj[v].append(u)
            tin={};low={}
            def dfs(u,p):
                tin[u]=low[u]=len(tin)
                size=1
                for v in adj[u]:
                    if v==p:
                        continue
                    if v not in tin:
                        sub=dfs(v,u)
                        if low[v]>tin[u]:
                            assert min(sub,14*q-sub)==1
                        size+=sub
                        low[u]=min(low[u],low[v])
                    else:
                        low[u]=min(low[u],tin[v])
                return size
            assert dfs(0,-1)==14*q
    return es,ls

def check_family():
    # Direct count on the 5-cycle and on the short inner path.
    inside=Counter()
    for m,n in product('12',repeat=2):
        for u,v,h,w,d in product('13','23','23','12','123'):
            if u==v or v==h or h==w or d in (u,w):
                continue
            for x,y in product('12',repeat=2):
                if m!=x and x!=y and y!=n:
                    inside[m+n]+=1
    assert inside=={'12':7,'21':7}
    for q in [2,3,4,5,6,7,8]:
        es,ls=check_graph(q)
        total=0
        # Sum over all simultaneous internal states. Enumerate colourings on
        # the outside by a transfer matrix on actual edge colours.
        for states in product(inside,repeat=q):
            pins=''.join(k+'4444' for k in states)
            allowed=[('4' if j%6==0 else ls[j]) for j in range(6*q)]
            v={('4','4'):1}
            for i in range(1,len(allowed)):
                nxt=Counter()
                for (first,u),count in v.items():
                    for c in allowed[i]:
                        if len({u,c,pins[i]})==3:
                            nxt[first,c]+=count
                v=nxt
            m=sum(count for (first,u),count in v.items() if len({u,first,pins[0]})==3)
            for s in states:
                m*=inside[s]
            total+=m
        assert total==7**q*(3**q+(-1)**q)
        print('q',q,'number of completions',total)
def check_prism():
    # Enumerate the minimum number of blank residual edges on each cycle.
    def cost(rows):
        d={(x,x):int(x=='-') for x in rows[0]+'-'}
        for S in rows[1:]:
            next_d={}
            for (a,b),v in d.items():
                for c in S+'-':
                    if b==c!='-':
                        continue
                    key=(a,c)
                    next_d[key]=min(next_d.get(key,10**6),v+int(c=='-'))
            d=next_d
        return min(v for (a,b),v in d.items() if a!=b or a=='-')
    for n in (5,7,9):
        assert 2*cost(['12']*n)==2
        assert cost((['12']*(n-1)+['13'])*2)==0
    print('odd prisms n=5,7,9: 2 -> 0 across candidates')
if __name__=='__main__':
    check_prism()
    old_example()
    check_family()
    print('OK')
