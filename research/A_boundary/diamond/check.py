"""Exact local checks and explicit global witnesses. Python 3.10+, standard library."""
from itertools import product, permutations
import json,sys
P='123'
pairs=set(product(P,repeat=2))
I={(c,c) for c in P}
block=['123','321','312']
swap=str.maketrans('23','32')
def chain(k,arm):
    seq=sum([block if j%2==0 else block[::-1] for j in range(k)],[])
    return [w.translate(swap) for w in seq] if arm==1 else seq
def lists(w):
    a,b,c=w
    return [P,P,a+b+'4',a+b+'4',a+c+'4']
# Edges us,ut,vs,vt,st. p,q are exterior edge colors at u,v.
def proper(p,q,V):
    x,y,z,t,h=V
    return all(len(set(row))==3 for row in [(p,x,y),(q,z,t),(x,z,h),(y,t,h)])
def local(w):
    a,b,c=w
    L=lists(w)
    A={(p,q) for p,q in pairs if any(proper(p,q,V) for V in product(*L))}
    assert A=={(p,q) for p,q in pairs if c in (p,q) or p==q==a}
    for i,j in [(0,3),(1,2)]:
        H={(x,y) for x in L[i] for y in L[j]
           if all(len(set(L[r])-{x,y})>=2 for r in range(5) if r not in (i,j))}
        assert H=={(a,a),(b,b)}
    return A
def compose(A,B):
    return {(p,r) for p,q in A for t,r in B if q==t}
def witness(k):
    assert k>=1
    # 0 is center, 1,2,3 the opposite triangle, all other nodes in diamonds.
    edges=[];n=4
    def add(u,v,L,color,tait,kind=''):
        edges.append([u,v,L,color,tait,kind])
    ends=[]
    for arm in (1,2):
        seq=chain(k,arm)
        g=str(arm)
        fixed=[x for x in P if x!=g]
        start=0
        conn=[w[2] for w in seq]+['2'] if arm==1 else ['3']*(len(seq)+1)
        assert conn[0]==('2' if arm==1 else '3')
        for m,w in enumerate(seq):
            u,v,s,t=range(n,n+4);n+=4
            add(start,u,P,conn[m],g,'M' if arm==1 else 'path')
            a,b,c=w
            V=next(V for V in product(*lists(w)) if proper(conn[m],conn[m+1],V)
                   and (V[4]==c if arm==1 else V[0]==V[3]==b))
            types=['cycle']*4+['M'] if arm==1 else ['M','path','path','M','path']
            x,y=fixed
            for (l,r),L,z,h,f in zip([(u,s),(u,t),(v,s),(v,t),(s,t)],lists(w),V,[x,y,y,x,g],types):
                add(l,r,L,z,h,f)
            start=v
        add(start,arm,P,conn[-1],g,'port')
        ends.append(start)
    add(0,3,P,'1','3','port')
    for u,v,z,h in [(1,2,'1','3'),(1,3,'3','2'),(2,3,'2','1')]:
        add(u,v,P,z,h,'triangle')
    assert n==24*k+4 and len(edges)*2==3*n
    assert len({tuple(sorted(e[:2])) for e in edges})==len(edges)
    available=[set() for _ in range(n)]
    ordinary=[set() for _ in range(n)]
    matched={}
    for u,v,L,z,h,f in edges:
        assert u!=v and z in L and h in P and len(set(L))==3
        for r in [u,v]:
            available[r].add(z);ordinary[r].add(h)
        if f=='M' or (f=='port' and v==1):
            for r in ([u,v] if f=='M' else [u]):
                assert r not in matched
                matched[r]=z
    assert all(len(x)==3 for x in available+ordinary)
    assert len(matched)==n-3
    assert sum(len(set(L)-{matched[u],matched[v]})==1 for u,v,L,z,h,f in edges if f=='path')==k
    return dict(k=k,n=n,edge_fields=['u','v','list','proper_list_color','ordinary_color','role_on_U'],edges=edges)
if __name__=='__main__':
    A={w:local(w) for w in map(''.join,permutations(P))}
    print('6 diamond types verified')
    for k in [1,2,3,4,10,31]:
        domains=[]
        for arm in [1,2]:
            R=I
            for w in chain(k,arm):R=compose(R,A[w])
            domains.append(R)
        C={t for t in product(P,repeat=3) if any((x,t[0]) in domains[0] and (y,t[1]) in domains[1]
              and len({x,y,t[2]})==3 for x,y in pairs)}
        assert len(C)==27
        G=witness(k)
        print('k',k,'vertices',G['n'],'|R_U|',len(C),'witness cost',k)
    if len(sys.argv)>1:
        print(json.dumps(witness(int(sys.argv[1]))))
