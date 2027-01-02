"""Run with Python >=3.10 in same directory as verify.py."""
from itertools import product, combinations
from verify import direct
P=set("123")
def anchored(E,ports,L):
    # enumerate perfect matchings of the original vertices using exactly one half-edge
    n=max(max(e) for e in E)+1
    out=set()
    for i,v in enumerate(ports):
        for J in combinations(range(len(E)),(n-1)//2):
            if len({v}|{x for j in J for x in E[j]})!=n:continue
            adj=[[] for _ in range(n)]
            for j,(a,b) in enumerate(E):
                if j not in J:
                    adj[a].append(b);adj[b].append(a)
            # bipartite residual internal graph = even cycles plus a path
            side={}
            valid=True
            for u in range(n):
                if u in side:continue
                side[u]=0
                todo=[u]
                while todo:
                    y=todo.pop()
                    for x in adj[y]:
                        if x in side:valid &= side[x]!=side[y]
                        else:side[x]=1-side[y];todo.append(x)
            if not valid:continue
            for a in P:
                for cols in product(*(L[j] for j in J)):
                    c={v:a}
                    for j,h in zip(J,cols):
                        for x in E[j]:c[x]=h
                    if any(c[u] in P-{a} for k,u in enumerate(ports) if k!=i):continue
                    if all(len(set(L[j])-{c[u],c[w]})>=2 for j,(u,w) in enumerate(E) if j not in J):
                        out.add(str(i+1)+a);break
    return out
def test(name,E,ports,L):
    R={''.join(t) for t in direct(E,ports,L,['123']*3)}
    B=anchored(E,ports,L)
    eligible=set()
    for j,a in product(range(3),'123'):
        b,c=sorted(P-{a})
        S={t[:j]+t[j+1:] for t in R if t[j]==a and t.count(a)==1}
        if len(S)>=3 or {b+c,c+b}<=S:eligible.add(str(j+1)+a)
    assert B<=eligible
    print(name,'s',len(R),'r',sum(len(set(t))==3 for t in R),'certificates',sorted(B))
    return R,B
T=[(0,1),(1,2),(2,0)]
H=[(0,1),(0,1),(1,2),(2,3),(2,4),(3,4)]
X=[(0,4),(0,5),(1,3),(2,3),(1,4),(1,4),(2,5),(2,5),(0,6)]
A,_=test('A1',T,[0,1,2],'124 124 134'.split())
R,B=test('H',H,[0,3,4],'124 124 234 236 136 136'.split())
S,C=test('swap',H,[0,3,4],'124 124 134 136 236 236'.split())
assert len(R&S)==15 and not any(len(set(t))==3 for t in R&S)
print('H/swap common certificates',sorted(B&C))
test('H*',H,[0,3,4],'124 124 234 124 234 234'.split())
test('seven',X,[6,6,3],'123 124 124 123 134 134 234 234 123'.split())
F={''.join(t) for t in product('123',repeat=3)}-A
for i,a in product(range(3),'123'):
    D=sorted(t[:i]+t[i+1:] for t in F if t[i]==a and t.count(a)==1)
    print(i+1,a,D)
D,E2=test('cyclic',H,[0,3,4],'234 234 134 136 126 126'.split())
print('H/cyclic',sorted(B&E2),len(R&D),sorted(R&D))
