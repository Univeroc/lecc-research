from pathlib import Path
from itertools import product, permutations,combinations
from collections import Counter
def cases():
 for line in (Path(__file__).with_name("p0_b9_fourfull.out")).read_text().splitlines():
    if line.startswith("CASE"):
        _,lists,k,*v=line.split()
        data=[tuple(map(int,r.split(":"))) for r in lists.strip(",").split(",")]
        inc=[tuple(i for i in range(10) if int(w)>>i&1) for w in v]
        yield [r for r,l in data]+[0],[l for r,l in data]+[7],inc
def check(r,L,V):
 for perm in permutations([1,2,4]):
    if perm[0]==4:continue
    S=L[:9];ne=[set() for i in S]
    for vertex in V:
        blocked=0
        for j in range(3):
            if j not in [r[t] for t in vertex]:blocked|=perm[j]
        for e in vertex:
            if e==9:continue
            S[e]&=~blocked
            ne[e].update(set(vertex)-{e,9})
    def f(todo):
        if not todo:return S.copy()
        e=min(todo,key=lambda j:S[j].bit_count())
        old=S[e]
        for x in [1,2,4,8]:
            if old&x and all(S[j]!=x for j in ne[e]-todo):
                S[e]=x
                if (z:=f(todo-{e})):return z
        S[e]=old
        return False
    if (z:=f(set(range(9)))):return perm,z
def key(r,L,V):
    assert all(len(t)==1 for t in V if 9 in t)
    def repr_for(rr):
        vals=[(rr[e],L[e]) for e in range(9)]
        order=sorted(range(9),key=lambda i:vals[i])
        twins=[(i,j) for i,j in combinations(range(9),2) if vals[i]==vals[j]]
        def code(o):
            return tuple(sorted(sum(1<<o.index(i) for i in v) for v in V if 9 not in v))
        u=code(order)
        for a,b in twins:
            o=[a if i==b else b if i==a else i for i in order]
            u=min(u,code(o))
        return tuple(sorted(vals)),u
    return min(repr_for(r),repr_for([3-i if i else 0 for i in r]))
if __name__=="__main__":
    d={key(*c):c for c in cases()}
    print("unique",len(d))
    print("static fail",sum(not check(*c) for c in d.values()))
    print(Counter(tuple(c[1][:3]) for c in d.values() if not check(*c)))
    print(next((c for c in d.values() if not check(*c)),None))
def switch0(d):
    # no root in V except lone; to obstruct shift for pairs with row0, x missing on both sides in same component, or alternating positions on path.
    # closed under changing the marked rows along an independent cycle
    def follow(c,i):
        r,L,V=c
        R=[e for e in range(9) if r[e]!=i]
        j=3-i
        other=2-i if i else 2
        for subset in range(1<<len(R)):
            S={e for t,e in enumerate(R) if (subset>>t)&1}
            if any(set(v)&S and set(v)&(set(R)-S) for v in V): continue
            if any((L[e]&1)==0 and e not in S for e in R): continue
            yield key([j-p if e in S else p for e,p in enumerate(r)],L,V)
    succ={k:[set(follow(c,i)) for i in [1,2]] for k,c in d.items()}
    alive=set(d)
    while True:
        p={k for k in alive if all(a&alive for a in succ[k])}
        print('alive',len(p))
        if p==alive:break
        alive=p
    return {k:d[k] for k in alive}
if __name__=='__main__':
    d=switch0({k:c for k,c in d.items() if not check(*c)})
    print(Counter(tuple(c[1][:3]) for c in d.values()))

from functools import lru_cache
def pairs(v):
 if not v: yield ();return
 for j in range(1,len(v)):
    for q in pairs(v[1:j]+v[j+1:]):
        yield ((v[0],v[j]),)+q

def outside(c,show=False):
 r,L,V=c
 E=[set() for _ in range(9)]
 arms=[]
 for v in V:
    if 9 in v:continue
    for e in v:E[e].update(set(v)-{e})
    for i in range(3):
        if all(r[e]!=i for e in v):
            arms.append((1<<i,v))
 B=tuple(i for i,v in arms)
 def fill(S,remain):
    if not remain:return tuple(S)
    e=min(remain,key=lambda i:S[i].bit_count())
    for x in (1,2,4,8):
        if not(S[e]&x):continue
        T=S[:];T[e]=x
        for f in E[e]&remain:T[f]&=~x
        if (z:=fill(T,remain-{e})):return z
    return False
 @lru_cache(None)
 def ok(colors):
    S=L[:9]
    for i,(_,v) in enumerate(arms):
        for e in v:S[e]&=~colors[i]
    return fill(S,set(range(9)))
 @lru_cache(None)
 def lost(colors,root):
    for perm in permutations([1,2,4]):
        if perm[root.bit_length()-1]==4:continue
        if ok(tuple(perm[k.bit_length()-1] for k in colors)):return False
    return True
 def toggle(colors,moves,bit):
    flips={v for j,pp in enumerate(moves) if bit>>j&1 for v in pp}
    return tuple(q^mm if i in flips else q for i,q in enumerate(colors))
 if not lost(B,1):return False
 for mm in [3,5,6]:
    block=[i for i,j in enumerate(B) if j&mm]
    z=0
    for moves in pairs(block):
        # root outside marked graph. colour 1 can stay put, or flip on a unique path if used in this bicolour subgraph.
        if all(lost(toggle(B,moves,t),1) for t in range(1<<len(moves))):z+=1;continue
        if mm&1 and any(all(lost(toggle(B,moves,t),1^mm if t>>j&1 else 1) for t in range(1<<len(moves))) for j in range(len(moves))):z+=1
    if show: print(mm,z,end=';')
    if not z:return False
 return True
if __name__=="__main__":
    print("residual",Counter([outside(c) for c in d.values()]))
    for k,c in d.items():
        if outside(c):
            print(c[-1]);outside(c,True);print()
