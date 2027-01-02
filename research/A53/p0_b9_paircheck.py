"""For each T, verify whether any candidate pairings survive outside flips + ordinary-cycle checks."""
from itertools import permutations, combinations
from collections import Counter
from functools import lru_cache
from pathlib import Path
def cases():
 for line in (Path(__file__).with_name("p0_b9_marked.out")).read_text().splitlines():
    if line.startswith("T "):
        _,lists,k,*v=line.split()
        data=[tuple(map(int,r.split(":"))) for r in lists.strip(",").split(",")]
        inc=[tuple(i for i in range(9) if int(w)>>i&1) for w in v]
        yield [r for r,l in data],[l for r,l in data],inc
def bits(m):
 while m:
    b=m&-m;yield b;m^=b
@lru_cache(None)
def pairs(m):
 if not m:return ((),)
 x=m&-m
 return tuple((x|y,)+z for y in bits(m^x) for z in pairs(m^x^y))
pal=[tuple(sum(perm[i] for i in range(3) if 1<<i & S) for S in range(8)) for perm in permutations((1,2,4))]
def key(r,L,V):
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

def run(r,L,V,valid):
 n=len(r)
 E=[tuple(i for i,v in enumerate(V) if j in v) for j in range(n)]
 R=[1<<j for j in r]
 occ=[7^sum(R[e] for e in v) for v in V]
 neigh=[set(V[i]+V[j])-{e} for e,(i,j) in enumerate(E)]
 @lru_cache(None)
 def fill(S):
    if not S:return True
    def dfs(av, todo):
        if not todo:return True
        i=min(todo,key=lambda e:av[e].bit_count())
        other=todo-{i}
        for t in bits(av[i]):
            rem=list(av)
            for j in neigh[i]&other:rem[j]&=~t
            if dfs(rem,other):return True
        return False
    return dfs(S,set(range(n)))
 def allowed(t,root):
    rem=[e for e in range(n) if R[e]&I]
    good=(I==6)
    while rem:
        start=rem[0]
        edges={start};verts=set(E[start])
        while True:
            old=len(verts)
            for e in rem:
                if verts.intersection(E[e]):verts.update(E[e]);edges.add(e)
            for u,v in t:
                if u in verts or v in verts:verts.update((u,v))
            if old==len(verts):break
        rem=[e for e in rem if e not in edges]
        if root not in verts:
            # Swapping all marked edges in this component is an ordinary switch.
            RR=[l^I if j in edges else l for j,l in enumerate(R)]
            if not all(any(m==h and not l&c for l,m in zip(L,RR)) for h in [1,2,4] for c in [1,2,4] if (h,c)!=(1,4)):
                return False
            if len({R[e] for e in edges if not L[e]&1})==2:good=True
        else:
            # Cut the root link, traverse its opened component starting at one terminal.
            links=[(j,*E[j]) for j in edges]+[(-1,u,v) for u,v in t if root not in (u,v) and u in verts]
            pos=root
            word=[]
            while links:
                step=next(a for a in links if pos in a[1:])
                links.remove(step)
                j,u,v=step
                pos=u^v^pos
                if j!=-1 and not L[j]&1:word.append(r[j])
            if len(word)>=3 and word[0]==word[2]!=word[1]:good=True
    return good
 flags=[]
 for I in (3,5,6):
    @lru_cache(None)
    def ok(flips,root):
        occ2=[q^I if flips>>v&1 else q for v,q in enumerate(occ)]
        masks=[occ2[p]|occ2[q] for p,q in E]
        for pp in pal:
            if pp[root]==4:continue
            if fill(tuple(l&~pp[s] for l,s in zip(L,masks))):return True
        return False
    active=sum(1<<i for i,t in enumerate(occ) if (t&I).bit_count()==1)
    for match in pairs(active):
        T=[tuple(i for i in range(len(V)) if (e>>i)&1) for e in match]
        failed=[0]
        for e in match:failed+=[h|e for h in failed]
        good=[h for h in failed if ok(h,1)]
        blocked=[]
        if not good:blocked.append(-1)
        if I&1:
            for e,(p,q) in zip(match,T):
                if all(h&e for h in good) and all(not (h&e) or not ok(h,I^1) for h in failed):
                    blocked.append(p)
        if any(allowed(T,b) for b in blocked):break
    else:return I
 return None
if __name__=='__main__':
    d={key(*c):c for c in cases()}
    print(len(d))
    while d:
        found=Counter();old=len(d)
        nd={}
        for k,c in d.items():
            x=run(*c,d)
            found[x]+=1
            if x==None:nd[k]=c
        d=nd
        print(found)
        if len(d)==old:break
    print('rem',len(d));print(Counter(tuple(c[1][:3]) for c in d.values()))
