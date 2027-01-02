"""Count all ordinary/list solutions of the *fixed* 24-vertex closed instance.
No third-party dependencies. Input is shared with ENUMERATION/CLOSED.md.
Run: python -B audit/count_closed_solutions.py
"""
import csv
from collections import Counter
from itertools import product
from pathlib import Path

if not __debug__:
    raise SystemExit("Keep assertions enabled.")
root = Path(__file__).resolve().parents[1]
with (root / 'ENUMERATION' / 'SUSPECT_DATA.csv').open(encoding='utf-8-sig') as f:
    data = [tuple(map(int,row)) for row in list(csv.reader(f))[1:]]
assert len(data)==36 and all(row[0]==i+1 for i,row in enumerate(data))
Q={1,2,3,4}
inc = {v:[] for v in range(1,25)}
for i,u,v,a,_,_ in data:
    inc[u].append(i-1)
    inc[v].append(i-1)
assert all(len(row)==3 for row in inc.values())
assert all(len({data[e][3] for e in inc[v]})==3 for v in range(19,25))

def blocks(actual):
    for a in sorted(Q):
        ix=[i-1 for i,u,v,w,_,_ in data if w==a]
        palette=Q-{a} if actual else {1,2,3}
        m=len(ix)//2
        assert m==(6 if a==4 else 4)
        for j in range(m):
            x,y=data[ix[2*j]][1:3]
            assert x<=18<y
            assert data[ix[2*j+1]][1:3]==(x,data[ix[(2*j+2)%(2*m)]][1])
        choices=[]
        for word in product(palette,repeat=m):
            if any(word[j]==word[j-1] for j in range(m)): continue
            part={}
            for j in range(m):
                s,=palette-{word[j-1],word[j]}
                part[ix[2*j]]=s
                part[ix[2*j+1]]=word[j]
            choices.append(part)
        assert len(choices)==2**m+2
        yield choices

def all_solutions(actual):
    for chunks in product(*blocks(actual)):
        z={**chunks[0],**chunks[1],**chunks[2],**chunks[3]}
        if any(len({z[e] for e in inc[v]})!=3 for v in range(19,25)): continue
        assert len(z)==36 and all(len({z[e] for e in es})==3 for es in inc.values())
        if actual: assert all(z[e]!=data[e][3] for e in z)
        yield tuple(sum(1<<e for e in z if z[e]==c) for c in sorted(Q))

ordinary=list(all_solutions(False))
rows={r for t in ordinary for r in t[:3]}
sol=list(all_solutions(True))
assert len(ordinary)==6*91 and len(rows)==106
assert len(sol)==len(set(sol))
print('ordinary (labelled)',len(ordinary),'distinct rows',len(rows))
print('distinct list solutions',len(sol))
total=bad=full_bad=0
for a in sorted(Q):
    use={t[a-1] for t in sol}
    allowed=sum(1<<e for e,row in enumerate(data) if row[3]!=a)
    failures=set()
    cnt=Counter()
    for r in rows:
        F=r&allowed
        # A kept set P extends iff contained in one projected colour class.
        covered=set()
        for mask in {s&F for s in use}:
            sub=mask
            while True:
                covered.add(sub)
                if not sub: break
                sub=(sub-1)&mask
        full_bad+=int(F not in covered)
        n=2**F.bit_count()
        cnt[n-len(covered)]+=1
        total+=n
        bad+=n-len(covered)
        if n!=len(covered):
            p=F
            while p:
                if p not in covered:
                    failures.add(frozenset(j+1 for j in range(36) if p&(1<<j)))
                p=(p-1)&F
    minimal=sorted(sorted(p) for p in failures if not any(q<p for q in failures))
    print('colour',a,'number of distinct classes',len(use),'failed subsets per row',dict(sorted(cnt.items())),'minimal',minimal)
    if a==4:
        assert minimal==[[2,6,10,14,18,22],[3,8,10,18],[5,8,10,18]]
    else:
        assert not failures
print('full initial extensions',4*len(rows)-full_bad,'/',4*len(rows))
print('all extensions',total-bad,'/',total)
assert (total,bad,full_bad)==(262144,13,2)
