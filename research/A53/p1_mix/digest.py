"""Check that the logged runs cover every generated ID, and summarize counts."""
import json,sys
from pathlib import Path
from cases import connected,rand
from family import solutions,P
def rows(name):
    return [json.loads(x) for x in open(name)]
def read(n):
    R=[]
    for l in open(f'n{n}.in'):
        a,*v=map(int,l.split())
        assert a==n and len(v)==3*(n-1)
        E=list(zip(v[::2],v[1::2]))
        assert (0,2) not in E and connected(n,E)
        assert all(0<=i<j<n for i,j in E)
        assert all(sum(i in e for e in E)==(2 if i<3 else 3) for i in range(n))
        T=next(solutions(E,[P]*len(E),n,enumerate(P)))
        R.append(E)
    return R
def summary(name,r,expected):
    assert [z[0] for z in r]==list(range(expected))
    left=[z[0] for z in r if z[2] is not None]
    print(name,len(r),sum(z[1][0]==0 for z in r),[sum(x) for x in zip(*(z[1] for z in r))],left)
    return left
if __name__=='__main__':
    for n in (5,7,9,11):
        G=read(n)
        print('size',n,len(G),'simple',sum(len(set(e))==len(e) for e in G))
        if n<11:
            left=summary('peel',rows(f'p{n}.out'),len(G))
            if n==9:
                assert left==[7,32,108,156,261]
                assert open('hard9.in').read().splitlines()==[open('n9.in').read().splitlines()[i] for i in left]
                assert not summary('improve',rows('hard9.out'),len(left))
            else:assert not left
        else:
            assert not summary('four',sorted(sum((rows(f'seq{i}.out') for i in range(3)),[])),len(G))
    for n in (11,13):
        print('sample',n,rows(f'near{n}.out')[-1][1][:4])
    if 'large' in sys.argv:
        r=sorted(rows('large0.out')+rows('large1.out'))
        for (i,st,w,t,ends),E in zip(r,rand(13,144,246802),strict=True):
            assert list(zip(ends[::2],ends[1::2]))==list(E)
            assert w in (None,'timeout')
        print('closed',144-len(summary('thirteen',r,144)))
