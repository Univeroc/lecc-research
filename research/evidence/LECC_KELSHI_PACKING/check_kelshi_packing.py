"""Local algebra and cut checks for LECC_KELSHI_PACKING.md, Python 3.10+.
These checks do not verify the external snark theorem, the global reduction
or list-edge-colourability of any open class.
"""
from itertools import product, combinations
from collections import Counter
from functools import reduce
from operator import xor

C=(1,2,3)
bits=(0,1)
def sigma(xs):
    return reduce(xor,xs,0)

def verify_signal():
    # B,C are over-approximated by parity. P,Q are over-approximated by
    # equality of the two nonzero XORs. The two direct links carry m,n.
    # u,v are the colours on Pz and Qz respectively.
    possible=set()
    for ab,cd in product(product(C,repeat=3),repeat=2):
        r,s=sigma(ab),sigma(cd)
        if not r or not s:continue
        for m,n in product(C,repeat=2):
            u=r^m^n;v=s^m^n
            if not u or not v or u==v:continue
            a=u^v
            assert r!=s and a==r^s
            for b,c in product(C,repeat=2):
                if b^c!=r:continue
                for d,e in product(C,repeat=2):
                    if d^e!=s:continue
                    possible.add((a,b,c,d,e))
    intended={(a,b,c,d,e) for a,b,c,d,e in product(C,repeat=5)
              if b!=c and d!=e and (b^c)!=(d^e) and a==b^c^d^e}
    assert possible==intended
    # Sufficiency with the specific restricted patterns provided in section 4.
    for a,b,c,d,e in intended:
        r=b^c;s=d^e
        assert len({r,s,a})==3
        assert sigma((a,a,r,b,c))==sigma((a,a,s,d,e))==0
        assert sigma((a,a,r))==sigma((r,a,a))==r
        assert sigma((a,a,s))==sigma((s,a,a))==s
    print('middle connector states',len(possible))

def verify_ports():
    # Use a Petersen graph as a small algebra fixture only. Its girth is 5,
    # so the distance and cut statements in the manuscript are not tested on it.
    ring=lambda i,j:(i%5,j%5)
    E=[ring(i,i+1) for i in range(5)]
    E+=[(5+i,5+(i+2)%5) for i in range(5)]
    E+=[(i,5+i) for i in range(5)]
    a,b,c,d=0,5,7,9
    def states(deleted,order):
        X=set(deleted)
        adj=[e for e in E if not X.issuperset(e)]
        assert set(order)=={e for e in adj if len(set(e)&X)==1}
        used=[set() for _ in range(10)];val={};out=set()
        def dfs():
            if len(val)==len(adj):
                out.add(tuple(val[e] for e in order))
                return
            def avail(e):
                return set(C).difference(*(used[x] for x in e if x not in X))
            q=min((e for e in adj if e not in val),key=lambda e:len(avail(e)))
            for color in avail(q):
                val[q]=color
                for x in q:
                    if x not in X:used[x].add(color)
                dfs()
                for x in q:
                    if x not in X:used[x].remove(color)
                del val[q]
        dfs()
        return out
    assert not states([],[])
    E4=states([a,b],[(0,1),(4,0),(8,5),(5,7)])
    B5=states([a,b,c],[(0,1),(4,0),(8,5),(7,9),(2,7)])
    F6=states([a,d],[(0,1),(4,0),(0,5),(7,9),(9,6),(4,9)])
    # Girth five may identify terminal vertices in this small fixture.
    assert E4=={(x,x,y,y) for x,y in product(C,repeat=2)}
    assert all((h,h,r,s,t) in B5 for h,r,s,t in product(C,repeat=4)
               if len({r,s,t})==3)
    assert all(sigma(q[:3])==sigma(q[3:])!=0 for q in F6)
    assert any(all((h,h,r,h,*pair(r,h)) in F6 for r,h in product(C,repeat=2)
                   if r!=h) for pair in (lambda r,h:(h,r),lambda r,h:(r,h)))
    print('Petersen fixture: 4/5/6-port relations',len(E4),len(B5),len(F6))

def verify_cut():
    # Block order A,B,P,Q,C,D,z. The last three entries represent ordinary
    # simple links to z. All other links count their full multiplicity.
    links=[(0,1,2),(1,2,3),(2,3,2),(3,4,3),(4,5,2),
           (0,6,1),(2,6,1),(3,6,1)]
    def cost(x,drop=False):
        return sum(k for a,b,k in links if x[a]!=x[b] and not (drop and a==0))
    stats=Counter()
    for x in product(bits,repeat=7):
        v=cost(x);a,b,p,q,c,d,z=x
        changes=sum(x[j]!=x[j+1] for j in range(5))
        if v<=4:
            if a==d:
                assert changes==0
                assert v==(0 if a==z else 3)
            else:
                assert changes==1 and v>=2
            stats[v]+=1
    # A splits with internal cost two and 3 ports per side. The first
    # three ports go to the old copies, the last three go to B,B,z.
    # If all are fixed by the old-external side, the only cost-two
    # separation would restore a three-edge cut in the original snark.
    exceptions=violations=0
    for y in product(bits,repeat=6):
        b,p,q,c,d,z=y
        rem=cost((0,)+y,True)
        # External signs of the three old endpoints of A and three of D.
        # Each old sign differing from the common other-edge sign costs
        # two at the other incident edges.
        for old in product(bits,repeat=6):
            if rem+2*sum(old)>2:continue
            for ports in product(bits,repeat=6):
                if sum(ports)!=3:continue
                total=2+rem+2*sum(old)+sum(t!=d for t in old[3:])
                total+=sum(x!=y for x,y in zip(ports,old[:3]+(b,b,z)))
                if total>4:continue
                exceptions+=1
                if not (ports[:3]==(0,0,0) and ports[3:]==(1,1,1)):
                    violations+=1
                assert (b,p,q,c,d,z)==(1,1,1,1,0,1)
    assert exceptions==1 and violations==0
    print('intact block patterns with cost <=4',dict(sorted(stats.items())))
    print('exceptional cuts before/after restoring the path',exceptions,violations)
    # Check the rounding inequality on all abstract split sizes p,r.
    # If r+p<=4 the side is a forest on at most two vertices, so p<=2.
    for size in (5,6):
        for p in range(size//2+1):
            for r in range(2,5):
                if r<p:assert (size,p,r)==(6,3,2)
    # In P,Q with a putative 3:3 split, the two deleted vertices can be
    # restored with at most two extra cut edges.
    for left in combinations(range(6),3):
        j=sum(t<3 for t in left)
        assert 2+2*min(j,3-j)<=4

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    verify_ports()
    verify_signal()
    verify_cut()
