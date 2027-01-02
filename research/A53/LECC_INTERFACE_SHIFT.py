"""Static LECC. Self-check of the new shift and local replacement statements.
Python 3.10+, no packages. Positions and edge numbers start at zero."""
from itertools import combinations, product, permutations
from collections import Counter

if not __debug__:
    raise RuntimeError("Use ordinary Python without -O")
Q={1,2,3,4}

def graph():
    E=[]
    def s(b,i):
        return 3*int(b%4==0 and i==0)
    for b in range(4):
        for j in range(6):
            E.append((6*b+j,6*b+(j+1)%6,3-j%3-(j+1)%3,b+1))
    for b in range(4):
        for i in range(3):
            E.append((6*b+i+s(b,i),6*((b+1)%4)+i+3-s(b+1,i),i,1+(b-1)%4))
    assert len({tuple(sorted(e[:2])) for e in E})==36
    assert all(x!=y for x,y,_,_ in E)
    return E

E=graph()
V=set(range(24))
I=set(range(36))
ends=[{x,y} for x,y,r,m in E]
at=[{j for j in I if x in ends[j]} for x in V]
assert all(len(A)==3 and {E[j][2] for j in A}=={0,1,2} for A in at)

def uncovered(M):
    U=V-set().union(*(ends[i] for i in M))
    assert len(U)==24-2*len(M)
    return U

def extra(M,a):
    U=uncovered(M)
    return {i for i in I if E[i][3]!=a and ends[i]<=U}

def assignment(M,a,b,w):
    # Fix a on M and forbid a everywhere else. Prescribe all three cut edges.
    opts=[(Q-{e[3]}) & ({a} if i in M else Q-{a}) for i,e in enumerate(E)]
    for i,c in enumerate(w):
        opts[24+3*((b+2)%4)+i] &= {c}
    used=[set() for _ in V]
    C=[0]*36
    def fill(todo):
        if not todo:
            return tuple(C)
        def avail(i):
            x,y=E[i][:2]
            return opts[i]-used[x]-used[y]
        k=min(todo,key=lambda i:(len(avail(i)),i))
        u,v=E[k][:2]
        for c in sorted(avail(k)):
            C[k]=c
            used[u].add(c)
            used[v].add(c)
            got=fill(todo-{k})
            used[u].remove(c)
            used[v].remove(c)
            if got:
                return got
    ans=fill(I)
    assert ans is not None
    verify(ans,M,a)
    assert tuple(ans[24+3*((b+2)%4)+i] for i in range(3))==w
    return ans

def verify(ans,M,a):
    assert len(ans)==36 and all(ans[i] in Q-{E[i][3]} for i in I)
    assert all(len({ans[i] for i in A})==3 for A in at)
    assert {i for i in I if ans[i]==a}==M

def capacity(M,a,exact=False,restrict=None):
    U=uncovered(M)
    R=(I-M) if restrict is None else restrict
    assert not R&M
    C={i:1+int(E[i][3]==a or (not exact and ends[i]<=U)) for i in R}
    P=[p for A in at for p in combinations(sorted(A&R),2)]
    assert len(P)==len(set(P))
    owner={}
    def line(pair,seen):
        for j in pair:
            for k in range(C[j]):
                key=j,k
                if key not in seen:
                    seen.add(key)
                    if key not in owner or line(owner[key],seen):
                        owner[key]=pair
                        return True
        return False
    for p in P:
        line(p,set())
    count=sum(C.values())
    if restrict is None:
        assert 2*(count-len(P))==18-3*len(U)+(0 if exact else 2*len(extra(M,a)))
    return count,len(P),len(P)-len(owner)

def shifts():
    hist=Counter()
    exact=Counter()
    count=0
    for r,a in product(range(3),range(1,5)):
        b=a%4
        F={i for i in I if E[i][2]==r and E[i][3]!=a}
        assert len(F)==9 and not extra(F,a)
        z=24+3*b+r
        assert E[z][3]==a
        H=sorted(i for i in F if i<24 and i//6 in (b,(b+1)%4))
        assert len(H)==4
        w=[1+a%4,1+(a-2)%4]
        w.insert(r,a)
        w=tuple(w)
        for h in H:
            d,=[i for i in I if ends[i]&ends[z] and ends[i]&ends[h]]
            M=(F-{h})|{d}
            assert len(M)==9 and E[d][3]!=a
            A=extra(M,a)
            assert len(A)<=1
            assert all(not ends[i]&set(range(6*((b+2)%4),6*((b+2)%4)+6)) for i in A)
            c,p,_=capacity(F-{h},a)
            t,q,f=capacity(M,a)
            l,u,g=capacity(M,a,True)
            assert l==u
            hist[c-p,t-q,len(A),f]+=1
            exact[g]+=1
            for T in (M,M|A) if A else (M,):
                assignment(T,a,b,w)
                count+=1
            if (r,a,h)==(0,1,10):
                assert (d,A)==(11,{25})
                verify(tuple(map(int,"343232413431212414212313122322144144")),M,a)
                verify(tuple(map(int,"234234413431212414213213112322134142")),M|A,a)
            if (r,a,h)==(1,1,14):
                assert d==15 and not A
                S=(I-M)-{6,7,16,27,28,29}
                assert capacity(M,a,restrict=S)==(27,28,1)
                verify(tuple(map(int,"243423341341242141231321212422413414")),M,a)
    print("release B, shift B, extras, local deficit:",sorted(hist.items()))
    print("exact shift local deficit:",sorted(exact.items()))
    print("fixed seam, exact classes:",count)

def transfer(lists):
    D={c:{c} for c in lists[0]}
    for L in lists[1:]:
        D={c:{x for x in L if prev-{x}} for c,prev in D.items()}
    return D

def can_ring(boundary,T):
    L=[T-{boundary[i-1],boundary[i]} for i in range(len(boundary))]
    return any(S-{x} for x,S in transfer(L).items())

def checks():
    assert transfer([{1,2},{2,3}])=={1:{2,3},2:{3}}
    assert transfer([{1,2},{2,3},{1,2}])=={1:{1,2},2:{1,2}}
    n=0
    # Left templates. 1,2,3,4 are p,q,mu,lambda.
    rows=[
        ("124","2313",0),("142","2313",0),("134","3212",-1),
        ("314","123",None),("341","2123",0)]
    for k in (3,4,5,6,17,38):
        for text,arms,sw in rows:
            cross=[3]*k
            if sw is not None:
                cross[sw]=4
            outer=tuple(map(int,text))+tuple(cross)
            assert can_ring(outer,{1,2,3})
            given=tuple(map(int,arms))
            for i in range(len(given)):
                assert given[i] not in {outer[i-1],outer[i]}
                if i:assert given[i]!=given[i-1]
            if sw==0:
                assert given[3]==3 and given[0]!=3
            elif sw==-1:
                assert given[0]==3 and given[3]!=3
            else:
                assert given[2]==3 and given[0]!=3
        # Right. Internal ring colours 1,2,4. Colour 3 is free here.
        for triple in permutations((1,2,3)):
            for j in range(-1,k):
                bridge=tuple(4 if i==j else 3 for i in range(k))
                assert can_ring(triple+bridge,{1,2,4})
                n+=1
    print("left templates: 5, right samples:",n)
    # The actual two six-cycles of the ATG example for a=1, up to rotation.
    # lambda=2, mu=3. Left outside misses 4. Right outside misses 2.
    pairs=0
    for L,R in product(permutations([1,2,3]),permutations([1,3,4])):
        for pi in permutations(range(3)):
            def ok(j):
                cross=tuple(2 if i==j else 3 for i in range(3))
                return (can_ring(L+cross,{1,3,4}) and
                        can_ring(R+tuple(cross[i] for i in pi),{1,2,4}))
            assert any(ok(j) for j in (-1,0,2))
            pairs+=1
    print("two C6, boundary and bridge permutation tests:",pairs)

if __name__=="__main__":
    shifts()
    checks()
    print("PASS")
