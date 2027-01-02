"""Python 3.10+.  Independent local checks for §§3 and 11.3.  No LECC oracle."""
from collections import Counter
from itertools import product, permutations

def partitions(size, prefix=(), last=-1):
    if len(prefix)==size:
        yield prefix
    else:
        for c in range(last+2):
            yield from partitions(size, prefix+(c,), max(last,c))

def canonical(word):
    labels={}
    return tuple(labels.setdefault(c,len(labels)) for c in word)

def port_relation():
    # x: outer path with stubs, y: inner path with stubs.
    # A spoke bundle has k-2 distinct colours.  The two complementary
    # colours on its two ends must be identical AS A SET of size two.
    total=0
    counts=Counter()
    for vals in partitions(10):
        total+=1
        x,y=vals[:5], vals[5:]
        if any(a==b for row in (x,y) for a,b in zip(row,row[1:])):
            continue
        if any(set(x[i:i+2])!=set(y[j:j+2]) for j,i in enumerate((1,3,0,2))):
            continue
        ports=(x[0],x[4],y[0],y[4])
        counts[canonical(ports)]+=1
        assert x[0]==x[4] and y[0]==y[4], vals
    assert set(counts)=={(0,0,0,0),(0,0,1,1)}
    print("ten positions",total,"passing classes",dict(counts))

def templates():
    vertices=(1,2,3,4,6,7,8,9)
    edges=((1,2),(2,3),(3,4),(7,9),(9,6),(6,8),(1,6),(2,7),(3,8),(4,9))
    cases=(("0000","1011012222"), ("0011","1010102222"),
           ("0100","1*01012222"), ("0111","1*00102222"), ("0122","2*21201010"))
    for word,data in cases:
        seen={v:[] for v in vertices}
        for v,c in zip((1,4,7,8), word, strict=True):
            seen[v].append(c)
        for (a,b),c in zip(edges,data,strict=True):
            if c!='*':
                seen[a].append(c)
                seen[b].append(c)
            else:
                assert (a,b)==(2,3)
        for v in vertices:
            assert len(set(seen[v]))==len(seen[v])
            assert len(seen[v])==3-int('*' in data and v in (2,3))
        if '*' in data:
            assert set(seen[2])!=set(seen[3])
    assert {canonical(w) for w,d in cases}=={canonical((a,b,c,c)) for a,b,c in product(range(3),repeat=3)}
    print("templates",len(cases))

def check_half(k):
    # Rearranging p never changes r.  Hence simultaneous permutations of
    # positions let us hold r in sorted order and run all p permutations.
    colors=set(range(k))
    def rest(t):
        return sorted(colors-{t})
    cnt=0
    for alpha,gamma,beta,target in product(range(k),repeat=4):
        right=rest(beta)
        for w in permutations(rest(gamma)):
            cnt+=1
            left=list(w)
            flips=0
            for j,c in enumerate(right):
                if c not in left or left[j]==c:
                    continue
                i=left.index(c)
                assert left[i]!=right[i] and left[j]!=right[j]
                left[i],left[j]=left[j],left[i]
                flips+=1
            assert flips<=k-2
            assert sum(x!=y for x,y in zip(left,right))==int(beta!=gamma)
            a=alpha
            if len({a,gamma,beta,target})==4:
                assert a!=gamma and target!=gamma
                a=target
            old=[(a,gamma),(beta,)]+list(zip(left,right))
            new=[(target,target),(target,)]
            for pair in old[2:]:
                if pair==(target,target):
                    c=beta
                elif pair[0]==pair[1]:
                    c=pair[0]
                elif target==gamma:
                    c=beta
                else:
                    c=gamma
                new.append((c,c))
            assert sorted(x for x,y in new[2:])==rest(target)
            diff=[(x,y) for p,q in zip(old,new) for x,y in zip(p,q) if x!=y]
            assert len(diff)<=6 and len({a,gamma,beta,target})<=3
    print("seam half k",k,"cases",cnt)

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    port_relation()
    templates()
    for k in range(3,7):
        check_half(k)
