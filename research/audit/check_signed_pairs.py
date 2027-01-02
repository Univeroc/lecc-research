"""Signed same-color matrices, using the order of edge indices at each vertex.

Python 3.10+, standard library. No input from the list-instance search.
Run with --catalogue for the optional small cubic files in ../R4.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import argparse

G8=[tuple(map(int,p)) for p in "01 02 03 12 14 25 36 37 46 47 56 57".split()]
N10=[tuple(map(int,p)) for p in "01 02 03 12 14 25 34 36 47 58 59 68 69 78 79".split()]
FACES="102 207 324 824 548 568 163 016 213 537 435 637 605 507 678 728".split()
G16=[(i,j) for i,j in combinations(range(16),2) if len(set(FACES[i])&set(FACES[j]))==2]
K4reg=[(0,1),(0,6),(0,9),(0,11),(1,7),(1,10),(1,11),(2,3),
       (2,6),(2,7),(2,11),(3,4),(3,5),(3,11),(4,5),(4,7),(4,8),
       (5,9),(5,10),(6,8),(6,9),(7,10),(8,9),(8,10)]

def require(test,msg):
    if not test:
        raise ArithmeticError(msg)

def stars(E):
    n=max(max(a) for a in E)+1
    require(all(0<=a<b for a,b in E),"order or loops")
    S=[[j for j,e in enumerate(E) if i in e] for i in range(n)]
    require(len({len(row) for row in S})==1 and len(S[0])>=3,"not regular")
    reach={0}
    for _ in range(n):
        reach.update(y for x in list(reach) for e in S[x] for y in E[e])
    require(len(reach)==n,"not connected")
    return S

def colorings(E,S):
    # Give the first star the identity permutation to count each
    # factorization once. Parallel edges have different positions.
    n=len(S)
    k=len(S[0])
    m=len(E)
    allbits=(1<<k)-1
    used=[0]*n
    color=[-1]*m
    result=[]
    def search(r):
        if not r:
            inv=sum(color[i]>color[j] for row in S for i,j in combinations(row,2))
            result.append(((-1)**inv,tuple(color)))
            return
        best=-1
        size=k+1
        choice=0
        for i,(a,b) in enumerate(E):
            if color[i]>=0:continue
            rem=allbits & ~(used[a]|used[b])
            if not rem:return
            if rem.bit_count()<size:
                best=i
                size=rem.bit_count()
                choice=rem
                if size==1:break
        a,b=E[best]
        while choice:
            bit=choice&-choice
            choice-=bit
            used[a]|=bit
            used[b]|=bit
            color[best]=bit.bit_length()-1
            search(r-1)
            used[a]^=bit
            used[b]^=bit
            color[best]=-1
    for x,i in enumerate(S[0]):
        a,b=E[i]
        color[i]=x
        used[a]|=1<<x
        used[b]|=1<<x
    search(m-k)
    return result

def by_matchings(E,S):
    # A second enumeration: first list all perfect matchings.
    # Fix labels by the order at vertex 0, independently compute each
    # matching sign from crossings, compare up to one common sign.
    n=len(S)
    matching=[[] for _ in S[0]]
    def rec(verts,P):
        if not verts:
            flips=sum(a<c<b<d or c<a<d<b for (a,b),(c,d)
                      in combinations([E[i] for i in P],2))
            matching[S[0].index(P[0])].append((frozenset(P),(-1)**flips))
            return
        x=min(verts)
        for e in S[x]:
            v,w=E[e]
            if v in verts and w in verts:rec(verts-{v,w},P+[e])
    rec(set(range(n)),[])
    def factor(rows,used,sign):
        if len(rows)==len(S[0]):
            r=tuple(next(i for i,row in enumerate(rows) if j in row)
                    for j in range(len(E)))
            yield (sign,r)
            return
        for P,s in matching[len(rows)]:
            if used.isdisjoint(P):
                yield from factor(rows+[P],used|P,s*sign)
    return list(factor([],set(),1))

def pairs(m,ss):
    return [[sum(w for w,row in ss if row[a]==row[b]) for b in range(m)]
            for a in range(m)]

def pivots(A,p=1009):
    # p=0 for exact rationals. A determinant modulo p gives a lower bound.
    D={}
    rows=[]
    det=1
    for ii,r in enumerate(A):
        row=r[:] if p else list(map(Fraction,r))
        for i in range(len(row)):
            a=row[i]%p if p else row[i]
            if not a:continue
            if i not in D:
                if p:
                    h=pow(a,-1,p)
                    D[i]=[h*x%p for x in row]
                    det=det*a%p
                else:
                    D[i]=[x/a for x in row]
                    det*=a
                rows.append(ii)
                break
            row=[x-a*y for x,y in zip(row,D[i])]
    return rows,list(D),det

def incidence(E,S):
    return [[int(i in e) for e in E] for i in range(len(S))]

def demo(name,E):
    S=stars(E)
    F=colorings(E,S)
    R=by_matchings(E,S)
    require(len(F)==len(R)==len(dict((row,w) for w,row in R)),name)
    signs=dict((row,w) for w,row in R)
    require(len({w*signs[r] for w,r in F})==1,name)
    C=sum(w for w,r in F)
    N=pairs(len(E),F)
    require(C==0 and any(any(r) for r in N),name)
    require(all(sum(row[e] for e in st)==0 for st in S for row in N),name)
    bound=len(E)-len(pivots(incidence(E,S),0)[0])
    rows,cols,det=pivots(N)
    r=len(pivots(N,0)[0])
    require(len(rows)==r<=bound and det!=0,name)
    print(name,'n',len(S),'k',len(S[0]),'positive',sum(s>0 for s,r in F),
          'negative',sum(s<0 for s,r in F),'rank',r,'bound',bound)
    print('  rows',rows,'columns',cols,'determinant mod 1009',det)
    require((r==bound)==(name!='N10'),name)
    return N

def read6(line):
    s=line.strip()
    n=ord(s[0])-63
    require(3<n<63 and len(s)==1+(n*(n-1)//2+5)//6,'encoding')
    bits=''.join(format(ord(a)-63,'06b')for a in s[1:])
    return sorted((i,j) for (j,i),t in zip(((j,i)for j in range(n)for i in range(j)),bits)if t=='1')

def catalogue():
    # This is a check of the supplied files, not of catalogue completeness.
    for n in range(4,17,2):
        counter=Counter()
        with (Path(__file__).resolve().parent.parent/'R4'/('cubic%d.g6'%n)).open() as fp:
            for line in fp:
                E=read6(line)
                S=stars(E)
                require(len(S)==n and len(S[0])==3,'catalogue')
                ss=colorings(E,S)
                if not ss:counter['no ordinary']+=1
                elif sum(s for s,r in ss):counter['C nonzero']+=1
                elif len(pivots(incidence(E,S))[0])<n:counter['bip C zero']+=1
                else:
                    N=pairs(len(E),ss)
                    if len(pivots(N)[0])==len(E)-n:counter['max mod 1009']+=1
                    else:counter['not certified by this test']+=1
        print('catalogue',n,sum(counter.values()),dict(counter))

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--catalogue',action='store_true')
    args=parser.parse_args()
    for name,E in [('G8',G8),('G16',G16),('Q12',K4reg),('N10',N10)]:
        demo(name,E)
    if args.catalogue:catalogue()
    print('OK')
