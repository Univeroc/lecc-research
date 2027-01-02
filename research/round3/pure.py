from check import *
def pure(E,c,B):
    m=len(E)
    for d in comb(range(m),2):
        row=[((1<<i)|(1<<j),a) for i,j in comb(range(m),2) if (a:=c(d,(i,j)))]
        B=[s for s in B if not sum(a for t,a in row if t&s==t)]
    return sorted(B)
def seed():
    txt=Path(__file__).with_name("ListEdgeColoringSpec.lean").read_text(encoding="utf8")
    for name,n,es,cs in re.findall(r'def (G\w+) : CubicGraphSpec :=\s*\{ n := (\d+)\s*edges := (\[.*?\]) \}\s*def \w+_col3 : List Nat := (\[.*?\])',txt):
        e=ast.literal_eval(es); cols=ast.literal_eval(cs); n=int(n)
        assert len(set(e))==len(e)==len(cols)==3*n//2 and all(0<=i<j<n for i,j in e)
        assert all({cols[i] for i,x in enumerate(e) if v in x}=={0,1,2} for v in range(n))
        yield name,n,e
def covers(B,m):
    def rec(r,C):
        if not any(r):return 1
        i=next(i for i,x in enumerate(r) if x)
        ans=0
        for s in C:
            if not s>>i&1:continue
            a=[x-((s>>j)&1) for j,x in enumerate(r)]
            allowed=sum(1<<j for j,x in enumerate(a) if x)
            ans+=rec(a,[t for t in C if s&t and t&allowed==t and (t>=s or not t>>i&1)])
        return ans
    return rec([3]*m,B)
def run(name,n,e):
    c=engine(e,n)
    assert c()==0
    B=first(e,c)
    H=pure(e,c,B)
    print(name,len(B),len(H),covers(H,len(e)),flush=True)
    if n==14:print(H,flush=True)
    return H
if __name__=='__main__':
    run('G14',14,E)
    for name,n,e in seed():run(name,n,e)
