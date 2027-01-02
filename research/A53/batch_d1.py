"""Generate all simple cubic 3-edge-connected Class-1 rooted cases at n=8,10."""
import argparse
import json
from pathlib import Path
import networkx as nx
from search_d1 import run

def parts(n,lo=4):
    if not n:
        yield ()
    for k in range(lo,n+1,2):
        for rest in parts(n-k,k):
            yield (k,)+rest

def graphs(n):
    reps=[]
    for sizes in parts(n):
        F=set()
        a=0
        for k in sizes:
            F.update((i,i+1) for i in range(a,a+k-1))
            F.add((a,a+k-1))
            a+=k
        def complete(left):
            if not left:
                yield ()
                return
            u=min(left)
            for v in sorted(left-{u}):
                if (u,v) not in F:
                    for tail in complete(left-{u,v}):
                        yield ((u,v),)+tail
        for M in complete(set(range(n))):
            H=nx.Graph(sorted(F)+list(M))
            if not nx.is_connected(H) or any(nx.is_isomorphic(H,G) for G in reps): continue
            reps.append(H)
            if nx.edge_connectivity(H)==3:
                yield H

def tasks(n):
    for g,H in enumerate(graphs(n)):
        E=sorted(tuple(sorted(e)) for e in H.edges())
        roots=[]
        for i,(u,v) in enumerate(E):
            X=H.copy()
            X.remove_edge(u,v)
            if any(nx.is_isomorphic(X,Y) for Y in roots): continue
            roots.append(X)
            for case in ("L","X"):
                yield dict(n=n,g=g,E=E,root=i,case=case)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("n",type=int,choices=(8,10))
    p.add_argument("--part",type=int,default=0)
    p.add_argument("--parts",type=int,default=1)
    p.add_argument("--count",action="store_true")
    p.add_argument("--cap",type=int,default=0)
    p.add_argument("--dir",default="d1_runs")
    a=p.parse_args()
    assert 0<=a.part<a.parts
    cases=list(tasks(a.n))
    print("n",a.n,"graphs",len({t["g"] for t in cases}),"rooted",len(cases)//2,"tasks",len(cases),flush=True)
    if a.count: return
    folder=Path(a.dir)/str(a.n)
    folder.mkdir(parents=True,exist_ok=True)
    for i,z in enumerate(cases):
        if i%a.parts!=a.part:continue
        base=folder/f"task_{i:04}"
        out=base.with_suffix(".result")
        if out.exists():
            old=json.loads(out.read_text(encoding="utf-8"))
            # JSON turns edge tuples into lists. Normalize the regenerated
            # task before comparing so completed UNSAT jobs can be resumed.
            expected=json.loads(json.dumps(z))
            if old["input"]!=expected: raise ValueError("stale results: choose another --dir")
            if old["result"]["status"]=="UNSAT":continue
            if old["result"]["status"]!="UNKNOWN":
                print(old,flush=True)
                return
        graphfile=base.with_suffix(".json")
        graphfile.write_text(json.dumps(z["E"]),encoding="utf-8")
        r=run(str(graphfile),z["root"],z["case"],a.cap)
        result=dict(input=z,result=r)
        tmp=base.with_suffix(".tmp")
        tmp.write_text(json.dumps(result),encoding="utf-8")
        tmp.replace(out)
        print(i,r,flush=True)
        if r["status"] in ("SAT","EMPTY_INTERIOR"):return
if __name__=="__main__":main()
