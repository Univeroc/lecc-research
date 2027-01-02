"""Optional search for witnesses lying inside the pointed disk supports."""
from ports_gadgets import *
p=Pole(6)
X=json.loads((base/'ports_disk_vectors.json').read_text())
ms={sum(1<<i for i,c in enumerate(x) if c) for x in X}
def minac(m):
    covered=0
    for u in ms:
        if u!=m and m&u==u:covered|=u
    return m&~covered
def gaps(graphs):
    cc={p.act(int(m),a):g[0]for m,g in graphs.items()for a in p.sym}
    tot={}
    for m in ms:
        if not minac(m):continue
        d=m
        for b in cc:
            if b&m==b:d&=~b
        if d:
            u,v=min((p.act(m,g),p.act(d,g)) for g in p.sym)
            tot[u]=v
    return tot
def main():
    graphs=json.loads((base/'ports_graphs.json').read_text())
    need=gaps(graphs)
    possible={}
    for m,d in need.items():
        for k in bits(d):
            for a in p.sym:
                i=a[k].bit_length()-1
                possible.setdefault(i,set()).add(p.act(m,a))
    perms=list(permutations(range(6)))
    seen=set()
    found={}
    for line in sys.stdin:
        if not line.strip():continue
        g=readgraph(line)
        r=rel(p,g)
        if r in seen or r.bit_count()>20 or not r:continue
        seen.add(r)
        if not any(r&u==r for i in bits(r) for u in possible.get(i,())):continue
        m,j=min((p.act(r,a),j) for j,a in enumerate(p.sym))
        if m in found:continue
        gc=[g[0],g[1],[g[2][i] for i in perms[j]]]
        assert rel(p,gc)==m
        found[m]=gc
        print('new',g[0],hex(m),m.bit_count(),flush=True)
    left=gaps({**graphs,**found})
    print('left',len(left),sorted((m.bit_count(),hex(m),hex(k))for m,k in left.items()))
    (base/'ports_extra.json').write_text(json.dumps(found))
if __name__=='__main__':main()
