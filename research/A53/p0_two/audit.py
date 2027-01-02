"""Optional direct two-round CNF from edges.csv, with no starting symmetry fixed."""
import csv
import itertools as it
from pathlib import Path
import sys


def encode(table):
    rows, edges, blocks, cnf = (1,2,3), {}, {}, []
    fresh = it.count(1)
    for r in table:
        e = int(r["u"]), int(r["v"])
        assert e[0] < e[1] and e not in edges
        edges[e] = r["L_X"]
    X = {e for e in edges if edges[e]}
    U = {e for e in X if set(edges[e]) == set("xyz")}
    assert set(edges)-X == {(34,64)}
    assert (len(edges),len(X),len(U)) == (135,134,80)
    vertices = sorted({a for e in edges for a in e})
    assert vertices == list(range(90))
    def one(name, keys):
        d = {k:next(fresh) for k in keys}
        blocks[name] = d
        cnf.append(list(d.values()))
        cnf.extend([-a,-b] for a,b in it.combinations(d.values(),2))
        return d
    def bind(g, a, b):
        cnf.extend([[-g,-a,b], [-g,a,-b]])
    for t,domain in enumerate((edges,U,U,X)):
        for e in sorted(domain):
            one((t,e), rows if t<3 else edges[e])
        for v in vertices:
            for e,f in it.combinations(sorted(e for e in domain if v in e),2):
                left,right = blocks[t,e],blocks[t,f]
                for a in left:
                    if a in right:
                        cnf.append([-left[a],-right[a]])
    for t in (1,2):
        choices = one(("fixed",t),rows)
        for i,g in choices.items():
            for e in sorted(U):
                bind(g,blocks[t-1,e][i],blocks[t,e][i])
    perm = one("bijection", it.permutations("xyz"))
    for p,g in perm.items():
        for e in sorted(U):
            for i,c in enumerate(p,1):
                bind(g,blocks[2,e][i],blocks[3,e][c])
    return next(fresh)-1,cnf


if __name__ == "__main__":
    with open("edges.csv",encoding="ascii",newline="") as f:
        n,clauses = encode(csv.DictReader(f))
    result = [f"p cnf {n} {len(clauses)}"]
    result += [" ".join(map(str,c))+" 0" for c in clauses]
    data = ("\n".join(result)+"\n").encode("ascii")
    if "--compare" in sys.argv:
        assert data == Path("two.cnf").read_bytes()
        print("Exact match with archived input")
    else:
        Path("two.cnf").write_bytes(data)
    print(result[0])
