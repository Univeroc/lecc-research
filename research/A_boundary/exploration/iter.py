from testH import *
@lru_cache(None)
def rotate(C,i):
    C1=C[i:]+C[:i]
    D,p=order(C1)
    src=[9*p[0][t[i]]+3*p[1][t[(i+1)%3]]+p[2][t[(i+2)%3]] for t in product(range(3),repeat=3)]
    return D,src
def more(C,base):
    for i in range(3):
        D,p=rotate(C,i)
        for r in base[D]:
            yield sum(1<<j for j,s in enumerate(p) if r>>s&1)
def iterate(data):
    base={C:mins(produce(C,data)) for C in data}
    return {C:mins(set(data[C])|set(more(C,base))) for C in data}
def stats(data):
    m=min((score(r,qmask(C)),C,r.bit_count(),(r&qmask(C)).bit_count(),r) for C in data for r in data[C])
    print(sum(map(len,data.values())),m,flush=True)
    return m[0]
if __name__=='__main__':
 data={C:[qmask(C)] for C in tab}
 for init in [data,tab]:
    data=init
    while stats(data)>0:
        d=iterate(data)
        if all(set(data[C])==set(d[C]) for C in data):
            print('closed',flush=True)
            break
        data=d
