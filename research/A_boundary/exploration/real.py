from probe import *
def exact_R(obj,L,cut):
    E,P=obj
    B=relation_func(E,P)(tuple(L))
    return {t for t in product(*cut) if not any(P[a]==P[b] and t[a]==t[b] for a,b in combinations(range(3),2)) and any(all(not (1<<v)&u for v,u in zip(t,b)) for b in B)}
def f(s):return [tuple(map(int,x)) for x in s.split()]
if __name__=='__main__':
 L=f("123 123 123")
 F=set(product(*L))-exact_R(T,f("124 124 134"),L)
 tests=set()
 for a in product(combinations(range(1,7),3),repeat=3):
    if any(not set(x).intersection({4,5,6})==set(range(4,4+len(set(x).intersection({4,5,6})))) for x in a):continue
    r=frozenset(t for t in F if any(len(set(s))==3 and all(v==u or v>3 for v,u in zip(s,t)) for s in product(*a)))
    if not r:print("cert",a)
    tests.add(r)
 print([z for z in tests if not any(i<z for i in tests)])
