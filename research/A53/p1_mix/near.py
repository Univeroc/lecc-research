"""Use the same 212 enumerator in the real list search; count A with no first exit."""
import ctypes as ct,sys,json,random,time
from pathlib import Path
from itertools import chain
from cases import rand
C=ct.CDLL(str(Path(__file__).resolve().with_name("near.dll")))
u=ct.c_uint
def samples(n,N,H,seed):
    rng=random.Random(seed)
    m=(n-1)*3//2
    bit=(u*m)()
    info=(u*4)()
    score=-1
    stats=[0,0,0,0,0,0]
    t0=time.perf_counter()
    for i,E in enumerate(rand(n,N,seed+1)):
        C.init(n,(u*(m*2))(*chain.from_iterable(E)))
        for j in range(H):
            p=rng.randrange(2,13)
            for k,(a,b) in enumerate(E):
                bit[k]=7 if a<3 or rng.randrange(16)>=p else rng.choice((11,13,14))
            C.evaluate(bit,info)
            a,b,c,h=info
            stats[0]+=1
            if not a:continue
            stats[1]+=1
            if not b:continue
            stats[2]+=1
            if a==b:stats[3]+=1
            level=(b/a,-a,-c)
            if score==-1 or level>score:
                score=level
                print(json.dumps(dict(i=i,j=j,E=E,L=list(bit),A=a,blocked=b,escapes=c,one=h)),flush=True)
            if a==b:return
        if (i+1)%100==0:print(json.dumps([i+1,stats,time.perf_counter()-t0]),flush=True)
    print(json.dumps([N,stats,time.perf_counter()-t0]),flush=True)
if __name__=='__main__':samples(*map(int,sys.argv[1:]))
