from cases import rand
from itertools import chain
from attack import seek
import json,sys,time
seed=246802
w=int(sys.argv[1])
start=time.perf_counter()
for i,E in enumerate(rand(13,144,seed)):
    if i%2!=w:continue
    ends=list(chain.from_iterable(E))
    r,y=seek(13,ends,4,10,3500)
    print(json.dumps([i,r,y,round(time.perf_counter()-start,3),ends]),flush=True)
    if isinstance(y,list):break
