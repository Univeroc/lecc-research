from direct_rigid_cubic import *
def extend(D):
 if not D:return True
 e=min(D,key=lambda e:len(D[e]))
 return any(extend({g:S-{x} if set(g)&set(e) else S for g,S in D.items() if g!=e}) for x in D[e])
def check():
 out=[]
 for p in permutations(range(4)):
  fixed={e:p[r] for e,r in E.items() if p[r] in L[e]}
  D={e:L[e]-{x for g,x in fixed.items() if set(e)&set(g)} for e in E if e not in fixed}
  if extend(D):out.append(p)
 return out
print('original',check())
