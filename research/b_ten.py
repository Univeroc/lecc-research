from b_moments import *
for v in [0,2]:
    neighbours=sorted(j if i==v else i for i,j in E if v in (i,j))
    edges=[e for e in E if v not in e]+list(zip(neighbours,range(8,11)))+[(8,9),(8,10),(9,10)]
    labels=sorted(set().union(*edges))
    run([(labels.index(i),labels.index(j)) for i,j in edges])
