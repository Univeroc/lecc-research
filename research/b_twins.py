from b_moments import *
edges=([(i,j) for i in range(2) for j in range(2,5)]+[(i,j) for i in range(5,7) for j in range(7,10)]+[(i,i+5) for i in range(2,5)])

if __name__=='__main__':
    from b_special import residual
    for s,t in run(edges):
        a=residual(edges,s,t)
        if a: print(s,t,a)
