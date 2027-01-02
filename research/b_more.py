from b_moments import *
run([(i,j) for i in range(3) for j in range(3,6) if (i,j)!=(0,3)]+[(i,j) for i in range(6,10) for j in range(i+1,10) if (i,j)!=(6,7)]+[(0,6),(3,7)])
run([(i,i+1) for i in range(9)]+[(0,9)]+[(i,i+5) for i in range(5)])
run([(i,j) for i in range(4) for j in range(4,8) if j!=i+4])
