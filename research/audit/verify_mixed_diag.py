"""Coefficient checks before summing signed factorizations."""
from sympy import symbols, expand
x,y,k,n,U,A,B,H,I,e,f=symbols("x y k n U A B H I e f")
p=k-1
def coeff(same,i=1,j=1):
    a,b,u=(A,B,U) if same else (n,n,k*n)
    i,j=(e,f) if same else (i,j)
    X=A*x+a*y
    Z=B*x+b*y
    S=U*x+u*y
    h=(X**2+A*x*x+a*y*y)/2
    g=(Z**2+B*x*x+b*y*y)/2
    total=H*x*x+(2*H-U if same else n*U)*x*y
    J=I*(S*X-k*(X**2-h)-total)
    R=-total*(X-Z)-k*(h*Z-g*X)+((e-f)*x+(i-j)*y)*(p*X*Z+J)
    P=expand(p*R+(e*i-f*j)*x*y*I*(S-k*X)+I*(k-2)*(e*i*x*y*(f*x+j*y)-(e*x+i*y)*f*j*x*y))
    return P.coeff(x,3),P.coeff(x,2).coeff(y)
C,D=coeff(True)
_,L=coeff(False)
V=I*(e-f)*(U-k*A)
# e,f are indicators
def check(expr):
    for E in (0,1):
        for F in (0,1):
            assert expand(expr.subs({e:E,f:F}))==0
check(D-3*C-k*V-p*U*(A-B))
check(L-V-p*n*(-U*(A-B)-k*(A*A+A-B*B-B)/2+(e-f)*p*(A+B)))
print("both coefficient identities passed for all four endpoint memberships")

i,j=symbols("i j")
_,Lij=coeff(False,i,j)
B0=p*A*B+I*(U*A-k*(A*A-A)/2-H)
endpoint=p*(i-j)*B0+I*((e*i-f*j)*(U-k*A)+(k-2)*e*f*(i-j))
check(Lij-endpoint-p*n*(-U*(A-B)-k*(A*A+A-B*B-B)/2+(e-f)*p*(A+B)))
print("arbitrary endpoint values passed")
