"""Small, reproducible checks on the reading notes. Python 3.10+, no dependencies."""
from itertools import combinations, product
from math import comb, log2, sqrt
from fractions import Fraction as F


def require(condition):
    if not condition:
        raise ValueError("Identity failed")


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(F, row))
        for i in range(len(v)):
            x = v[i]
            if not x:
                continue
            if i not in basis:
                basis[i] = [z / x for z in v]
                break
            v = [a - x * b for a, b in zip(v, basis[i])]
    return len(basis)


def tate():
    # Affine lines, omitting the point used by the query.
    for s in [2, 3, 5, 7, 11]:
        for x, y in product(range(s), repeat=2):
            rows = [{((x+i) % s, (y+i*k) % s) for i in range(1, s)}
                    for k in range(s)]
            rows.append({(x, (y+i) % s) for i in range(1, s)})
            require(all(not u & v for u, v in combinations(rows, 2)))
            require(len(set.union(*rows)) == s*s-1)
    for n in [2, 3, 4, 5, 9, 25]:
        for x, y in product(range(n), repeat=2):
            u, v = x, (y+x) % n
            u = (u-v) % n
            v = (v+u) % n
            require(((-u) % n, v) == (y, x))
    # An exact identity for the two diagonal wires, then a numerical example.
    for m in [4, 16, 64, 256, 4096, 65536]:
        eps2 = F(4, m) + F(4, m*m)
        require(1+eps2 == (1+F(2, m))**2)
        require(2*m*((1+F(2, m))-1) == 4)
        # Example log2(a)=m, R/(ab)=2^-48.
        detour = 2*9*float(eps2)/(sqrt(1+9*float(eps2))+1)
        require((m*detour-48)/3 < 0)
    for t in [64, 256, 1024]:
        s = t*t
        a = (s+1)//2
        count = 2*(s*s+s*(s+1))
        template_error = F(s*s*count, t**10)
        correct_error = F(s*s*a, t**10)
        log2_wrong = 2*log2(s)+t+a*log2(3/4)
        require(template_error <= F(5,t*t) and correct_error <= F(1,t**4))
        print(f"Tate t={t}: template={float(template_error):.6g}, "
              f"wrong=2^({log2_wrong:.3f}), correct={float(correct_error):.6g}")


def masked_code():
    # n=2. Two bases of the dual over F_2: (x,y), (x+y,y).
    words = set()
    for x, y, *masks in product(range(2), repeat=6):
        labels = [(x,y)]
        for u, f in zip(masks, [x,y,x^y,y]):
            labels.extend([u, u^f])
        words.add(tuple(labels))
    require(len(words) == 64)
    for bits in product(range(2), repeat=8):
        left = [i+1 for i,b in enumerate(bits) if b]
        right = [i for i in range(9) if i not in left]
        def project(indices):
            return {tuple(w[i] for i in indices) for w in words}
        rows, cols = project(left), project(right)
        pairs = [bits[i:i+2] for i in range(0,8,2)]
        j = sum(a!=b for a,b in pairs)
        a = sum(any(pair) for pair in pairs)
        forms = {f for pair,f in zip(pairs,[1,2,3,2]) if all(pair)}
        r = min(len(forms),2)
        require((len(rows),len(cols)) == (2**(a+r), 2**(6+j-a)))
        ind = {v:i for i,v in enumerate(cols)}
        data = {v:[0]*len(cols) for v in rows}
        for w in words:
            data[tuple(w[i] for i in left)][ind[tuple(w[i] for i in right)]] = 1
        require(rank(data.values()) == len(rows)*len(cols)//64 == 2**(j+r))
    print("A.1 and p-adic Schanuel: 256/256 cut ranks checked over Q")


def sectors():
    for n in range(1, 8):
        for k in range(n+1):
            cols = list(combinations(range(n), n-k))
            rows = []
            for left in combinations(range(n), k):
                def entry(right):
                    if set(left).intersection(right):
                        return 0
                    return (-1)**sum(x>y for x in left for y in right)
                rows.append([entry(right) for right in cols])
            require(rank(rows) == comb(n, k))
            if n == 2 and k == 1:
                require(sum(map(sum, rows)) == 0 and rows[0][1] == 1)
        for a,b in [(1,1),(1,3),(5,2)]:
            terms = [comb(n,k)*a**k*b**(n-k) for k in range(n+1)]
            require(sum(terms) == (a+b)**n <= (n+1)*max(terms))
    target = [1,1]
    tests = [[1,0],[0,1]]
    for m in [tests[:1], tests[1:], tests]:
        require(rank(m+[target])-rank(m) == (1 if len(m)==1 else 0))
    print("B.1: 35 sectors; 21 weighted sums; joint decoder example OK")


def other():
    for ell,z,j,v in product(range(5),range(-6,7),range(-4,5),range(-3,4)):
        def gamma(i,x):
            return -2*v*x+i*v*v
        require(j*j+gamma(ell+1,z+j)-gamma(ell,z) == (j-v)**2)
    # The off-diagonal denominator grows with the size of the rank-one example.
    for m in [1,2,3,4]:
        size, b = 2**m, 2**(m*m)
        a = [[F(b)**(i-j) for j in range(size)] for i in range(size)]
        require(rank(a)==1 and a[0][-1].denominator == b**(size-1))
    # The entropy bound in the abc tail estimate needs strict slack.
    for sigma in [F(1,10),F(1),F(5)]:
        alpha = float(sigma/(2*(sigma+20)))
        u = (2**alpha-1)/6
        require((1+3*u)*2**(-alpha)<1)
    delta = (3/sqrt(10)-2/sqrt(5))/2
    require(delta>0)
    print(f"ERH Delta={delta:.12f}; rank one, squares, abc tail: OK")


if __name__ == "__main__":
    tate()
    masked_code()
    sectors()
    other()
