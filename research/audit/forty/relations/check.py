def test(k):
    d=k//2
    s={x:{x} for x in range(k)}
    def move(a,b):
        assert len(a)==len(b)==d and a<=s.keys() and not b&s.keys()
        u=set.union(*(s.pop(x) for x in a))
        s.update({x:u for x in b})
    X=set(range(d))
    Y=set(range(d,2*d))
    T=set(range(k,k+d))
    move(X,T)
    move(Y,X)
    move(T,Y)
    assert s.keys()==set(range(k))
    assert all(s[i]==Y for i in X) and all(s[i]==X for i in Y)
    if k%2:
        z=k-1
        assert s[z]=={z}
        assert not any(x!=z and x in s[y] and y in (x,z) for x in s for y in s)
for k in range(2,101):test(k)
print('checked k=2..100')
