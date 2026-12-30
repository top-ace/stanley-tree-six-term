"""Order-ten certificate for the two missing integral classes.
All coefficients in actual tree vectors and cut images use Python integers.
The differential evaluation alone is over F_2. Supports of binary polynomials
are sets of partitions. Run with assertions enabled.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from time import monotonic
end=monotonic()+13

def linear(*parts):
    out=Counter()
    for e,f in parts:
        for x,c in f.items():
            out[x]+=e*c
    return {x:c for x,c in out.items() if c}


def multilinear(fn,*args):
    out=Counter()
    for choice in product(*(x.items() for x in args)):
        t=[]
        v=1
        for key,k in choice:
            t.append(key)
            v*=k
        out[fn(*t)]+=v
    return {x:c for x,c in out.items() if c}


def union(*trees):
    return tuple(sorted(x for t in trees for x in t))


def multiply(*vec):
    return multilinear(union,*vec)


def h(f):
    return linear((1,multilinear(lambda a:(a,),f)),(-1,multilinear(lambda a:((),)+a,f)))


@lru_cache(None)
def readings(t):
    adj=[[]]
    def build(i,v):
        for kid in v:
            j=len(adj)
            adj.append([i])
            adj[i].append(j)
            build(j,kid)
    build(0,t)
    def rec(v,p):
        return tuple(sorted(rec(i,v) for i in adj[v] if i!=p))
    return tuple(rec(i,-1) for i in range(len(adj)))


def forget(t):
    return min(readings(t))


def line(x,y,z):
    return forget(tuple(sorted(y+(x,z))))


def six(a,b,c):
    p=lambda x,y,z:multilinear(line,x,y,z)
    one={():1}
    ab,bc=multiply(a,b),multiply(b,c)
    return linear((1,p(c,a,b)),(-1,p(a,c,b)),(-1,p(c,one,ab)),
                  (1,p(one,c,ab)),(1,p(bc,one,a)),(-1,p(bc,a,one)))


def obstruction(a,b,c):
    t=linear((1,multiply(c,h(a),h(h(b)))),(-1,multiply(c,h(b),h(h(a)))))
    return multilinear(forget,t)


def twice(a,b,c):
    return linear((1,six(b,h(a),c)),(-1,six(a,h(b),c)),
                  (1,six(b,a,h(c))),(-1,six(a,b,h(c))))


@lru_cache(None)
def opening(t):
    d={(1,()):1}
    for node in t:
        a=Counter()
        for (u,p),x in d.items():
            for (v,q),y in opening(node).items():
                a[u+v,tuple(sorted(p+q))]+=x*y
                a[u,tuple(sorted(p+q+(v,)))]+=x*y
        d=a
    return d


def cuts(t):
    u=Counter()
    for (i,p),x in opening(t).items():
        u[tuple(sorted((i,)+p))]+=x
    return u


def toggled(data):
    f=set()
    for item in data:
        f.symmetric_difference_update([item])
    return f


def der(p):
    return toggled(tuple(sorted(p[:i]+(j+1,)+p[i+1:])) for i,j in enumerate(p))


@lru_cache(None)
def rho(t):
    f={()}
    for j in t:
        g=rho(j)
        m={(1,)+p for p in g}
        for p in g:
            m^=der(p)
        f=toggled(tuple(sorted(p+q)) for p,q in product(f,m))
    return f


def parts(n,lo=1):
    if not n:
        yield ()
    for i in range(lo,n+1):
        for p in parts(n-i,i):
            yield (i,)+p


def reduce(f,basis):
    f=set(f)
    # Clear every pivot, not only leading pivots: a canonical remainder.
    for p in sorted(basis,reverse=True):
        if p in f:
            f^=basis[p]
    return f


def tests(f):
    return (int((1,2,3,3) in f),int(((2,3,4) in f)!=((1,4,4) in f)))


def word(t):
    return '('+''.join(word(j) for j in t)+')'


if __name__=='__main__':
    if not __debug__:
        raise ValueError('Assertions required')
    basis={}
    for p in parts(8):
        assert tests(der(p))==(0,0)
        w=reduce(der(p),basis)
        if w:
            basis[max(w)]=w
    print("rank of D from weight 8 to 9",len(basis))
    a={((),):1}
    b=h(a)
    representatives=[]
    for i,c in enumerate([multiply(a,h(a)),h(h(a))]):
        v=obstruction(a,b,c)
        assert linear((2,v))==twice(a,b,c)
        assert not linear(*[(k,cuts(x)) for x,k in v.items()])
        f=set()
        for x,k in sorted(v.items()):
            assert len(readings(x))==10
            r=reduce(rho(x),basis)
            for t in readings(x):
                assert reduce(rho(t),basis)==r
            if k%2:
                f^=r
        print("class",i+1,"support",len(v),"test vector",tests(f))
        print("signed trees",[(word(t),k) for t,k in sorted(v.items())])
        print("binary remainder",sorted(f))
        assert tests(f)==[(1,0),(0,1)][i]
        representatives.append(f)
    assert tests(representatives[0]^representatives[1])==(1,1)
    if monotonic()>end:
        raise TimeoutError
    print("PASS")

