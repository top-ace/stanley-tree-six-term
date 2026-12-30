"""Select small correcting families on caterpillars. No input tree list.
M adds a new parent, L a leaf. Apply the rightmost letter first.
"""
from functools import lru_cache
from itertools import product
from pathlib import Path
import runpy
import sys
from time import monotonic

start = monotonic()
here = Path(__file__).resolve().parent
api = runpy.run_path(str(here / "membership.py"))
linear = api["linear"]
data = runpy.run_path(str(here / "probes.py"))
Tests, xor = data["Tests"], data["plus"]

def check(p):
    if not p:
        raise ValueError("quartic certificate failed")
    if monotonic()-start>13:
        raise TimeoutError("Try a smaller order")

def arm(w):
    a = ()
    for s in reversed(w):
        a = (a,) if s=="M" else ((),)+a
    return a

@lru_cache(None)
def poly(w):
    if not w:
        return {()}
    f = poly(w[1:])
    g = {(1,)+t for t in f}
    if w[0]=="M":
        for t in f:
            g ^= api["der"](t)
    return g

terms = [(left+mid+right,l*m*r)
         for left,l in (("M",1),("L",-1))
         for mid,m in (("LM",1),("ML",-1))
         for right,r in (("M",1),("L",-1))]

def witness(u,v,t,mask):
    a,b,c = {arm(u[::-1]):1},{arm(v):1},{((),):1}
    row = linear(*[(r,{api["forget"](arm(u+w+v)):1}) for w,r in terms])
    check(row == api["obstruction"](a,b,c))
    check(linear((2,row)) == api["twice"](a,b,c))
    check(not linear(*[(k,api["cuts"](x)) for x,k in row.items()]))
    total = 0
    for x,k in row.items():
        roots = api["readings"](x)
        check(len(roots)==t.n)
        readings = {t.read(api["rho"](r)) for r in roots}
        check(len(readings)==1)
        if k%2:
            total ^= readings.pop()
    check(total==mask)
    print("row",t.n,u or "-",v or "-",len(row),mask)

def verify(n):
    p = Tests(n)
    if not p.dimension:
        print("order",n,"dimension",0)
        return

    @lru_cache(None)
    def read(w):
        return p.read(poly(w))

    pivots = {}
    inspected = 0
    for letters in product("LM",repeat=n-5):
        w = "".join(letters)
        for j in range(len(w)+1):
            u,v = w[:j],w[j:]
            inspected += 1
            x = mask = xor(read(u+a+v) for a,r in terms)
            while x:
                i = x.bit_length()-1
                if i in pivots:
                    x ^= pivots[i]
                else:
                    pivots[i] = x
                    witness(u,v,p,mask)
                    break
            if len(pivots)==p.dimension:
                print("order",n,"dimension",len(pivots),"inspected",inspected)
                return
        check(True)
    raise ValueError(("rank too small",n,len(pivots),p.dimension))

if __name__=="__main__":
    nmax = int(sys.argv[1]) if len(sys.argv)>1 else 16
    check(1<=nmax<=16)
    print("row n prefix suffix support mask")
    for n in range(1,nmax+1):
        verify(n)
    check(True)
    print("PASS")
