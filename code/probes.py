"""Dual tests of Corollary 4.4. The basis choice is deterministic.
The optional integral lifts use only the operations in membership.py.
"""
import argparse
from functools import lru_cache
from math import comb
from pathlib import Path
import runpy
from time import monotonic

deadline = monotonic() + 13

def check(condition, message):
    if not condition:
        raise ValueError(message)
    if monotonic() > deadline:
        raise TimeoutError("Reduce the requested verification range")

@lru_cache(None)
def parts(n, lo=1):
    if n < 0:
        return ()
    if n == 0:
        return ((),)
    return tuple((i,)+m for i in range(lo,n+1) for m in parts(n-i,i))

def predicted(n):
    if n == 1:
        return 0
    h = len(parts((n-2)//2)) if n%2 == 0 else 0
    return len(parts(n-1)) - len(parts(n-2)) + h - 1 - comb(n//2,2)

def positions(mask):
    while mask:
        i = mask.bit_length()-1
        yield i
        mask ^= 1 << i

def plus(values):
    acc = 0
    for v in values:
        acc ^= v
    return acc

class Tests:
    def __init__(self,n):
        self.n = n
        w = n-1
        self.monomials = parts(w)
        unit = {m:1<<i for i,m in enumerate(self.monomials)}
        pivot = {}
        self.generators = []

        def insert(x,tag):
            while x:
                i = x.bit_length()-1
                if i not in pivot:
                    pivot[i] = (x,tag)
                    return True
                row,y = pivot[i]
                x ^= row
                tag ^= y
            return False

        deriv = [plus(unit[tuple(sorted(m[:i]+(a+1,)+m[i+1:]))] for i,a in enumerate(m))
                 for m in parts(w-1)]
        for x in deriv:
            insert(x,0)
        self.derivative_rank = len(pivot)
        minor_rows = []
        for i in range(2,w):
            for j in range(i+1,w-i):
                for m in parts(w-i-j-1):
                    x = unit[tuple(sorted((i,j+1)+m))] ^ unit[tuple(sorted((i+1,j)+m))]
                    if insert(x,1<<len(self.generators)):
                        self.generators.append((i,j,m))
                        minor_rows.append(x)
        self.dimension = len(self.generators)
        check(self.dimension == predicted(n),"wrong dimension")
        for x in unit.values():
            insert(x,0)
        check(len(pivot)==len(unit),"basis incomplete")

        # The inserted pivots carry the coordinates of their *reduced* rows.
        # Back substitution gives the d-bit value at every monomial.
        table = []
        def evaluate(x):
            return plus(table[j] for j in positions(x))
        for i in range(len(pivot)):
            row, tag = pivot[i]
            table.append(tag ^ evaluate(row ^ (1<<i)))
        self.columns = dict(zip(self.monomials,table))
        check(all(evaluate(x)==0 for x in deriv),"D not killed")
        check(all(evaluate(x)==1<<i for i,x in enumerate(minor_rows)),"duality failure")

    def report(self):
        for q,g in enumerate(self.generators):
            support = [m for m,x in self.columns.items() if x>>q & 1]
            print("test",q+1,"minor and multiplier",g,"coefficient support",support)

    def read(self,polynomial):
        return plus(self.columns[m] for m in polynomial)

def check_lifts(t,api):
    # u_i lifts to h^(i-1)(s), with s the edge rooted at an endpoint.
    h,mul = api["h"],api["multiply"]
    @lru_cache(None)
    def lift(i):
        return {((),):1} if i==1 else h(lift(i-1))
    for q,(i,j,m) in enumerate(t.generators):
        c = mul(*(lift(r) for r in m))
        a,b = lift(i-1),lift(j-1)
        v = api["obstruction"](a,b,c)
        check(api["linear"]((2,v)) == api["twice"](a,b,c),"double")
        check(not api["linear"](*[(r,api["cuts"](u)) for u,r in v.items()]),"cuts")
        coord = 0
        for u,r in v.items():
            roots = api["readings"](u)
            check(len(roots)==t.n,"order")
            outputs = {t.read(api["rho"](x)) for x in roots}
            check(len(outputs)==1,"root dependence")
            if r%2:
                coord ^= outputs.pop()
        check(coord == 1<<q,"integral lift failed")
        print("lift",t.n,q+1,"support",len(v),"residue mask",coord)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through",type=int,default=26)
    parser.add_argument("--show",type=int,default=10)
    parser.add_argument("--lifts",type=int,default=10)
    args = parser.parse_args()
    check(1<=args.through<=26 and 0<=args.lifts<=min(13,args.through)
          and 0<=args.show<=args.through,"unsupported range")
    api = runpy.run_path(str(Path(__file__).with_name("membership.py")))
    print("n p(n-1) rank_D tests")
    for n in range(1,args.through+1):
        t = Tests(n)
        print(n,len(t.monomials),t.derivative_rank,t.dimension)
        if n==args.show:
            t.report()
        if n<=args.lifts:
            check_lifts(t,api)
    print("PASS")
