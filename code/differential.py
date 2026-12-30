"""Independent characteristic-two checks. Pure Python 3.11+, no files or network.
Use python -I -B differential.py 22. Defaults deliberately small.
"""
import sys
from functools import lru_cache
from time import monotonic
END = monotonic() + 13.0


def clock():
    if monotonic() > END:
        raise TimeoutError("Reduce the last weight. No partial run is a certificate.")


@lru_cache(None)
def parts(n, lo=1):
    if not n:
        return ((),)
    return tuple((a,) + rest for a in range(lo, n + 1) for rest in parts(n-a, a))


def merge(a, b):
    return tuple(sorted(a + b))


@lru_cache(None)
def D(a):
    terms = set()
    for j, i in enumerate(a):
        terms.symmetric_difference_update((merge(a[:j] + a[j+1:], (i+1,)),))
    return tuple(sorted(terms))


class GF2:
    def __init__(self, basis):
        self.bit = {t: 1 << i for i, t in enumerate(basis)}
        self.pivots = {}

    def add(self, terms):
        v = 0
        for t in terms:
            v ^= self.bit[t]
        while v:
            i = v.bit_length()
            if i not in self.pivots:
                self.pivots[i] = v
                return
            v ^= self.pivots[i]

    def rank(self):
        return len(self.pivots)


def defect(n):
    if n == 1:
        return 0
    m = n - 2
    t = m // 4
    return (len(parts(m+1)) - len(parts(m))
            + (len(parts(m//2)) - 1 if not m % 2 else 0)
            - (m+1)//2 - t*(2*(m//2)-2*t-1))


def project(t):
    # Semigroup image: s^a x^b t^c.
    a = t.count(1)
    return a, len(t)-a, sum(j-2 for j in t if j >= 2)


def compare(n):
    w = n - 1
    pw = parts(w)
    image = GF2(pw)
    quotient = GF2(sorted({project(x) for x in pw}))
    for b in parts(w - 1):
        image.add(D(b))
        quotient.add(map(project, D(b)))
    rd = image.rank()
    assert rd == len(parts(w-1)) - (len(parts((w-1)//2)) if w % 2 else 0)
    h = len(pw) - rd - len(quotient.bit) + quotient.rank()
    # Rank increment on adding (D f)(D g)(D h). Repeated inputs included.
    for i in range(1, (w-3)//3 + 1):
        for j in range(i, (w-3-i)//2 + 1):
            k = w-3-i-j
            for a in parts(i):
                if not D(a):
                    continue
                clock()
                for b in parts(j):
                    if (i == j and a > b) or not D(b):
                        continue
                    ab = [merge(u, v) for u in D(a) for v in D(b)]
                    for c in parts(k):
                        if (j == k and b > c) or not D(c):
                            continue
                        image.add(merge(x, y) for x in ab for y in D(c))
    triple = image.rank() - rd
    # Add ALL multiples of Hankel minors to a second copy of im D.
    check = GF2(pw)
    for b in parts(w-1):
        check.add(D(b))
    for i in range(2, w):
        for j in range(i+1, w-i):
            for r in parts(w-i-j-1):
                check.add((merge((i,j+1),r), merge((i+1,j),r)))
    clock()
    minors = check.rank() - rd
    assert h == triple == minors == defect(n), (n, h, triple, minors, defect(n))
    print(n, len(pw), rd, len(quotient.bit), quotient.rank(), triple, minors, defect(n))


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Assertions must be enabled")
    limit = int(sys.argv[1]) if len(sys.argv)>1 else 22
    if not 2 <= limit <= 26:
        raise ValueError("Use a last tree order between 2 and 26")
    print("n p(n-1) rank_D dim_semigroup rank_Dbar triple_increment minor_increment formula")
    for n in range(2, limit+1):
        compare(n)
    print("PASS")
