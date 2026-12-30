"""Independent finite tests on unordered trees. No packages, filesystem or network.
python -I -B trees.py cuts 11     # literal edge subsets; integer cancellations
python -I -B trees.py mod2 15     # whole six-term matrix, binary supplement
The cut and mod2 runs use the same tree generator, different inputs to elimination.
"""
from collections import Counter, defaultdict
from itertools import product
from functools import lru_cache
from time import monotonic
import sys

deadline = monotonic() + 13
PRIME = 1009


def check_time():
    if monotonic() > deadline:
        raise TimeoutError("No certificate for an incomplete run. Reduce n.")


# ID 0 = one vertex. Remove a child of greatest ID, and all remaining
# children describe a smaller rooted tree. This gives a unique predecessor.
kids, size, at, index = [()], [1], [[], [0]], {(): 0}


def extend(n):
    assert len(at) == n
    at.append([])
    for r in range(1, n):
        for tail in at[r]:
            before = kids[tail]
            if before and size[before[-1]] > n-r:
                continue
            for q in at[n-r]:
                if before and before[-1] > q:
                    continue
                key = before + (q,)
                assert key not in index
                ident = len(kids)
                index[key] = ident
                kids.append(key)
                size.append(n)
                at[n].append(ident)
        check_time()


def join(*ids):
    return index[tuple(sorted(j for i in ids for j in kids[i]))]


def path(left, centre, right):
    return index[tuple(sorted(kids[centre]+(left,right)))]


@lru_cache(None)
def unroot(t):
    if not t:
        return t
    k = kids[t][-1]
    if 2 * size[k] < size[t]:
        return t
    remainder = index[kids[t][:-1]]
    new = index[tuple(sorted(kids[k] + (remainder,)))]
    return min(t, new) if 2 * size[k] == size[t] else unroot(new)


def triples(n, minimum):
    for i in range(minimum, n-2*minimum+1):
        for j in range(minimum, n-i-minimum+1):
            yield from product(at[i], at[j], at[n-i-j])


def six(a, b, c):
    ab, bc = join(a,b), join(b,c)
    # Place rooted attachments on a path of two edges. No rooted
    # generating polynomial is used to construct these formal vectors.
    return (path(c,a,b), path(a,c,b), path(c,0,ab),
            path(0,c,ab), path(bc,0,a), path(bc,a,0))


@lru_cache(None)
def h(t):
    return ((index[(t,)], 1), (index[(0,)+kids[t]], -1))


def supplement(a, b, c):
    # h(a) h^2(b) c - h(b) h^2(a) c, BEFORE reducing coefficients.
    row = Counter()
    for i, e in h(a):
        for j, f in h(b):
            for j2, g in h(j):
                row[unroot(join(i,j2,c))] += e*f*g
            for i2, g in h(i):
                row[unroot(join(j,i2,c))] -= e*f*g
    return row


def p(n):
    ways = [1]+[0]*n
    for i in range(1,n+1):
        for j in range(i,n+1):
            ways[j] += ways[j-i]
    return ways[n]


def predicted(n):
    if n == 1:
        return 0
    m = n-2
    # Count quotient cycles directly by exponents, not the floor formula.
    cycles = int(m%2 == 0)
    for b in range(2,m//2+1,2):
        for a in range(m-2*b+1):
            c = m-2*b-a
            cycles += int(a%2 == 0 or c >= 1)
    return p(n-1)-p(m)+(p(m//2) if m%2==0 else 0)-(n-1)//2-cycles


def binary_add(piv, v):
    while v:
        i = v.bit_length()
        if i not in piv:
            piv[i] = v
            return
        v ^= piv[i]


def binary(n, trees):
    # Put rarely used columns first in elimination. When a column becomes
    # active, use the lightest available row with this leading bit.
    raw = []
    frequency = Counter()
    rows = 0
    for a,b,c in triples(n, 2):
        if a >= c:   # exchanging endpoints negates the row
            continue
        r = tuple(map(unroot, six(a,b,c)))
        raw.append(r)
        frequency.update(r)
        rows += 1
        if not rows % 512:
            check_time()
    order = sorted(trees, key=lambda x: -frequency[x])
    bit = {t: 1 << j for j,t in enumerate(order)}
    buckets = [[] for _ in range(len(order)+1)]
    for row in raw:
        v = 0
        for r in row:
            v ^= bit[r]
        if v:
            buckets[v.bit_length()].append(v)
    del raw
    piv = {}
    for i in range(len(order), 0, -1):
        if i % 128 == 0:
            check_time()
        if not buckets[i]:
            continue
        pivot = min(buckets[i], key=int.bit_count)
        piv[i] = pivot
        for v in buckets[i]:
            w = v ^ pivot
            if w:
                buckets[w.bit_length()].append(w)
        buckets[i].clear()
    six_rank = len(piv)
    full = len(trees) - p(n) + n-1
    assert full - six_rank == predicted(n)
    checked = '-'
    if n <= 14:
        for z,(a,b,c) in enumerate(triples(n-1, 1)):
            if not z % 1024:
                check_time()
            if not a or not b or a >= b:
                continue
            v = 0
            for r,w in supplement(a,b,c).items():
                if w % 2:
                    v ^= bit[r]
            binary_add(piv,v)
        assert len(piv) == full
        checked = str(len(piv))
    print(n,len(at[n]),len(trees),rows,full,six_rank,checked,full-six_rank,flush=True)


def reduce_sparse(piv,row):
    vec = {i:v % PRIME for i,v in row.items() if v % PRIME}
    while vec:
        i = max(vec)
        scale = vec[i]
        if i not in piv:
            inv = pow(scale,-1,PRIME)
            piv[i] = {j:(v*inv)%PRIME for j,v in vec.items()}
            return
        for j,v in piv[i].items():
            new = (vec.get(j,0) - scale*v) % PRIME
            if new:
                vec[j] = new
            else:
                vec.pop(j,None)


def forest_data(tree):
    # Preorder vertices, nonroot vertex i assigned edge flag 1 << (i-1).
    parents = [-1]
    def visit(t,i):
        for child in kids[t]:
            parents.append(i)
            visit(child,len(parents)-1)
    visit(tree,0)
    n = len(parents)
    cuts = Counter()
    sub = Counter()
    for mask in range(1 << (n-1)):
        orders = [1]*n
        blocks = []
        for i in range(n-1,0,-1):
            if mask >> (i-1) & 1:
                orders[parents[i]] += orders[i]
            else:
                blocks.append(orders[i])
        blocks.append(orders[0])
        parts = tuple(sorted(blocks))
        cuts[parts] += 1
        # Exactly one nonsingleton block corresponds to one connected
        # induced subtree. Rebuild its actual type, never just its order.
        if mask and len(parts)>1 and parts[-2] == 1:
            children = [[] for _ in parents]
            for i in range(n-1,-1,-1):
                if i and mask >> (i-1) & 1:
                    children[parents[i]].append(index[tuple(sorted(children[i]))])
                elif children[i]:
                    r = unroot(index[tuple(sorted(children[i]))])
                    assert size[r] == parts[-1]
                    sub[r] += 1
    assert sum(cuts.values()) == 1 << (n-1)
    return cuts,sub


@lru_cache(None)
def leaves(t, root=True):
    return int(len(kids[t]) + (not root) == 1) + sum(leaves(i,False) for i in kids[t])


def cuts(n, trees, counts):
    uv,sv,up,sp = {},{},{},{}
    for t in trees:
        check_time()
        uv[t],sv[t] = forest_data(t)
        reduce_sparse(up,uv[t])
    obs = defaultdict(dict)
    vectors = 0
    for a,b,c in triples(n,1):  # here include all degeneracies and both orders
        row = Counter()
        for r,k in zip(six(a,b,c),(1,-1,-1,1,1,-1)):
            row[unroot(r)] += k
        if min(a,b,c) == 0 or a==c:
            assert not any(row.values())
        if not any(row.values()):
            continue
        vectors += 1
        reduce_sparse(sp,row)
        test = Counter()
        sub = defaultdict(Counter)
        for t,v in row.items():
            for mon,bits in uv[t].items():
                test[mon] += bits*v
            for r,freq in sv[t].items():
                sub[size[r]][r] += freq*v
        assert not any(test.values())
        for k,z in sub.items():
            tally = Counter()
            for r,freq in z.items():
                tally[leaves(r)] += freq
            assert not any(tally.values())
            reduce_sparse(obs[k],z)
    # Also check the extra integral generators against the cut census.
    for a,b,c in triples(n-1,1):
        if a<b:
            val = Counter()
            for t,f in supplement(a,b,c).items():
                for mon,bits in uv[t].items():
                    val[mon] += bits*f
            assert not any(val.values())
    assert len(up)+len(sp) == len(trees) and len(up) == p(n)-n+1
    readable = [counts[k]-len(obs[k]) for k in range(3,n)]
    assert readable == list(range(1,n-2))
    print(n,len(trees),vectors,len(up),len(sp),','.join(map(str,readable)) or '-',flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise ValueError("Assertions must be enabled")
    mode, limit = sys.argv[1:]
    assert mode in ('cuts','mod2')
    assert 1 <= int(limit) <= (12 if mode=='cuts' else 15)
    print("n unrooted nonzero_ordered_six rank_U rank_six readable(k=3..n-1)"
          if mode=='cuts' else
          "n rooted unrooted ordered_half_rows dim_K rank_J2 rank_with_B defect")
    counts = {}
    for n in range(1,int(limit)+1):
        if n>1:
            extend(n)
        trees = [t for t in at[n] if unroot(t)==t]
        counts[n] = len(trees)
        if mode=='cuts':
            cuts(n, trees, counts)
        else:
            binary(n,trees)
    check_time()
    print("PASS")
