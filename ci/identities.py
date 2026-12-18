"""Independent tests of the counting identities. The proof uses check.py."""
from collections import Counter
from itertools import combinations
from math import comb
from random import Random

from check import need, block_weight, SCALE

V = frozenset(range(16))


def subs(s, k):
    return [frozenset(t) for t in combinations(sorted(s), k)]


P, T, Q, U = [subs(V, k) for k in (2, 3, 4, 5)]
FACES = {s: frozenset(subs(s, 3)) for s in Q + U}
PAIRS = {s: subs(s, 2) for s in T + U}


def systems():
    parts = [set(range(i, 16, 3)) for i in range(3)]
    def allows(t):
        sizes = [len(t & s) for s in parts]
        return max(sizes) == 1 or any(sizes[i] == 2 and sizes[(i+1) % 3] == 1
                                      for i in range(3))
    h = set(filter(allows, T))
    need(len(h) == 335 and not any(FACES[q] <= h for q in Q), 'cyclic lower bound')
    return h


def xor_test():
    seen = Counter()
    for q in Q:
        a, b, c, d = q
        y = a ^ b ^ c ^ d
        if not y:
            seen.update(FACES[q])
        else:
            outside = {x ^ y for x in q}
            need(len(outside) == 4 and q.isdisjoint(outside), 'four new labels')
    need(seen == Counter(T), 'unique block')
    need(block_weight([1]*4) == 3*SCALE, 'isolated block')
    need(block_weight([13]*4) == 3*SCALE//13, 'full degree')


def example(a, seed, percent):
    rng = Random(seed)
    h = {t for t in T if rng.randrange(100) < percent}
    inactive = set(range(a, 16))
    for q in Q:
        if q & inactive and FACES[q] <= h:
            h.remove(next(t for t in subs(q, 3) if t & inactive))
    return h


def identities(h, a):
    """Count both sides on actual hypergraphs. No degree assumptions needed."""
    b = 16-a
    inactive = set(range(a, 16))
    blocks = [q for q in Q if FACES[q] <= h]
    need(all(q.isdisjoint(inactive) for q in blocks), 'marked vertex')
    c = Counter(t for q in blocks for t in FACES[q])
    holes = set(T) - h
    av = Counter(p for t in holes for p in PAIRS[t])
    dv = Counter(x for t in holes for x in t)
    sqm = sum(sum(av[p] for p in PAIRS[t])**2 for t in T)
    need(sqm == 12*sum(i*i for i in av.values()) + 4*sum(i*i for i in dv.values()),
         'second moment')
    need(sum(c.values()) == 4*len(blocks), 'incidence')
    for t in h:
        x = [av[p] for p in PAIRS[t]]
        need(max(x) <= 13-c[t] <= sum(x), 'extension bounds')

    lhs, rhs = Counter(), Counter()
    for q in blocks:
        for t in FACES[q]:
            for s in FACES[q] - {t}:
                for j in range(13-c[s], 13-c[t]):
                    lhs[c[t], j] += 1
    for t in h:
        for p in PAIRS[t]:
            for j in range(av[p], 13-c[t]):
                rhs[c[t], j] += c[t]
    need(lhs <= rhs, 'ordered faces')

    zsum = twins = cross = 0
    balance, pairs, degrees, stars = (Counter() for _ in range(4))
    for u in U:
        m = FACES[u] & holes
        z = 0
        for x in u:
            r = len((u-{x}) & inactive)
            count = sum(x not in t for t in m)
            balance[r, count] += b-r if x not in inactive else -(a-4+r)
            z += int(count == 0)
            for t in m:
                if x in t:
                    degrees[x, len((t-{x}) & inactive)] += 1
            for t, t1 in combinations(m, 2):
                if x in t & t1:
                    k, l = sorted(len((v-{x}) & inactive) for v in (t,t1))
                    stars[x, k, l] += 12 if len(t & t1) == 1 else 1
        zsum += z
        twins += comb(z, 2)
        cross += 2*z*len(m)
        for p in PAIRS[u]:
            v = u-p
            miss = {x for x in v if p | {x} in holes}
            pairs[p, len(v & inactive), len(miss-inactive), len(miss & inactive)] += 1
    need(zsum == 12*len(blocks), 'extensions')
    need(not any(balance.values()), 'extension balance')
    need(twins == sum(comb(i, 2) for i in c.values()), 'common face')
    need(cross == sum(c[t]*sum(av[p] for p in PAIRS[t]) for t in h), 'cross moment')

    for p in P:
        x = sum(1 for v in V-p-inactive if p | {v} in holes)
        y = av[p]-x
        r = len(p & inactive)
        for l in range(4):
            for i in range(4-l):
                for j in range(l+1):
                    n = (comb(x,i)*comb(a-2+r-x,3-l-i)*comb(y,j)*comb(b-r-y,l-j))
                    need(pairs[p,l,i,j] == n, 'pair extension')
    for x in V:
        d = Counter(len((t-{x}) & inactive) for t in holes if x in t)
        for i in range(3):
            need(degrees[x,i] == 78*d[i], 'degree')
            for j in range(i,3):
                n = comb(d[i],2) if i == j else d[i]*d[j]
                need(stars[x,i,j] == 12*n, 'pairs at a vertex')


if __name__ == '__main__':
    xor_test()
    identities(systems(), 16)
    identities(set(T), 16)
    identities(set(), 16)
    for a in range(12, 17):
        identities(example(a, 107*a, 75), a)
        identities(example(a, 127*a, 43), a)
    print('Cyclic and xor systems, and 13 sets of counting tests passed.')
