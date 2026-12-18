"""Integer proof checker for the five inequalities in Section 5.

Only Python's standard library is needed. The input files are lists of
multipliers, with optional zero multipliers omitted. Every minimum is
recomputed, including the minimum over *all* labelled five-point masks.
"""
from itertools import combinations as choose, combinations_with_replacement as multi
from math import comb, prod
from pathlib import Path
import json

SCALE = 780_000_000
ROOT = Path(__file__).resolve().parents[1]
FIVE = tuple(range(5))
TRIPLES = tuple(map(frozenset, choose(FIVE, 3)))
PAIRS = tuple(map(frozenset, choose(FIVE, 2)))


def need(test, message):
    if not test:
        raise ValueError(message)


def masks(a, j, w, dense=False):
    """G_j. Mark the first j points inactive. Bit one means missing."""
    b = 16 - a
    inactive = set(range(j))
    for mask in range(1 << 10):
        holes = [t for i, t in enumerate(TRIPLES) if mask >> i & 1]
        k = len(holes)
        left = [sum(x not in t for t in holes) for x in FIVE]
        if any(not left[x] and inactive - {x} for x in FIVE):
            continue
        z = left.count(0)
        score = k * (15_600_000 if dense else SCALE // 78)
        score += w('F') * z + w('ctwin') * comb(z, 2)
        score += w('cross') * 2 * z * k
        for x in FIVE:
            c = int(x in inactive)
            r = j - c
            score += w('cons', r, left[x]) * (-(a-4+r) if c else b-r)
            link = [t - {x} for t in holes if x in t]
            for t in link:
                score += w('degree', c, len(t & inactive))
            for t, u in choose(link, 2):
                i, l = sorted((len(t & inactive), len(u & inactive)))
                score += (1 if t & u else 12) * w('stars', c, i, l)
        for p in PAIRS:
            r = len(p & inactive)
            bad = [next(iter(t-p)) for t in holes if p <= t]
            y = len(inactive.intersection(bad))
            score += w('pair', r, j-r, len(bad)-y, y)
        yield score


def vertices(a, c, w, dense=False):
    """V_c. The three entries count incident holes by other colours."""
    u, v = a-1+c, 16-a-c
    cap = 105 if dense else (26 if c == 0 else 46)
    for i in range(min(comb(u, 2), cap) + 1):
        for j in range(min(u*v, cap-i) + 1):
            for k in range(min(comb(v, 2), cap-i-j) + 1):
                d = (i, j, k)
                s = -4 * w('S') * sum(d)**2
                for l in range(3):
                    s -= 78 * w('degree', c, l) * d[l]
                    for r in range(l, 3):
                        number = comb(d[l], 2) if r == l else d[l]*d[r]
                        s -= 12 * w('stars', c, l, r) * number
                yield s


def pairs(a, r, w, dense=False):
    """P_r. There are u active and v inactive points outside the pair."""
    u, v = a-2+r, 16-a-r
    choices = [(l, i, j) for l in range(4) for i in range(4-l)
               for j in range(l+1)]
    for x in range(u+1):
        for y in range(v+1):
            t = x+y
            s = -12 * w('S') * t*t
            s -= (14-t) * w('pairG', t) + t * w('pairX', t)
            for l, i, j in choices:
                n = (comb(x, i) * comb(u-x, 3-l-i) *
                     comb(y, j) * comb(v-y, l-j))
                s -= w('pair', r, l, i, j) * n
            yield s


def triples(w, spread):
    """T. The missing case and the present case, including valence zero."""
    for t in multi(range(1, 15), 3):
        yield sum(w('pairX', i) for i in t) + w('S') * sum(t)**2
    for t in multi(range(14), 3):
        d = sum(t)
        s = sum(w('pairG', i) for i in t) + w('S') * d*d
        for c in range(max(0, 13-d), 14-max(t)):
            loss = c * sum(k * sum(i <= j for i in t) for j, k in spread[c])
            yield (s - c*w('C', c) - comb(c, 2)*w('ctwin')
                   - c*d*w('cross') - loss)


def block_weight(profile):
    """Round down after multiplying the reciprocal by 3*SCALE."""
    u = prod(max(0, 13-c-j) for j, c in enumerate(sorted(profile, reverse=True)))
    den = 12*11*10*9
    return (3*SCALE*den) // (13*den - 12*u)


def blocks(w, spread):
    """F. Each ordered pair of distinct faces has a unique common pair."""
    for profile in multi(range(1, 14), 4):
        s = block_weight(profile) - 12*w('F')
        for c in profile:
            s += w('C', c)
            for j, k in spread[c]:
                # j < 13-c, so c itself never passes this test.
                s += k * sum(d >= 13-j for d in profile)
        yield s


def minima(case, values):
    dense = case == 'dense'
    a = 16 if dense else case
    need(type(a) is int and 12 <= a <= 16, 'active count')
    need(type(values) is dict and all(type(v) is int for v in values.values()),
         'expected integer coefficients')
    used = set()

    def w(name, *args):
        key = ':'.join(map(str, (name,) + args))
        if key in values:
            used.add(key)
            return values[key]
        return 0

    spread = [[] for _ in range(14)]
    for c in range(1, 14):
        for j in range(13-c):
            k = w('spread', c, j)
            need(k >= 0, 'negative spread multiplier')
            if k:
                spread[c].append((j, k))
    result = {}
    bound = 0
    for name, size, function in [('G', 5, masks), ('V', 1, vertices), ('P', 2, pairs)]:
        for j in range(min(size, 16-a)+1):
            m = min(function(a, j, w, dense))
            result[name+str(j)] = m
            bound += comb(a, size-j) * comb(16-a, j) * m
    result['T'] = min(triples(w, spread))
    result['F'] = min(blocks(w, spread))
    bound += 560 * result['T'] + 1820 * min(0, result['F'])
    need(used == set(values), 'unexpected keys: ' + str(set(values)-used))
    return result, bound


def verify(a, record):
    need(set(record) == {'active', 'minima', 'weights', 'lower'}, 'certificate fields')
    need(record['active'] == a, 'active parameter mismatch')
    m, b = minima(a, record['weights'])
    need(b > threshold(a), 'insufficient bound')
    need(m == record['minima'] and b == record['lower'], 'incorrect reported data')
    return b


def threshold(a):
    return 3 * 2492 * SCALE // 25 if a == 'dense' else 224 * SCALE


def load(a):
    name = 'dense' if a == 'dense' else f'a{a}'
    return json.loads((ROOT / 'data' / (name + '.json')).read_text(encoding='utf-8'))


if __name__ == '__main__':
    for a in [*range(12, 17), 'dense']:
        b = verify(a, load(a))
        print(f'a={a}: {b} > {threshold(a)}, surplus = {b-threshold(a)}')
