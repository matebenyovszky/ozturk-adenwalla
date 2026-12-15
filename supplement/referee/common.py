"""Shared helpers for the independent Ozturk / Erdos 1189 checks (Claude review).
Written from scratch; imports nothing from Astra's scripts.

Residue classes are bit masks over Z/n (bit x set <=> x in the class).
Search strategy is POINT-DRIVEN: take the least uncovered point and branch on
which still-unused modulus covers it (residue forced = x mod m). This is a
different algorithm from Astra's row-ordered search with translation pinning.
"""
from math import lcm
from functools import lru_cache


def factor(n):
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def F(n):
    return sum(e * (p - 1) for p, e in factor(n).items())


@lru_cache(None)
def cls(n, m, a):
    return sum(1 << x for x in range(a % m, n, m))


def covers_with(rows, n=None):
    """rows: list of (a, m). Return (holes, owners) over Z/n, n = lcm."""
    if n is None:
        n = lcm(*(m for a, m in rows))
    hits = [0] * n
    owner = [None] * n
    for i, (a, m) in enumerate(rows):
        for x in range(a % m, n, m):
            hits[x] += 1
            owner[x] = i
    holes = [x for x in range(n) if hits[x] == 0]
    private = [set() for _ in rows]
    for x in range(n):
        if hits[x] == 1:
            private[owner[x]].add(x)
    return holes, private


def is_min_cover(rows):
    holes, private = covers_with(rows)
    return not holes and all(private)


def coverable(D):
    """Some residues on the moduli D (all used or not) cover Z?"""
    D = tuple(sorted(D))
    n = lcm(*D)
    full = (1 << n) - 1
    sizes = [n // m for m in D]
    memo = {}

    def go(unused, cov):
        if cov == full:
            return True
        key = (unused, cov)
        if key in memo:
            return memo[key]
        left = n - cov.bit_count()
        if sum(sizes[i] for i in range(len(D)) if unused >> i & 1) < left:
            memo[key] = False
            return False
        x = ((cov + 1) & ~cov).bit_length() - 1  # least uncovered point
        res = False
        for i in range(len(D)):
            if unused >> i & 1:
                if go(unused & ~(1 << i), cov | cls(n, D[i], x % D[i])):
                    res = True
                    break
        memo[key] = res
        return res

    return go((1 << len(D)) - 1, 0)


def min_cover(D):
    """Return residues (list of (a,m)) giving a cover of Z in which EVERY modulus
    of D is used and owns a private point, or None. Point-driven search."""
    D = tuple(sorted(D))
    k = len(D)
    n = lcm(*D)
    full = (1 << n) - 1
    sizes = [n // m for m in D]

    # Canonical branching: the least uncovered point x is attributed to the
    # SMALLEST-index unused row that covers it in the target assignment; so when
    # branching on row i, every unused row j<i is forbidden residue x mod D[j].
    # Every assignment is still reached exactly once (no completeness loss).
    def go(unused, cov, own, chosen, forb):
        if cov == full:
            if unused:
                return None  # a remaining row could own no point
            return chosen
        left = n - cov.bit_count()
        nu = unused.bit_count()
        if nu > left:
            return None
        if sum(sizes[i] for i in range(k) if unused >> i & 1) < left:
            return None
        x = ((cov + 1) & ~cov).bit_length() - 1
        f2 = forb
        for i in range(k):
            if unused >> i & 1:
                a = x % D[i]
                if a in forb[i]:
                    continue
                c = cls(n, D[i], a)
                mine = c & ~cov
                new_own = {j: s & ~c for j, s in own.items()}
                if all(new_own.values()):
                    new_own[i] = mine
                    r = go(unused & ~(1 << i), cov | c, new_own, chosen + [(a, D[i])], f2)
                    if r is not None:
                        return r
                f2 = f2[:i] + (f2[i] | {a},) + f2[i + 1:]
        return None

    return go((1 << k) - 1, 0, {}, [], tuple(frozenset() for _ in range(k)))


def divisors_gt1(n):
    return [d for d in range(2, n + 1) if n % d == 0]


def simpson_certificate(D):
    """Sound SUFFICIENT test for 'no proper subset of D covers' (any residues):
    for every r in D, D minus r matches into the digit slots (row m may use the
    p-1 slots of any digit (p,e), e<=v_p(m)).  This is Hall's condition
    |S| <= F(lcm S) for every proper S; a covering proper subset would thin to a
    minimal cover S' with |S'| >= F(lcm S')+1 (Simpson / digit lemma)."""
    D = list(D)
    T = [[(p, e) for p, v in factor(m).items() for e in range(1, v + 1)] for m in D]
    for r in range(len(D)):
        load = {}
        match = {}
        def aug(i, seen):
            for d in T[i]:
                if d in seen:
                    continue
                seen.add(d)
                if load.get(d, 0) < d[0] - 1:
                    load[d] = load.get(d, 0) + 1
                    match[i] = d
                    return True
                for j in [j for j, dd in match.items() if dd == d]:
                    if aug(j, seen):
                        match[i] = d
                        return True
            return False
        for i in range(len(D)):
            if i != r and not aug(i, set()):
                return False
    return True


def coverable_fast(D):
    """Same question as coverable(), different algorithm (for speed): rows in
    increasing modulus order; translation by multiples of L = lcm(earlier moduli)
    fixes earlier rows and permutes residues of m within classes mod gcd(L,m), so
    the residue of m may be restricted to [0, gcd(L,m)) - re-derived in REVIEW.md.
    Memo on (row index, uncovered set); capacity pruning."""
    from math import gcd
    D = tuple(sorted(D))
    n = lcm(*D)
    full = (1 << n) - 1
    k = len(D)
    opts = []
    L = 1
    for m in D:
        opts.append([cls(n, m, a) for a in range(gcd(L, m))])
        L = lcm(L, m)
    cap = [0] * (k + 1)
    for i in range(k - 1, -1, -1):
        cap[i] = cap[i + 1] + n // D[i]
    memo = {}

    def go(i, left):
        if left == 0:
            return True
        if i == k or left.bit_count() > cap[i]:
            return False
        key = (i, left)
        if key in memo:
            return memo[key]
        r = go(i + 1, left) or any(go(i + 1, left & ~c) for c in opts[i])
        memo[key] = r
        return r

    return go(0, full)
