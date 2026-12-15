"""Independent covering-system decision procedures (referee code, written from scratch).

Conventions: a modulus set D is a tuple of distinct integers > 1. N = lcm(D).
A residue class a mod m is the N-bit mask base(m) << a, 0 <= a < m.

Procedures
  is_min_pt(D)    point-driven search: is D MIN (some covering assignment, every row private)?
  is_cover_pt(D)  point-driven search: is D a covering set (some covering assignment)?
  is_min_row(D)   row-ordered search (increasing moduli, translation pinning): MIN test.
  hole_row(D)     row-ordered search: assignment with every row private AND an uncovered point.
  is_min_naive(D) row-ordered search pinning only the first residue (slow cross-check).
The point-driven search uses a canonical tie-break (the row chosen to cover the least
uncovered point p is the first unused row, in index order, covering p in the target
assignment; earlier unused rows are then forbidden from covering p).
"""
from math import gcd, lcm
from functools import lru_cache


def _bases(D, N):
    full = (1 << N) - 1
    return {m: full // ((1 << m) - 1) for m in D}   # bits at 0, m, 2m, ...


def _pc(x):
    return x.bit_count()


@lru_cache(maxsize=None)
def min_assignment_pt(D):
    """Return a minimal covering assignment {m: a} on D, or None. D sorted tuple.

    Point-driven: pick the uncovered point p with fewest candidate rows (unused row j whose
    class through p is neither forbidden nor contains a whole current private set), branch on
    the candidate covering p; earlier candidates are forbidden from covering p (canonical
    tie-break). Every extension respects the invariants, so the search is exhaustive.
    """
    D = tuple(sorted(D))
    N = lcm(*D)
    full = (1 << N) - 1
    if sum(N // m for m in D) < N:
        return None
    base = _bases(D, N)
    k = len(D)
    cap = [N // m for m in D]

    def rec(U, unused, privs, excl, assign):
        if U == full:
            return dict(assign) if not unused else None
        unc = full & ~U
        nu = _pc(unc)
        if len(unused) > nu:
            return None
        allowed = {}
        capsum = 0
        ge1 = ge2 = ge3 = 0
        for j in unused:
            m = D[j]
            ex = excl[j]
            for q in privs:                       # classes swallowing a private set are out
                low = (q & -q).bit_length() - 1
                c = base[m] << (low % m)
                if q & ~c == 0:
                    ex |= c
            A = unc & ~ex
            if not A:
                return None                       # row j could get no private point
            allowed[j] = ex
            capsum += min(cap[j], _pc(A))
            ge3 |= ge2 & A
            ge2 |= ge1 & A
            ge1 |= A
        if capsum < nu or unc & ~ge1:
            return None
        pick = ge1 & ~ge2
        if not pick:
            pick = ge2 & ~ge3
            if not pick:
                pick = unc
        p = (pick & -pick).bit_length() - 1
        cands = [j for j in unused if not (allowed[j] >> p) & 1]
        for pos, i in enumerate(cands):
            m = D[i]
            a = p % m
            row = base[m] << a
            newp = [q & ~row for q in privs]
            if not all(newp):
                continue
            ne = dict(excl)
            for j in cands[:pos]:
                ne[j] = excl[j] | (base[D[j]] << (p % D[j]))
            del ne[i]
            assign.append((m, a))
            r = rec(U | row, tuple(j for j in unused if j != i), newp + [row & ~U], ne, assign)
            assign.pop()
            if r is not None:
                return r
        return None

    return rec(0, tuple(range(k)), [], {i: 0 for i in range(k)}, [])


def is_min_pt(D):
    return min_assignment_pt(tuple(sorted(D))) is not None


@lru_cache(maxsize=None)
def is_cover_pt(D):
    D = tuple(sorted(D))
    N = lcm(*D)
    full = (1 << N) - 1
    if sum(N // m for m in D) < N:
        return False
    base = _bases(D, N)
    cap = [N // m for m in D]

    def rec(U, unused, forb):
        if U == full:
            return True
        unc = full & ~U
        if _pc(unc) > sum(cap[i] for i in unused):
            return False
        p = (unc & -unc).bit_length() - 1
        for pos, i in enumerate(unused):
            m = D[i]
            a = p % m
            if (forb[i] >> a) & 1:
                continue
            nf = dict(forb)
            for j in unused[:pos]:
                nf[j] = forb[j] | (1 << (p % D[j]))
            if rec(U | (base[m] << a), unused[:pos] + unused[pos + 1:], nf):
                return True
        return False

    return rec(0, tuple(range(len(D))), {i: 0 for i in range(len(D))})


def _row_search(D, want_hole, pin_all=True):
    D = tuple(sorted(D))                      # increasing moduli
    N = lcm(*D)
    full = (1 << N) - 1
    base = _bases(D, N)
    k = len(D)
    tail = [sum(N // m for m in D[i:]) for i in range(k + 1)]

    def rec(i, P, U, privs):
        if i == k:
            return (U != full) if want_hole else (U == full)
        if U == full:
            return False                      # next row could have no private point
        unc = _pc(full & ~U)
        if not want_hole and unc > tail[i]:
            return False
        if unc < k - i + (1 if want_hole else 0):
            return False
        m = D[i]
        rng = gcd(P, m) if pin_all else (1 if i == 0 else m)
        for a in range(rng):
            row = base[m] << a
            new = row & ~U
            if not new:
                continue
            newp = [q & ~row for q in privs]
            if not all(newp):
                continue
            wit.append((m, a))
            if rec(i + 1, lcm(P, m), U | row, newp + [new]):
                return True
            wit.pop()
        return False

    wit = []
    ok = rec(0, 1, 0, [])
    if ok:
        WITNESS[(D, want_hole)] = dict(wit)
    return ok


WITNESS = {}


@lru_cache(maxsize=None)
def is_min_row(D):
    return _row_search(tuple(sorted(D)), False)


@lru_cache(maxsize=None)
def hole_row(D):
    return _row_search(tuple(sorted(D)), True)


def is_min_naive(D):
    return _row_search(tuple(sorted(D)), False, pin_all=False)


def hole_naive(D):
    return _row_search(tuple(sorted(D)), True, pin_all=False)


@lru_cache(maxsize=None)
def cover_row(D):
    """Is D a covering set? Row-ordered (increasing), each row may be skipped; a placed row must
    add a new point (WLOG: drop rows adding nothing). Translation pinning w.r.t. placed rows."""
    D = tuple(sorted(D))
    N = lcm(*D)
    full = (1 << N) - 1
    base = _bases(D, N)
    k = len(D)
    tail = [sum(N // m for m in D[i:]) for i in range(k + 1)]

    def rec(i, P, U):
        if U == full:
            return True
        if i == k or _pc(full & ~U) > tail[i]:
            return False
        m = D[i]
        for a in range(gcd(P, m)):
            row = base[m] << a
            if row & ~U and rec(i + 1, lcm(P, m), U | row):
                return True
        return rec(i + 1, P, U)

    return rec(0, 1, 0)


def verify_hole_assignment(assign):
    """Independent sieve: every row has a private point and some point is uncovered."""
    D = sorted(assign)
    N = lcm(*D)
    cnt = [0] * N
    for m in D:
        for x in range(assign[m] % m, N, m):
            cnt[x] += 1
    return 0 in cnt and all(any(cnt[x] == 1 for x in range(assign[m] % m, N, m)) for m in D)


def verify_min_assignment(assign):
    """Independent sieve: assignment {m:a} covers Z/N and every row has a private point."""
    D = sorted(assign)
    N = lcm(*D)
    cnt = [0] * N
    for m in D:
        for x in range(assign[m] % m, N, m):
            cnt[x] += 1
    if 0 in cnt:
        return False
    for m in D:
        if not any(cnt[x] == 1 for x in range(assign[m] % m, N, m)):
            return False
    return True


def F(n):
    w, p = 0, 2
    while n > 1:
        while n % p == 0:
            w += p - 1
            n //= p
        p += 1
    return w


def top_power_ok(D):
    """Necessary for MIN: for p^a || lcm D, at least p elements of D are divisible by p^a."""
    N = lcm(*D)
    n, p = N, 2
    while n > 1:
        if n % p == 0:
            a = 0
            while n % p == 0:
                n //= p
                a += 1
            if sum(1 for m in D if m % p ** a == 0) < p:
                return False
        p += 1
    return True


def min_family(D, test=is_min_pt):
    """All nonempty subsets T of D that are MIN (frozensets), with cheap necessary filters."""
    D = tuple(sorted(D))
    out = []
    k = len(D)
    for mask in range(1, 1 << k):
        T = tuple(D[i] for i in range(k) if mask >> i & 1)
        L = lcm(*T)
        if sum(L // m for m in T) < L:          # density
            continue
        if F(L) > len(T) - 1:                    # Jenkin-Simpson
            continue
        if not top_power_ok(T):
            continue
        if test(T):
            out.append(frozenset(T))
    return out
