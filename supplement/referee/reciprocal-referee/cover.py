"""Independent coverability / irreducibility checker (written from scratch for this review).

coverable(M) decides whether residues can be chosen so that the classes cover Z (equivalently
Z/L, L = lcm M).  Three ingredients, each switchable so that the logs can say what was used:

  * reduce_set: delete m if it is the only modulus with v_p(m) = v_p(lcm M) for some p.  Such
    an m lies in no minimal covering subsystem (divisibility lemma: in a minimal covering
    system every modulus divides the lcm of the others; proof: shift a privately covered point
    by the lcm of the others).  So coverability is unchanged.  [elementary]
  * simpson_noncover: if every subset T of M has |T| <= F(lcm T) then M is not coverable,
    because a minimal subcover U has |U| >= F(lcm U)+1 (Simpson / Jenkin-Simpson).  Checked
    via divisors D of lcm M: #{m in M : m | D} <= F(D).  [uses Simpson's theorem]
  * DFS (pure brute force): least uncovered point x of Z/L must be covered by some unused
    modulus m, with residue x mod m; branch on m.  Prune when the unused moduli's best classes
    cannot cover the uncovered points; memoise failures.  Optional node budget -> None.
"""
from math import lcm
from functools import reduce
from fractions import Fraction as Fr


class Budget(Exception):
    pass


def _masks(L, m):
    base = 0
    for x in range(0, L, m):
        base |= 1 << x
    return [base << r for r in range(m)]


def _vp(n, p):
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def _primes_of(n):
    ps, p = [], 2
    while p * p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        ps.append(n)
    return ps


def F(n):
    return sum(_vp(n, p) * (p - 1) for p in _primes_of(n)) if n > 1 else 0


def S(M):
    return sum((Fr(1, m) for m in M), Fr(0))


def divisors(n):
    ds = [1]
    for p in _primes_of(n):
        e = _vp(n, p)
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return sorted(ds)


def reduce_set(M):
    M = sorted(set(M))
    changed = True
    while changed and M:
        changed = False
        L = reduce(lcm, M)
        for p in _primes_of(L):
            a = _vp(L, p)
            top = [m for m in M if _vp(m, p) == a]
            if len(top) == 1:
                M.remove(top[0])
                changed = True
                break
    return M


def simpson_noncover(M):
    """True => M is provably not coverable (Simpson).  False => no conclusion."""
    if not M:
        return True
    L = reduce(lcm, M)
    return all(sum(1 for m in M if D % m == 0) <= F(D) for D in divisors(L) if D > 1)


ENGINE = {"dfs": 0, "milp": 0, "undecided": 0}


def coverable(M, want_witness=False, use_simpson=True, use_reduce=True, budget=None, use_milp=False):
    """Returns True/False (or (bool, witness)); returns None if the DFS node budget ran out."""
    M0 = sorted(set(M))
    Mr = reduce_set(M0) if use_reduce else M0

    def done(val, w=None):
        if want_witness:
            if w is not None:
                for m in M0:
                    w.setdefault(m, 0)
            return (val, w)
        return val

    if not Mr or min(Mr) < 2:
        return done(False)
    if sum(Fr(1, m) for m in Mr) <= 1:  # distinct moduli: a cover needs sum > 1 (DMNR)
        return done(False)
    L = reduce(lcm, Mr)
    if use_simpson and len(Mr) <= F(L):
        # Simpson recursion: a minimal subcover U has |U| >= F(lcm U)+1, so lcm U = D is a
        # proper divisor of L with |M_D| >= F(D)+1, and M_D = {m in M : m | D} is coverable.
        for D in sorted(divisors(L), reverse=True):
            if D == L or D == 1:
                continue
            MD = [m for m in Mr if D % m == 0]
            if len(MD) >= F(D) + 1:
                r = coverable(MD, want_witness, use_simpson, use_reduce, budget, use_milp)
                ok = r[0] if want_witness else r
                if ok is None:
                    return r
                if ok:
                    if want_witness:
                        w = r[1]
                        for m in M0:
                            w.setdefault(m, 0)
                    return r
        return done(False)
    full = (1 << L) - 1
    masks = {m: _masks(L, m) for m in Mr}
    failed = set()
    nodes = [0]

    def rec(unc, unused, chosen):
        if unc == 0:
            return dict(chosen)
        key = (unc, unused)
        if key in failed:
            return None
        nodes[0] += 1
        if budget is not None and nodes[0] > budget:
            raise Budget
        need = unc.bit_count()
        cap = 0
        for m in unused:
            cap += max((unc & mk).bit_count() for mk in masks[m])
        if cap < need:
            failed.add(key)
            return None
        x = (unc & -unc).bit_length() - 1
        order = sorted(range(len(unused)),
                       key=lambda i: -(unc & masks[unused[i]][x % unused[i]]).bit_count())
        for i in order:
            m = unused[i]
            chosen[m] = x % m
            res = rec(unc & ~masks[m][x % m], unused[:i] + unused[i + 1:], chosen)
            if res is not None:
                return res
            del chosen[m]
        failed.add(key)
        return None

    try:
        w = rec(full, tuple(Mr), {})
        ENGINE["dfs"] += 1
    except Budget:
        if not use_milp:
            ENGINE["undecided"] += 1
            return (None, None) if want_witness else None
        from milp_cover import milp_coverable
        ok, w = milp_coverable(Mr)
        ENGINE["milp"] += 1
        return done(ok, w)
    return done(w is not None, w)


def check_cover(assign):
    """Verify an explicit assignment {m: r} covers Z (sieve over Z/lcm)."""
    L = reduce(lcm, assign)
    cov = bytearray(L)
    for m, r in assign.items():
        cov[r % m::m] = b"\x01" * len(range(r % m, L, m))
    return all(cov)


def irreducible(M, use_simpson=True, budget=None, use_milp=False):
    """True / False / None (undecided within budget).  IRR iff M coverable and every
    one-deletion is not (coverability is closed upwards)."""
    M = sorted(set(M))
    ok, w = coverable(M, True, use_simpson=use_simpson, budget=budget, use_milp=use_milp)
    if ok is None:
        return None
    if not ok:
        return False
    assert check_cover(w)
    undecided = False
    for m in M:
        r = coverable([n for n in M if n != m], use_simpson=use_simpson, budget=budget, use_milp=use_milp)
        if r is True:
            return False
        if r is None:
            undecided = True
    return None if undecided else True


def simpson_irr_certificate(M):
    """Paratelligent Lemma 3.1 / Simpson: if M covers and every proper subset T has
    |T| <= F(lcm T), M is IRR.  Checked via divisors D of N = lcm M (D != N) and |M|-1 <= F(N)."""
    M = sorted(set(M))
    N = reduce(lcm, M)
    if len(M) - 1 > F(N):
        return False
    return all(sum(1 for m in M if D % m == 0) <= F(D) for D in divisors(N) if 1 < D < N)


def classify_subsets(D, budget=3000, use_milp=True):
    """Coverability of every subset of the list D (bitmask over D).

    status[mask] = 1 coverable, 0 not coverable, 2 undecided (DFS node budget exceeded).
    A mask with a coverable one-deletion is coverable (no direct test); every other mask is
    decided directly, so a 0 is always a genuine proof of non-coverability.
    Returns (status, irr) where irr lists the masks that are coverable while every one-deletion
    has status 0, i.e. the IRR subsets, and also the count of undecided masks.
    """
    n = len(D)
    inv = [Fr(1, d) for d in D]
    status = bytearray(1 << n)
    irr = []
    undecided = 0
    for mask in range(1, 1 << n):
        sub_cov = False
        sub_unknown = False
        mm = mask
        while mm:
            b = mm & -mm
            s = status[mask ^ b]
            if s == 1:
                sub_cov = True
                break
            if s == 2:
                sub_unknown = True
            mm ^= b
        if sub_cov:
            status[mask] = 1
            continue
        els = [D[i] for i in range(n) if mask >> i & 1]
        if sum(inv[i] for i in range(n) if mask >> i & 1) <= 1:
            continue
        r = coverable(els, budget=budget, use_milp=use_milp)
        if r is None:
            status[mask] = 2
            undecided += 1
        elif r:
            status[mask] = 1
            if not sub_unknown:
                irr.append(mask)
    return status, irr, undecided


def _decide(args):
    els, budget, use_milp = args
    before = dict(ENGINE)
    r = coverable(els, budget=budget, use_milp=use_milp)
    used = {k: ENGINE[k] - before[k] for k in ENGINE}
    return r, used


def classify_subsets_parallel(D, budget=300, use_milp=True, procs=12):
    """Same output as classify_subsets, computed layer by layer (by subset size) with a
    process pool for the direct tests.  Engine counts of the workers are added to ENGINE."""
    from multiprocessing import Pool
    n = len(D)
    inv = [Fr(1, d) for d in D]
    status = bytearray(1 << n)
    irr = []
    undecided = 0
    layers = [[] for _ in range(n + 1)]
    for mask in range(1, 1 << n):
        layers[mask.bit_count()].append(mask)
    with Pool(procs) as pool:
        for layer in layers:
            todo = []
            for mask in layer:
                sub_cov = False
                sub_unknown = False
                mm = mask
                while mm:
                    b = mm & -mm
                    s = status[mask ^ b]
                    if s == 1:
                        sub_cov = True
                        break
                    if s == 2:
                        sub_unknown = True
                    mm ^= b
                if sub_cov:
                    status[mask] = 1
                    continue
                if sum(inv[i] for i in range(n) if mask >> i & 1) <= 1:
                    continue
                todo.append((mask, sub_unknown))
            args = [([D[i] for i in range(n) if m >> i & 1], budget, use_milp) for m, _ in todo]
            for (mask, sub_unknown), (r, used) in zip(todo, pool.map(_decide, args, chunksize=4)):
                for k_ in used:
                    ENGINE[k_] += used[k_]
                if r is None:
                    status[mask] = 2
                    undecided += 1
                elif r:
                    status[mask] = 1
                    if not sub_unknown:
                        irr.append(mask)
    irr.sort()
    return status, irr, undecided
