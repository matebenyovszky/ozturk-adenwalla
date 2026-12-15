"""MILP fallback for coverability (scipy HiGHS).  Used only when the exact DFS exceeds its node
budget; every feasible answer is re-verified by a sieve, infeasibility is taken from HiGHS."""
import numpy as np
from math import lcm
from functools import reduce
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix


def milp_coverable(M):
    M = sorted(set(M))
    L = reduce(lcm, M)
    idx = {}
    for m in M:
        for r in range(m):
            idx[(m, r)] = len(idx)
    nv = len(idx)
    A = lil_matrix((L + len(M), nv))
    for x in range(L):
        for m in M:
            A[x, idx[(m, x % m)]] = 1
    for i, m in enumerate(M):
        for r in range(m):
            A[L + i, idx[(m, r)]] = 1
    lb = np.concatenate([np.ones(L), np.zeros(len(M))])
    ub = np.concatenate([np.full(L, np.inf), np.ones(len(M))])
    res = milp(c=np.zeros(nv), constraints=LinearConstraint(A.tocsr(), lb, ub),
               integrality=np.ones(nv), bounds=Bounds(0, 1))
    if res.status == 2:  # infeasible
        return False, None
    if res.status != 0:
        raise RuntimeError(res.message)
    w = {}
    for (m, r), j in idx.items():
        if res.x[j] > 0.5:
            w[m] = r
    for m in M:
        w.setdefault(m, 0)
    cov = bytearray(L)
    for m, r in w.items():
        cov[r::m] = b"\x01" * len(range(r, L, m))
    assert all(cov), "MILP returned a non-cover"
    return True, w
