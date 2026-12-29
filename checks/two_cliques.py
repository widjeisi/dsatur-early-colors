"""Finite checks for Propositions 6.1 and 6.3. Requires Python 3 and NumPy."""
from itertools import count
from math import isqrt

import numpy as np


def check(k):
    h = next(i for i in count(1) if k - 1 <= 6*i*(i-1))
    b = h-8
    w = k-b-7
    n = 2*k + 4*h + 15
    assert h >= 9 and n <= 2*k + isqrt(8*k//3) + 21
    indices = count()

    def block(size):
        return np.fromiter(indices, dtype=np.int32, count=size)

    x, y, o = block(3)
    A, W, P, P2 = block(k-1), block(w), block(6), block(6)
    T, T2, Z, L = block(b), block(b), block(2*h), block(h+16)
    a, z = A[0], Z[0]
    S, D = np.r_[W, P], np.r_[o, W, P2]
    assert next(indices) == n and len(S) + b == k-1
    graph = np.zeros((n, n), dtype=np.int8)

    def join(u, v, value=1):
        u, v = np.atleast_1d(u), np.atleast_1d(v)
        graph[np.ix_(u, v)] = value
        graph[np.ix_(v, u)] = value

    for clique in [np.r_[x, A], np.r_[D, T], np.r_[D, T2], S]:
        join(clique, clique)
    np.fill_diagonal(graph, 0)
    for i, size in enumerate([b+2, b+1, h+1, h+1, h, h]):
        join(P[i], np.r_[o, np.delete(P2, i), L[:size]])
        if i != 0:
            join(P[i], T)
        if i != 1:
            join(P[i], T2)
    join(x, np.r_[y, T, T2, L])
    join(y, np.r_[S, Z])
    join(a, T)
    graph[A, Z[np.arange(k-1) % (2*h)]] = 1
    graph[Z[np.arange(k-1) % (2*h)], A] = 1
    join(Z, W)
    join(z, np.r_[P, T])
    join(Z[1:h+1], np.r_[np.delete(P, [2, 3]), P2[2:4], T])
    join(Z[h+1:], np.r_[P[:4], P2[4:], T2])
    deg = graph.sum(axis=0)
    for vertices, d in [
        (x, k+3*h), (y, k+h+8), (P[0], k+3*h-1), (S[S!=P[0]], k+3*h-2),
        (T, k+h+7), (T2, k+h+4), (o, k+h-3),
        (P2, k+h-4+np.array([0, 0, h, h, h-1, h-1])), (a, k+h-8), (A[1:], k),
    ]:
        assert np.all(deg[vertices] == d), (k, h, vertices, d)
    assert deg[Z].max() == deg[z] <= k+3*h-3
    assert deg[z] > deg[T[0]] and deg[L].max() <= 7

    rng = np.random.default_rng(k)
    for mode in ['G', 'H', 'trim']:
        if mode == 'H':
            join(a, y)
        if mode == 'trim':
            join(a, y, 0)
            assert L[-1] == n-1 and graph[-1].sum() == graph[-1, x] == 1
            assert graph[P[0], L[b+1]]
            join(P[0], L[b+1], 0)
            graph = graph[:-1, :-1]
            L = L[:-1]
            deg = graph.sum(axis=1)
            assert deg[x] == k+3*h-1 and np.all(deg[S] == k+3*h-2)
            assert len(graph) == 2*k + 4*h + 14
            assert len(graph) <= 2*k + isqrt(8*k//3) + 20

        N = len(graph)
        for residual in [False, True]:
            f = np.full(N, -1, dtype=np.int32)
            f[np.r_[D, T]] = np.arange(k)
            f[P] = f[P2]
            f[Z] = f[x] = f[o]
            f[T2] = rng.permutation(f[T])
            f[a] = f[P[0]]
            f[A[1:]] = rng.permutation(np.delete(np.arange(1, k), f[a]-1))
            rank = rng.permutation(N)
            if mode == 'trim':
                # Exercise a tie in S where p1 is not the first choice.
                j = rank.argmin()
                rank[P[0]], rank[j] = 0, rank[P[0]]
            f[y] = f[T[rank[T].argmax()]] if mode == 'H' else rng.choice(f[T])
            f[L] = f[y]
            assert (f >= 0).all() and not np.any(graph & (f[None, :] == f[:, None]))

            # The cost is final as soon as all k colours have occurred.
            deg = graph.sum(axis=1)
            known = np.zeros((N, k), dtype=bool)
            sat = np.zeros(N, dtype=np.int32)
            seen = set()
            early = 0
            sequence = [x, y, a, z, S, T] if mode == 'H' else [x, y, S, z, T]
            for group in sequence:
                remaining = set(np.atleast_1d(group))
                while remaining:
                    score = sat*N + deg
                    best = np.flatnonzero(score == score.max())
                    assert set(best) <= remaining
                    u = best[rank[best].argmax()]
                    if group is S and len(remaining) == len(S):
                        assert (u == P[0]) == (mode != 'trim')
                    remaining.remove(u)
                    early += int(f[u] not in seen and len(seen) > sat[u])
                    seen.add(f[u])
                    sat += graph[u] & ~known[:, f[u]]
                    known[:, f[u]] |= graph[u].astype(bool)
                    if residual:
                        deg -= graph[u]
                    sat[u] = -N
            assert early == (0 if mode == 'H' else k-2) and len(seen) == k
    print(f"OK k={k} h={h} pair={n} trimmed={n-1}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep assertions enabled")
    cases = {432, 2704, 2705, 2811, 3038, 3314, 3602}
    for h in [9, 10, 11, 12, 15, 18]:
        cases.update([6*(h-1)*(h-2)+2, 6*(h-1)**2, 6*h*(h-1)+1])
    for k in sorted(cases):
        check(k)
